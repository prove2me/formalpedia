-- Prove2me | solution 1 for PvsNP.MultiCutIdentity.exists_simultaneous_graft_identity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T08:21:44.071421+00:00
-- url     : https://prove2.me/submissions/c44a3aae-3d73-40be-a313-205c78a0e9af

import Mathlib

set_option autoImplicit false

namespace MultiCutProof

private theorem card_zero_colorings {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex]
    {colors : ℕ} (positive : 0 < colors) (sites : Finset Vertex) :
    ((Finset.univ : Finset (Vertex → Fin colors)).filter
      (fun f => ∀ v ∈ sites, f v = (⟨0, positive⟩ : Fin colors))).card =
      colors^(Fintype.card Vertex-sites.card) := by
  classical
  let allowed (v : Vertex) : Finset (Fin colors) :=
    if v ∈ sites then {⟨0, positive⟩} else Finset.univ
  have descriptions : (Finset.univ : Finset (Vertex → Fin colors)).filter
      (fun f => ∀ v ∈ sites, f v = (⟨0, positive⟩ : Fin colors)) =
      Fintype.piFinset allowed := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro agrees v
      by_cases inside : v ∈ sites
      · simp [allowed, inside, agrees v inside]
      · simp [allowed, inside]
    · intro all v inside
      simpa [allowed, inside] using all v
  rw [descriptions, Fintype.card_piFinset]
  have split := Finset.prod_sdiff (s₂ := (Finset.univ : Finset Vertex)) (s₁ := sites)
    (f := fun v => (allowed v).card) (Finset.subset_univ _)
  rw [← split]
  have fixed : ∏ v ∈ sites, (allowed v).card = 1 := by
    apply Finset.prod_eq_one
    intro v inside
    simp [allowed, inside]
  have free : (∏ v ∈ Finset.univ \ sites, (allowed v).card) =
      colors^(Fintype.card Vertex-sites.card) := by
    rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ sites)]
    calc
      _ = ∏ _ ∈ (Finset.univ : Finset Vertex) \ sites, colors := by
        apply Finset.prod_congr rfl
        intro v mem
        simp [allowed, (Finset.mem_sdiff.mp mem).2]
      _ = _ := by simp
  rw [fixed, free, mul_one]

/-- Find one common subfamily avoiding a prescribed collection of collisions.
Each directed pair forbids keeping both of its distinct vertices. -/
theorem exists_large_avoid_conflicts {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex]
    (edges : Finset (Vertex × Vertex)) (distinct : ∀ e ∈ edges, e.1 ≠ e.2)
    (large : 2 ≤ Fintype.card Vertex) (colors : ℕ) (positive : 0 < colors)
    (density : 2*edges.card ≤ Fintype.card Vertex*colors) :
    ∃ kept : Finset Vertex, Fintype.card Vertex ≤ (2*colors)*kept.card ∧
      ∀ e ∈ edges, e.1 ∈ kept → e.2 ∉ kept := by
  classical
  let zero : Fin colors := ⟨0, positive⟩
  let Color := Vertex → Fin colors
  let chosen (f : Color) := (Finset.univ : Finset Vertex).filter (fun v => f v = zero)
  let internal (f : Color) := edges.filter (fun e => f e.1 = zero ∧ f e.2 = zero)
  let n := Fintype.card Vertex
  have countOne (v : Vertex) :
      ((Finset.univ : Finset Color).filter (fun f => f v = zero)).card = colors^(n-1) := by
    simpa [zero, n, Color] using card_zero_colorings positive ({v} : Finset Vertex)
  have countTwo (e : Vertex × Vertex) (near : e ∈ edges) :
      ((Finset.univ : Finset Color).filter (fun f => f e.1 = zero ∧ f e.2 = zero)).card =
        colors^(n-2) := by
    simpa [zero, n, Color, distinct e near] using
      card_zero_colorings positive ({e.1,e.2} : Finset Vertex)
  have countCentres : (∑ f : Color, (chosen f).card) = n*colors^(n-1) := by
    simp only [chosen, Finset.card_filter]
    rw [Finset.sum_comm]
    have term (v : Vertex) : (∑ f : Color, if f v = zero then 1 else 0) = colors^(n-1) := by
      rw [← Finset.card_filter]
      exact countOne v
    simp [term, n]
  have countInternal : (∑ f : Color, (internal f).card) = edges.card*colors^(n-2) := by
    simp only [internal, Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ edges, colors^(n-2) := by
        apply Finset.sum_congr rfl
        intro e near
        rw [← Finset.card_filter]
        exact countTwo e near
      _ = _ := by simp
  have countColors : Fintype.card Color = colors^n := by simp [Color, n]
  have comparison :
      (∑ f : Color, (n+(2*colors)*(internal f).card)) ≤
      ∑ f : Color, (2*colors)*(chosen f).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, countInternal,
      countCentres, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, countColors]
    have exp₁ : n-1 = (n-2)+1 := by dsimp [n]; omega
    have exp₂ : n = (n-2)+2 := by dsimp [n]; omega
    have pow₁ : colors^(n-1) = colors^(n-2)*colors := by
      conv_lhs => rw [exp₁, pow_add, pow_one]
    have pow₂ : colors^n = colors^(n-2)*(colors*colors) := by
      conv_lhs => rw [exp₂, pow_add, pow_two]
    rw [pow₁, pow₂]
    change 2*edges.card ≤ n*colors at density
    calc
      colors^(n-2)*(colors*colors)*n + 2*colors*(edges.card*colors^(n-2)) ≤
          colors^(n-2)*(colors*colors)*n + colors^(n-2)*colors*(n*colors) := by
        apply Nat.add_le_add_left
        calc
          2*colors*(edges.card*colors^(n-2)) = colors^(n-2)*colors*(2*edges.card) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ density
      _ = 2*colors*(n*(colors^(n-2)*colors)) := by ring
  obtain ⟨f, fits⟩ : ∃ f : Color, n+(2*colors)*(internal f).card ≤ (2*colors)*(chosen f).card := by
    by_contra! no
    have reverse : (∑ f : Color, (2*colors)*(chosen f).card) <
        ∑ f : Color, (n+(2*colors)*(internal f).card) :=
      Finset.sum_lt_sum (fun f _ => (no f).le)
        ⟨fun _ => zero, Finset.mem_univ _, no (fun _ => zero)⟩
    exact (not_lt_of_ge comparison) reverse
  let deleted := (internal f).image Prod.fst
  let kept := chosen f \ deleted
  have lo : (chosen f).card ≤ kept.card+(internal f).card := by
    have split : kept.card + (chosen f ∩ deleted).card = (chosen f).card := by
      change (chosen f \ deleted).card + (chosen f ∩ deleted).card = (chosen f).card
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (chosen f) deleted),
        Finset.sdiff_union_inter]
    have bound : (chosen f ∩ deleted).card ≤ (internal f).card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    omega
  have enough := Nat.mul_le_mul_left (2*colors) lo
  rw [Nat.mul_add] at enough
  refine ⟨kept, by change n ≤ _; omega, fun e edge left right => ?_⟩
  have leftZero : f e.1 = zero := (Finset.mem_filter.mp (Finset.mem_sdiff.mp left).1).2
  have rightZero : f e.2 = zero := (Finset.mem_filter.mp (Finset.mem_sdiff.mp right).1).2
  have used : e ∈ internal f := Finset.mem_filter.mpr ⟨edge, leftZero, rightZero⟩
  exact (Finset.mem_sdiff.mp left).2 (Finset.mem_image.mpr ⟨e, used, rfl⟩)

section Grafts

variable {Cut Address Vertex : Type} {Piece : Cut → Type}

/-- Assemble one raw table using a potentially different donor for each part. -/
def graft (owner : ∀ c, Address → Piece c) (anchor : Vertex → Address → Bool)
    (cut : Cut) (donors : Piece cut → Vertex) : Address → Bool :=
  fun a => anchor (donors (owner cut a)) a

/-- If every part determines its donor, all the accepted donor profiles at
one partition inject into the accepted raw words. -/
theorem graft_injective (owner : ∀ c, Address → Piece c) (anchor : Vertex → Address → Bool)
    (recovers : ∀ c i v w, (∀ a, owner c a = i → anchor v a = anchor w a) → v = w)
    (c : Cut) : Function.Injective (graft owner anchor c) := by
  intro first second same
  funext i
  apply recovers c i
  intro a loc
  have eq := congrFun same a
  simpa [graft, loc] using eq

variable [Fintype Cut] [∀ c, Fintype (Piece c)] [Fintype Vertex] [DecidableEq Vertex]

/-- One common large subfamily works at every listed partition. A graft
from this subfamily is accepted exactly when it uses a single donor. -/
theorem exists_simultaneous_graft_identity [DecidableEq (Address → Bool)] [∀ c, Nonempty (Piece c)]
    (owner : ∀ c, Address → Piece c) (anchor : Vertex → Address → Bool)
    (accepted : Finset (Address → Bool)) (live : ∀ v, anchor v ∈ accepted)
    (recovers : ∀ c i v w, (∀ a, owner c a = i → anchor v a = anchor w a) → v = w)
    (large : 2 ≤ Fintype.card Vertex) (colors : ℕ) (positive : 0 < colors)
    (budget : 2*(Fintype.card Cut*accepted.card) ≤ Fintype.card Vertex*colors) :
    ∃ kept : Finset Vertex, Fintype.card Vertex ≤ (2*colors)*kept.card ∧
      ∀ (c : Cut) (donors : Piece c → Vertex), (∀ i, donors i ∈ kept) →
        (graft owner anchor c donors ∈ accepted ↔ ∀ i j, donors i = donors j) := by
  classical
  let profiles (c : Cut) := (Finset.univ : Finset (Piece c → Vertex)).filter
    (fun f => graft owner anchor c f ∈ accepted ∧ ∃ i j : Piece c, f i ≠ f j)
  let conflicts := (Finset.univ : Finset Cut).sigma profiles
  have profileBound (c : Cut) : (profiles c).card ≤ accepted.card := by
    calc
      (profiles c).card = ((profiles c).image (graft owner anchor c)).card :=
        (Finset.card_image_of_injective _ (graft_injective owner anchor recovers c)).symm
      _ ≤ accepted.card := by
        apply Finset.card_le_card
        intro w hw
        obtain ⟨f, member, rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp member).2.1
  have conflictBound : conflicts.card ≤ Fintype.card Cut*accepted.card := by
    rw [Finset.card_sigma]
    calc
      _ ≤ ∑ _ : Cut, accepted.card := Finset.sum_le_sum (fun c _ => profileBound c)
      _ = _ := by simp
  have somePair (conflict : ↥conflicts) :
      ∃ i j : Piece conflict.val.1, conflict.val.2 i ≠ conflict.val.2 j :=
    ((Finset.mem_filter.mp (Finset.mem_sigma.mp conflict.property).2).2).2
  let pair (conflict : ↥conflicts) : Vertex × Vertex :=
    let i := (somePair conflict).choose
    let j := (somePair conflict).choose_spec.choose
    (conflict.val.2 i, conflict.val.2 j)
  let edges := conflicts.attach.image pair
  have distinct (e : Vertex × Vertex) (present : e ∈ edges) : e.1 ≠ e.2 := by
    obtain ⟨conflict, _, rfl⟩ := Finset.mem_image.mp present
    exact (somePair conflict).choose_spec.choose_spec
  have edgesBound : edges.card ≤ conflicts.card :=
    Finset.card_image_le.trans_eq Finset.card_attach
  obtain ⟨kept, size, avoiding⟩ := exists_large_avoid_conflicts edges distinct large colors positive
    ((Nat.mul_le_mul_left _ (edgesBound.trans conflictBound)).trans budget)
  refine ⟨kept, size, ?_⟩
  intro c donors all
  constructor
  · intro member i j
    by_contra disagree
    have existsMix : (⟨c,donors⟩ : Σ k : Cut, Piece k → Vertex) ∈ conflicts :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ c,
        Finset.mem_filter.mpr ⟨Finset.mem_univ donors, member, ⟨i,j,disagree⟩⟩⟩
    let conflict : ↥conflicts := ⟨⟨c,donors⟩,existsMix⟩
    have present : pair conflict ∈ edges :=
      Finset.mem_image.mpr ⟨conflict, Finset.mem_attach conflicts conflict, rfl⟩
    exact avoiding (pair conflict) present (all _) (all _)
  · intro constant
    let i : Piece c := Classical.choice inferInstance
    have same : graft owner anchor c donors = anchor (donors i) := by
      funext a
      simp [graft, constant (owner c a) i]
    rw [same]
    exact live _

end Grafts

end MultiCutProof

theorem solution {Cut Address Vertex : Type} {Piece : Cut → Type}
    [Fintype Cut] [∀ c, Fintype (Piece c)] [Fintype Vertex] [DecidableEq Vertex]
    [DecidableEq (Address → Bool)] [∀ c, Nonempty (Piece c)]
    (owner : ∀ c, Address → Piece c) (anchor : Vertex → Address → Bool)
    (accepted : Finset (Address → Bool)) (live : ∀ v, anchor v ∈ accepted)
    (recovers : ∀ c i v w, (∀ a, owner c a = i → anchor v a = anchor w a) → v = w)
    (large : 2 ≤ Fintype.card Vertex) (colors : ℕ) (positive : 0 < colors)
    (budget : 2*(Fintype.card Cut*accepted.card) ≤ Fintype.card Vertex*colors) :
    ∃ kept : Finset Vertex, Fintype.card Vertex ≤ (2*colors)*kept.card ∧
      ∀ (c : Cut) (donors : Piece c → Vertex), (∀ i, donors i ∈ kept) →
        ((fun a => anchor (donors (owner c a)) a) ∈ accepted ↔ ∀ i j, donors i = donors j) := by
  exact MultiCutProof.exists_simultaneous_graft_identity owner anchor accepted live recovers large colors positive budget
