-- Prove2me | solution 1 for EvenCycleTuran.BipC6C8.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:26:37.443137+00:00
-- url     : https://prove2.me/submissions/e7411a55-e9b8-4a1c-a64a-05505ca1da0f

import Mathlib
import Definitions.hex_d0.hex_a8.Def_EvenCycleTuran_BipC6C8_Setting

open Finset SimpleGraph

namespace BipC6C8LowerAux

section Template

variable {W V : Type*} {T : SimpleGraph W} {A : SimpleGraph V}

lemma toSubgraph_adj (f : Copy T A) (a b : W) :
    f.toSubgraph.Adj (f a) (f b) ↔ T.Adj a b := by
  simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom]
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    rw [f.injective hx, f.injective hy] at h
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

lemma toSubgraph_verts (f : Copy T A) : f.toSubgraph.verts = Set.range f := by
  simp [Subgraph.map_verts]

lemma comp_iso_toSubgraph (f : Copy T A) (σ : T ≃g T) :
    (f.comp σ.toCopy).toSubgraph = f.toSubgraph := by
  ext u v
  · simp only [toSubgraph_verts, Copy.coe_comp]
    show u ∈ Set.range (f ∘ σ) ↔ _
    rw [σ.surjective.range_comp]
  · simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom, Copy.comp_apply]
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ x, σ y, σ.map_adj_iff.mpr h, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ.symm x, σ.symm y, σ.symm.map_adj_iff.mpr h, by simp, by simp⟩

variable [Fintype W] [Fintype V]

omit [Fintype V] in
lemma fiber_card (f : Copy T A) [Fintype (Copy T A)] [DecidableEq A.Subgraph] :
    #{g : Copy T A | g.toSubgraph = f.toSubgraph} = Nat.card (T ≃g T) := by
  classical
  have hmem : ∀ g : Copy T A, g.toSubgraph = f.toSubgraph → ∀ a, ∃ b, f b = g a := by
    intro g hg a
    have : g a ∈ g.toSubgraph.verts := by rw [toSubgraph_verts]; exact ⟨a, rfl⟩
    rw [hg, toSubgraph_verts] at this
    exact this
  let Φ : (T ≃g T) → {g : Copy T A // g.toSubgraph = f.toSubgraph} :=
    fun σ => ⟨f.comp σ.toCopy, comp_iso_toSubgraph f σ⟩
  have hinj : Function.Injective Φ := by
    intro σ τ h
    ext a
    have := congrArg (fun g : {g : Copy T A // g.toSubgraph = f.toSubgraph} => g.1 a) h
    exact f.injective (by simpa [Φ, Copy.comp_apply] using this)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g, hg⟩
    choose s hs using hmem g hg
    have sinj : Function.Injective s := by
      intro a b h
      apply g.injective
      simp only [Copy.coe_toHom]
      rw [← hs a, ← hs b, h]
    let e : W ≃ W := Equiv.ofBijective s (Finite.injective_iff_bijective.mp sinj)
    let σ : T ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change T.Adj (s a) (s b) ↔ T.Adj a b
          rw [← toSubgraph_adj f, hs, hs, ← hg, toSubgraph_adj] }
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    ext a
    simp [Φ, Copy.comp_apply, σ, e, hs]
  rw [Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma labelled_eq : A.labelledCopyCount T = Nat.card (T ≃g T) * A.copyCount T := by
  classical
  rw [copyCount_eq_card_image_copyToSubgraph, labelledCopyCount]
  rw [show Fintype.card (Copy T A) = #(univ : Finset (Copy T A)) from rfl,
    card_eq_sum_card_image Copy.toSubgraph univ, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  exact fiber_card f

end Template

section Bip

open EvenCycleTuran.C4Count

lemma bip_free (k n : ℕ) (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).Free (bipGraph n (k - 1)) := by
  rintro ⟨f⟩
  set P : Fin n → Prop := fun v => (v : ℕ) < k - 1
  have step : ∀ j (hj : j + 1 < 2 * k), (P (f ⟨j, by omega⟩) ↔ ¬ P (f ⟨j + 1, hj⟩)) := by
    intro j hj
    have hadj : (cycleGraph (2 * k)).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
      pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    exact f.toHom.map_adj hadj
  have par : ∀ i (hi : i < k), (P (f ⟨2 * i, by omega⟩) ↔ P (f ⟨0, by omega⟩)) ∧
      (P (f ⟨2 * i + 1, by omega⟩) ↔ ¬ P (f ⟨0, by omega⟩)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨Iff.rfl, ?_⟩
      have s := step 0 (by omega)
      show P (f ⟨0 + 1, by omega⟩) ↔ ¬ P (f ⟨0, by omega⟩)
      tauto
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have s1 := step (2 * i + 1) (by omega)
      have s2 := step (2 * i + 2) (by omega)
      have e1 : (⟨2 * (i + 1), by omega⟩ : Fin (2 * k)) = ⟨2 * i + 1 + 1, by omega⟩ :=
        Fin.ext (by simp; ring)
      have e2 : (⟨2 * (i + 1) + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * i + 2 + 1, by omega⟩ :=
        Fin.ext (by simp; ring)
      rw [e1, e2]
      constructor <;> tauto
  let g : Fin k → Fin n := fun i =>
    if P (f ⟨0, by omega⟩) then f ⟨2 * i, by omega⟩ else f ⟨2 * i + 1, by omega⟩
  have hle : #(univ : Finset (Fin k)) ≤ #(univ.filter (fun v : Fin n => (v : ℕ) < k - 1)) := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro i _
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, g]
      split_ifs with h0
      · exact (par i i.2).1.mpr h0
      · exact (par i i.2).2.mpr h0
    · intro i _ j _ hij
      simp only [g] at hij
      split_ifs at hij
      · have := f.injective hij
        simp [Fin.ext_iff] at this
        exact Fin.ext this
      · have := f.injective hij
        simp [Fin.ext_iff] at this
        exact Fin.ext this
  rw [card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at hle
  omega


end Bip

lemma aut_c6 : Nat.card (cycleGraph 6 ≃g cycleGraph 6) = 12 := by
  let e : (cycleGraph 6 ≃g cycleGraph 6) ≃ {σ : Equiv.Perm (Fin 6) //
      ∀ a b, (cycleGraph 6).Adj (σ a) (σ b) ↔ (cycleGraph 6).Adj a b} :=
    { toFun := fun σ => ⟨σ.toEquiv, fun a b => σ.map_rel_iff'⟩
      invFun := fun s => ⟨s.1, fun {a b} => s.2 a b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

lemma c6_adj_iff : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔ (j = i + 1 ∨ i = j + 1) := by
  decide

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Labelled C₆'s as injective closed walks of length 6. -/
def c6Equiv : Copy (cycleGraph 6) G ≃
    {f : Fin 6 → V // Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i + 1))} where
  toFun g := ⟨g, g.injective, fun i => g.toHom.map_adj ((c6_adj_iff i (i + 1)).mpr (Or.inl rfl))⟩
  invFun f := ⟨⟨f.1, fun {i j} h => by
    rcases (c6_adj_iff i j).mp h with rfl | rfl
    · exact f.2.2 i
    · exact (f.2.2 j).symm⟩, f.2.1⟩
  left_inv g := rfl
  right_inv f := rfl

variable (P : V → Prop) [DecidablePred P] (hG : ∀ u v, G.Adj u v ↔ (P u ↔ ¬ P v))
include hG

/-- Labelled C₆'s starting on the `P` side: an ordered triple on each side. -/
def sideEquiv :
    {f : Fin 6 → V // (Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i + 1))) ∧ P (f 0)} ≃
      (Fin 3 ↪ {v // P v}) × (Fin 3 ↪ {v // ¬ P v}) where
  toFun f :=
    have h := f.2.1.2
    have p0 : P (f.1 0) := f.2.2
    have a0 : P (f.1 0) ↔ ¬ P (f.1 1) := (hG _ _).mp (h 0)
    have a1 : P (f.1 1) ↔ ¬ P (f.1 2) := (hG _ _).mp (h 1)
    have a2 : P (f.1 2) ↔ ¬ P (f.1 3) := (hG _ _).mp (h 2)
    have a3 : P (f.1 3) ↔ ¬ P (f.1 4) := (hG _ _).mp (h 3)
    have a4 : P (f.1 4) ↔ ¬ P (f.1 5) := (hG _ _).mp (h 4)
    have p1 : ¬ P (f.1 1) := a0.mp p0
    have p2 : P (f.1 2) := by_contra fun c => p1 (a1.mpr c)
    have p3 : ¬ P (f.1 3) := a2.mp p2
    have p4 : P (f.1 4) := by_contra fun c => p3 (a3.mpr c)
    have p5 : ¬ P (f.1 5) := a4.mp p4
    have hev : ∀ j : Fin 3, P (f.1 (![0, 2, 4] j)) := by
      intro j; fin_cases j
      exacts [p0, p2, p4]
    have hod : ∀ j : Fin 3, ¬ P (f.1 (![1, 3, 5] j)) := by
      intro j; fin_cases j
      exacts [p1, p3, p5]
    (⟨fun j => ⟨f.1 (![0, 2, 4] j), hev j⟩, fun i j hij => by
        have := f.2.1.1 (congrArg Subtype.val hij)
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd this (by decide)⟩,
     ⟨fun j => ⟨f.1 (![1, 3, 5] j), hod j⟩, fun i j hij => by
        have := f.2.1.1 (congrArg Subtype.val hij)
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd this (by decide)⟩)
  invFun gh :=
    ⟨![gh.1 0, gh.2 0, gh.1 1, gh.2 1, gh.1 2, gh.2 2], by
      obtain ⟨g, h⟩ := gh
      have pg := fun j => (g j).2
      have ph := fun j => (h j).2
      have ig := g.injective
      have ih := h.injective
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | (exfalso; simp at hij
             first
               | exact absurd (ig (Subtype.ext hij)) (by decide)
               | exact absurd (ih (Subtype.ext hij)) (by decide)
               | (have := pg 0; have := pg 1; have := pg 2; have := ph 0; have := ph 1;
                  have := ph 2; simp_all))
      · intro i
        fin_cases i <;> simp [hG, pg, ph]
      · simpa using pg 0⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv gh := by
    obtain ⟨g, h⟩ := gh
    ext j <;> fin_cases j <;> rfl

omit [DecidableEq V] [DecidablePred P] hG in
lemma card_split {α : Type*} [Fintype α] (Q R : α → Prop) :
    Nat.card {x // Q x} = Nat.card {x // Q x ∧ R x} + Nat.card {x // Q x ∧ ¬ R x} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

omit [DecidableEq V] in
lemma labelled_c6 : G.labelledCopyCount (cycleGraph 6) =
    (Fintype.card {v // P v}).descFactorial 3 * (Fintype.card {v // ¬ P v}).descFactorial 3 +
      (Fintype.card {v // ¬ P v}).descFactorial 3 * (Fintype.card {v // P v}).descFactorial 3 := by
  classical
  have hG' : ∀ u v, G.Adj u v ↔ (¬ P u ↔ ¬ ¬ P v) := by intro u v; rw [hG]; tauto
  unfold labelledCopyCount
  rw [Fintype.card_eq_nat_card, Nat.card_congr (c6Equiv G), card_split _ (fun f => P (f 0)),
    Nat.card_congr (sideEquiv G P hG), Nat.card_congr (sideEquiv G (fun v => ¬ P v) hG')]
  rw [Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  have : Fintype.card {v // ¬ ¬ P v} = Fintype.card {v // P v} := by
    simp only [Fintype.card_subtype, not_not]
  rw [this]

end BipC6C8LowerAux

open BipC6C8LowerAux in
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    (EvenCycleTuran.BipC6C8.bipGraph n 3).Colorable 2 ∧
      EvenCycleTuran.C4Count.CycleFree {8} (EvenCycleTuran.BipC6C8.bipGraph n 3) ∧
      (EvenCycleTuran.BipC6C8.bipGraph n 3).copyCount (cycleGraph 6) = 6 * (n - 3).choose 3 := by
  have hadj : ∀ u v : Fin n, (EvenCycleTuran.BipC6C8.bipGraph n 3).Adj u v ↔
      ((u : ℕ) < 3 ↔ ¬ (v : ℕ) < 3) := by
    intro u v
    simp only [EvenCycleTuran.BipC6C8.bipGraph, fromRel_adj, ne_eq, Fin.ext_iff]
    omega
  refine ⟨⟨Coloring.mk (fun v => if (v : ℕ) < 3 then (0 : Fin 2) else 1) ?_⟩, ?_, ?_⟩
  · intro u v h
    rw [hadj] at h
    by_cases hu : (u : ℕ) < 3 <;> simp_all
  · have hEq : EvenCycleTuran.BipC6C8.bipGraph n 3 = EvenCycleTuran.C4Count.bipGraph n (4 - 1) := by
      ext u v
      rw [hadj]
      rfl
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    rw [hEq]
    exact bip_free 4 n (by norm_num)
  · have h1 := labelled_eq (T := cycleGraph 6) (A := EvenCycleTuran.BipC6C8.bipGraph n 3)
    rw [aut_c6, labelled_c6 _ (fun v : Fin n => (v : ℕ) < 3) hadj] at h1
    have c1 : Fintype.card {v : Fin n // (v : ℕ) < 3} = 3 := by
      rw [Fintype.card_subtype, Fin.card_filter_val_lt]; omega
    have c2 : Fintype.card {v : Fin n // ¬ (v : ℕ) < 3} = n - 3 := by
      rw [Fintype.card_subtype_compl, c1, Fintype.card_fin]
    rw [c1, c2, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at h1
    simp only [Nat.choose_self, Nat.factorial] at h1
    omega
