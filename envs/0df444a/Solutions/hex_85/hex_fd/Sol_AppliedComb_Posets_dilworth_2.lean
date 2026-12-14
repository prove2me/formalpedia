-- Prove2me | solution 2 for AppliedComb.Posets.dilworth
-- status  : ACCEPTED   (prove)
-- author  : @Noah Amsel
-- created : 2026-12-14T03:40:21.714124+00:00
-- url     : https://prove2.me/submissions/5367dd7a-00c7-4166-be07-71c308721d12

import Mathlib
import Theorems.hex_d6.hex_91.Thm_MatousekLP_Integrality_konig
import Definitions.hex_9a.hex_d4.Def_AppliedComb_Posets_width
import Definitions.hex_9a.hex_74.Def_AppliedComb_Posets_chainPartition

/-!
# Bridge: König's theorem ⇒ Dilworth's theorem

Target: `AppliedComb.Posets.dilworth` (85fd1f07). Source: `MatousekLP.Integrality.konig`
(d6915922), König's theorem for a bipartite graph with parts of any sizes.

Reichmeider, *The Equivalence of Some Combinatorial Matching Theorems* (PhD thesis, Adelphi
University, 1978), Theorem 4-6 with Lemmas 4-4 and 4-5 (pp. 70–72), following an approach of Ford
and Fulkerson. Split each point `x` into `(false, x)` and `(true, x)`, and join `(false, x)` to
`(true, y)` when `x < y`.

* **Cover side.** If `C` is a vertex cover, the points with neither copy in `C` form an
  antichain. So `|α| ≤ width + |C|`.
* **Matching side.** A matching `M` is a partial successor map `succ x y`, with `x < y`,
  that is functional and injective. Each point follows predecessors back to a *root* with no
  predecessor; this terminates because predecessors decrease. Two points with the same root
  are both reached from it along successors, so they are comparable. Roots have no
  predecessor and `M` gives `|M|` points that do, so there are at most `|α| - |M|` roots.
* König gives a matching `M` and a cover `C` with `|M| = |C|`, so there are at most
  `|α| - |C| ≤ width` roots. Colour each point by its root's index; the colour
  classes are a chain partition into `width α` parts, some possibly empty.

The second conjunct is the easy direction: each point of an antichain lies in its own part, since
two of them in one chain would be comparable. That argument is taken from the accepted proof of
the target.
-/

open Finset MatousekLP.Integrality AppliedComb.Posets Relation

namespace KonigToDilworth

variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- Fulkerson's split graph of a poset. -/
def splitGraph (α : Type*) [PartialOrder α] : SimpleGraph (Bool × α) where
  Adj p q := (p.1 = false ∧ q.1 = true ∧ p.2 < q.2) ∨ (q.1 = false ∧ p.1 = true ∧ q.2 < p.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)⟩

theorem splitGraph_bipartite [Fintype α] : IsBipartite (splitGraph α) := by
  refine ⟨univ.filter (·.1 = false), univ.filter (·.1 = true), ?_, ?_, ?_⟩
  · exact disjoint_filter.2 fun p _ h h' => by simp [h] at h'
  · ext ⟨b, x⟩; cases b <;> simp
  · rintro ⟨a, u⟩ ⟨b, v⟩ (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> simp_all

omit [DecidableEq α] in
theorem edge_form {e : Sym2 (Bool × α)} (he : e ∈ (splitGraph α).edgeSet) :
    ∃ x y, x < y ∧ e = s(((false, x) : Bool × α), (true, y)) := by
  induction e using Sym2.ind with | h p q => ?_
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  rw [SimpleGraph.mem_edgeSet] at he
  rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3 <;> subst h1 h2
  · exact ⟨x, y, h3, rfl⟩
  · exact ⟨y, x, h3, Sym2.eq_swap⟩

/-! ### The successor map of a matching -/

section Succ

variable {M : Finset (Sym2 (Bool × α))}

/-- `y` follows `x` in the matching. -/
def succ (M : Finset (Sym2 (Bool × α))) (x y : α) : Prop :=
  s(((false, x) : Bool × α), (true, y)) ∈ M

theorem share (hM : IsMatching (splitGraph α) M) {e f : Sym2 (Bool × α)} (he : e ∈ M)
    (hf : f ∈ M) {v : Bool × α} (hve : v ∈ e) (hvf : v ∈ f) : e = f :=
  card_le_one.1 (hM.2 v) e (mem_filter.2 ⟨he, hve⟩) f (mem_filter.2 ⟨hf, hvf⟩)

theorem succ_lt (hM : IsMatching (splitGraph α) M) {x y : α} (h : succ M x y) : x < y := by
  have := hM.1 _ h
  rw [SimpleGraph.mem_edgeSet] at this
  rcases this with ⟨-, -, h⟩ | ⟨h, -, -⟩
  · exact h
  · simp at h

theorem succ_func (hM : IsMatching (splitGraph α) M) {x y y' : α} (h : succ M x y)
    (h' : succ M x y') : y = y' := by
  have := share hM h h' (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  rcases Sym2.eq_iff.1 this with ⟨-, h⟩ | ⟨h, -⟩
  · simpa using h
  · simp at h

theorem rtg_le (hM : IsMatching (splitGraph α) M) {x y : α} (h : ReflTransGen (succ M) x y) :
    x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (succ_lt hM hs).le

/-- Two points reached from a common start along successors are comparable. -/
theorem rtg_total (hM : IsMatching (splitGraph α) M) {r x y : α} (hx : ReflTransGen (succ M) r x)
    (hy : ReflTransGen (succ M) r y) :
    ReflTransGen (succ M) x y ∨ ReflTransGen (succ M) y x := by
  induction hy with
  | refl => exact Or.inr hx
  | @tail y y' _ hs ih =>
    rcases ih with h | h
    · exact Or.inl (h.tail hs)
    · rcases h.cases_head with rfl | ⟨z, hz, hzx⟩
      · exact Or.inl (ReflTransGen.single hs)
      · exact Or.inr (by rw [← succ_func hM hz hs]; exact hzx)

open Classical in
/-- Points with a predecessor are at least as many as matching edges. -/
theorem card_le_card_hasPred [Fintype α] (hM : IsMatching (splitGraph α) M) :
    M.card ≤ (univ.filter fun y => ∃ x, succ M x y).card := by
  apply card_le_card_of_forall_subsingleton (fun e y => ((true, y) : Bool × α) ∈ e)
  · intro e he
    obtain ⟨x, y, -, rfl⟩ := edge_form (hM.1 e he)
    exact ⟨y, mem_filter.2 ⟨mem_univ _, x, he⟩, Sym2.mem_mk_right _ _⟩
  · intro y _ e ⟨he, hye⟩ f ⟨hf, hyf⟩
    exact share hM he hf hye hyf

end Succ

/-! ### Antichains, covers, matchings -/

variable [Fintype α]

/-- Cover side: the points with neither copy in a cover form an antichain. -/
theorem card_le_width_add_card {C : Finset (Bool × α)}
    (hC : (splitGraph α).IsVertexCover (C : Set (Bool × α))) :
    Fintype.card α ≤ width α + C.card := by
  classical
  let A := univ.filter fun x : α => (false, x) ∉ C ∧ (true, x) ∉ C
  have hA : IsAntichain (· ≤ ·) (A : Set α) := by
    intro x hx y hy hne hle
    simp only [A, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rcases hC (v := (false, x)) (w := (true, y)) (Or.inl ⟨rfl, rfl, lt_of_le_of_ne hle hne⟩)
      with h | h
    · exact hx.1 h
    · exact hy.2 h
  have hAw : A.card ≤ width α := by
    unfold width
    exact Finset.le_sup (f := Finset.card) (by simp [hA])
  have hsub : Aᶜ ⊆ C.image Prod.snd := by
    intro x hx
    simp only [A, mem_compl, mem_filter, mem_univ, true_and, not_and_or, not_not] at hx
    rcases hx with h | h
    · exact mem_image.2 ⟨_, h, rfl⟩
    · exact mem_image.2 ⟨_, h, rfl⟩
  have h1 := card_le_card hsub
  rw [card_compl] at h1
  have h2 := card_image_le (s := C) (f := Prod.snd)
  have h3 : A.card ≤ Fintype.card α := card_le_univ A
  omega

/-- Matching side and König: a chain partition into `width α` parts. -/
theorem exists_chainPartition : ∃ C : Fin (width α) → Finset α, IsChainPartition C := by
  classical
  obtain ⟨M, hM, -, C, hC, -, hMC⟩ := konig (splitGraph α) splitGraph_bipartite
  have hcov := card_le_width_add_card hC
  have hP := card_le_card_hasPred hM
  -- every point has a root: follow predecessors down, which terminates
  have hroot : ∀ y, ∃ r, ReflTransGen (succ M) r y ∧ ∀ x, ¬ succ M x r := by
    intro y
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      by_cases hp : ∃ x, succ M x y
      · obtain ⟨x, hx⟩ := hp
        obtain ⟨r, hr, hr'⟩ := ih x (succ_lt hM hx)
        exact ⟨r, hr.tail hx, hr'⟩
      · push Not at hp
        exact ⟨y, ReflTransGen.refl, hp⟩
  choose c hc hc' using hroot
  let R := univ.image c
  have hRw : R.card ≤ width α := by
    have hRP : R ⊆ (univ.filter fun y => ∃ x, succ M x y)ᶜ := by
      intro r hr
      obtain ⟨y, -, rfl⟩ := mem_image.1 hr
      simp only [mem_compl, mem_filter, mem_univ, true_and, not_exists]
      exact hc' y
    have := card_le_card hRP
    rw [card_compl] at this
    omega
  let col : α → ℕ := fun x => (R.equivFin ⟨c x, mem_image_of_mem c (mem_univ x)⟩ : ℕ)
  have hcol_lt : ∀ x, col x < width α := fun x => lt_of_lt_of_le (Fin.is_lt _) hRw
  have hcol : ∀ x y, col x = col y → x ≤ y ∨ y ≤ x := by
    intro x y h
    have hxy : c x = c y := congrArg Subtype.val (R.equivFin.injective (Fin.ext h))
    rcases rtg_total hM (hc x) (show ReflTransGen (succ M) (c x) y by rw [hxy]; exact hc y)
      with h' | h'
    · exact Or.inl (rtg_le hM h')
    · exact Or.inr (rtg_le hM h')
  refine ⟨fun i => univ.filter fun x => col x = i.val, ?_, ?_, ?_⟩
  · intro i a ha b hb _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    exact hcol a b (ha.trans hb.symm)
  · intro i j hij
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hij (Fin.ext (ha.symm.trans hb))
  · intro x
    exact ⟨⟨col x, hcol_lt x⟩, by simp⟩

/-- Easy direction (from the accepted proof of the target): every chain partition has at least
`width α` parts. -/
theorem width_le_of_chainPartition (k : ℕ) (C : Fin k → Finset α) (hC : IsChainPartition C) :
    width α ≤ k := by
  classical
  obtain ⟨hch, -, hcov⟩ := hC
  unfold width
  apply Finset.sup_le
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
  choose f hf using hcov
  have hinj : Set.InjOn f (A : Set α) := by
    intro a ha b hb hab
    by_contra hne
    have hb' : b ∈ C (f a) := hab ▸ hf b
    rcases hch (f a) (hf a) hb' hne with h | h
    · exact hA ha hb hne h
    · exact hA hb ha (Ne.symm hne) h
  calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := by simp

end KonigToDilworth

theorem solution (α : Type*) [PartialOrder α] [Fintype α] :
    (∃ C : Fin (width α) → Finset α, IsChainPartition C) ∧
    ∀ (k : ℕ) (C : Fin k → Finset α), IsChainPartition C → width α ≤ k := by
  classical
  exact ⟨KonigToDilworth.exists_chainPartition, KonigToDilworth.width_le_of_chainPartition⟩
