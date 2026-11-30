-- Prove2me | solution 1 for ForestPersuasion.Symmetric.lp_2_tightness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:41.160857+00:00
-- url     : https://prove2.me/submissions/798183eb-1f55-410b-b165-bda4a6c2e9db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8c.hex_23.Thm_ForestPersuasion_Symmetric_lemma_5
import Theorems.hex_b9.hex_a6.Thm_ForestPersuasion_Symmetric_lp2_realizable

open scoped NNReal ENNReal
open Classical

namespace ForestPersuasion.T2Aux
open ForestPersuasion.Symmetric

theorem eqFeasible_iff {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C ℝ) (b : R → ℝ)
    (x : C → ℝ) :
    ModernConvex.LPDuality.PrimalFeasible (equalityMatrix A) (equalityRhs b) x ↔
      (∀ r, Matrix.mulVec A x r = b r) ∧ ∀ c, 0 ≤ x c := by
  unfold ModernConvex.LPDuality.PrimalFeasible
  constructor
  · intro h
    refine ⟨fun r => ?_, fun c => ?_⟩
    · have h1 := h (Sum.inl (true, r))
      have h2 := h (Sum.inl (false, r))
      simp only [equalityRhs, equalityMatrix, Matrix.mulVec, dotProduct, if_true,
        Bool.false_eq_true, if_false, neg_mul, Finset.sum_neg_distrib] at h1 h2
      simp only [Matrix.mulVec, dotProduct]
      linarith
    · have h3 := h (Sum.inr c)
      simp only [equalityRhs, equalityMatrix, Matrix.mulVec, dotProduct, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h3
      exact h3
  · rintro ⟨h1, h2⟩ r
    rcases r with ⟨s, r⟩ | c
    · have := h1 r
      simp only [Matrix.mulVec, dotProduct] at this
      cases s
      · simp only [equalityRhs, equalityMatrix, Matrix.mulVec, dotProduct,
          Bool.false_eq_true, if_false, neg_mul, Finset.sum_neg_distrib, this, le_refl]
      · simp only [equalityRhs, equalityMatrix, Matrix.mulVec, dotProduct, if_true, this,
          le_refl]
    · simp only [equalityRhs, equalityMatrix, Matrix.mulVec, dotProduct, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact h2 c

/-- The LP (1) row multiplier of receiver `i` at a column. -/
noncomputable def phi {n : ℕ} (I : Model n) (i : Fin n) (c : Columns I) : ℝ :=
  if c.1 then (1 - (c.2 i).val) * I.prior else -(c.2 i).val * (1 - I.prior)

/-- Restriction of a column's grid vector to the subtree of `i`. -/
def res {n : ℕ} (I : Model n) (i : Fin n) (c : Columns I) : SubtreeVector I i :=
  fun j => c.2 j.val

theorem lp1_row {n : ℕ} (I : Model n) (X : Weights I)
    (h : ∀ r, Matrix.mulVec (matrix1 I) X r = rhs1 I r) (i : Fin n) (q : SubtreeVector I i) :
    ∑ c, (if res I i c = q then phi I i c else 0) * X c = 0 := by
  have := h (Sum.inr ⟨i, q⟩)
  simp only [Matrix.mulVec, dotProduct, matrix1, rhs1, Sum.elim_inr] at this
  refine Eq.trans ?_ this
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : res I i c = q
  · have hall : ∀ j : {j // j ∈ I.hierarchy.descendants i}, c.2 j.val = q j := by
      intro j; rw [← hc]; rfl
    have hself : (q (selfNode I i)) = c.2 i := by rw [← hc]; rfl
    rw [if_pos hc, if_pos hall, hself]
    rfl
  · have hall : ¬ ∀ j : {j // j ∈ I.hierarchy.descendants i}, c.2 j.val = q j := by
      intro hh; apply hc; funext j; exact hh j
    rw [if_neg hc, if_neg hall]

theorem fiber_zero {n : ℕ} (I : Model n) (X : Weights I) (i : Fin n)
    (hrow : ∀ q : SubtreeVector I i, ∑ c, (if res I i c = q then phi I i c else 0) * X c = 0)
    (P : Columns I → Prop) [DecidablePred P] (hP : ∀ c c', res I i c = res I i c' → (P c ↔ P c')) :
    ∑ c, (if P c then phi I i c else 0) * X c = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ (res I i)]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hex : ∃ c0, res I i c0 = q ∧ P c0
  · obtain ⟨c0, hc0, hP0⟩ := hex
    rw [← hrow q, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : res I i c = q
    · have : P c := (hP c c0 (hc.trans hc0.symm)).mpr hP0
      rw [if_pos hc, if_pos this, if_pos hc]
    · rw [if_neg hc, if_neg hc, zero_mul]
  · apply Finset.sum_eq_zero
    intro c hc
    rw [Finset.mem_filter] at hc
    have : ¬ P c := fun hp => hex ⟨c, hc.2, hp⟩
    rw [if_neg this, zero_mul]

theorem mem_desc_self {n : ℕ} (I : Model n) (i : Fin n) : i ∈ I.hierarchy.descendants i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩

theorem k_congr {n : ℕ} (I : Model n) (i : Fin n) (l l' : GridVector I)
    (h : ∀ j ∈ I.hierarchy.descendants i, l j = l' j) : k I l i = k I l' i := by
  unfold k
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [h j (Finset.mem_of_mem_erase hj)]

theorem desc_sub {n : ℕ} (I : Model n) {j i : Fin n} (he : I.hierarchy.Edge j i) :
    I.hierarchy.descendants i ⊆ I.hierarchy.descendants j := by
  intro x hx
  simp only [Hierarchy.descendants, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Relation.ReflTransGen.head he hx

theorem lp1_to_lp2 {n : ℕ} (I : Model n) (X : Weights I) (h : LP1Feasible I X) :
    LP2Feasible I X := by
  unfold LP1Feasible at h
  unfold LP2Feasible
  rw [eqFeasible_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  -- the predicate (l_i = q ∧ k_i = κ) depends only on the subtree of i
  have hPi : ∀ (i : Fin n) (κ : ℕ) (q : Grid I) (c c' : Columns I), res I i c = res I i c' →
      ((c.2 i = q ∧ k I c.2 i = κ) ↔ (c'.2 i = q ∧ k I c'.2 i = κ)) := by
    intro i κ q c c' hcc
    have hag : ∀ j ∈ I.hierarchy.descendants i, c.2 j = c'.2 j := by
      intro j hj
      exact congrFun hcc ⟨j, hj⟩
    rw [hag i (mem_desc_self I i), k_congr I i c.2 c'.2 hag]
  rintro (w | ⟨i, κ, q⟩ | ⟨e, κ, q⟩)
  · have := h1 (Sum.inl w)
    simpa [Matrix.mulVec, dotProduct, matrix1, matrix2, rhs1, rhs2] using this
  · have hz := fiber_zero I X i (lp1_row I X h1 i) (fun c => c.2 i = q ∧ k I c.2 i = κ.val)
      (hPi i κ.val q)
    simp only [Matrix.mulVec, dotProduct, matrix2, rhs2, Sum.elim_inr]
    refine Eq.trans ?_ hz
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c.2 i = q ∧ k I c.2 i = κ.val
    · rw [if_pos hc, if_pos hc, phi, hc.1]
    · rw [if_neg hc, if_neg hc]
  · obtain ⟨⟨j, i⟩, he⟩ := e
    have hedge : I.hierarchy.Edge j i := (Finset.mem_filter.mp he).2
    have hzi := fiber_zero I X i (lp1_row I X h1 i) (fun c => c.2 i = q ∧ k I c.2 i = κ.val)
      (hPi i κ.val q)
    have hzj := fiber_zero I X j (lp1_row I X h1 j) (fun c => c.2 i = q ∧ k I c.2 i = κ.val)
      (fun c c' hcc => hPi i κ.val q c c' (by
        funext x
        exact congrFun hcc ⟨x.val, desc_sub I hedge x.property⟩))
    simp only [Matrix.mulVec, dotProduct, matrix2, rhs2, Sum.elim_inr]
    have : ∀ c : Columns I,
        (if c.2 i = q ∧ k I c.2 i = κ.val then
          ((c.2 j).val - q.val) * (if c.1 then I.prior else 1 - I.prior) else 0) * X c =
        (if c.2 i = q ∧ k I c.2 i = κ.val then phi I i c else 0) * X c -
          (if c.2 i = q ∧ k I c.2 i = κ.val then phi I j c else 0) * X c := by
      intro c
      by_cases hc : c.2 i = q ∧ k I c.2 i = κ.val
      · rw [if_pos hc, if_pos hc, if_pos hc, phi, phi, hc.1]
        cases c.1 <;> simp <;> ring
      · rw [if_neg hc, if_neg hc, if_neg hc]; ring
    rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_sub_distrib, hzi, hzj, sub_zero]

theorem symm_monotone {n : ℕ} (f : Fin (n + 1) → ℝ≥0) (hf : Monotone f) :
    MonotoneUtility (symmetricUtility f) := by
  intro S T hST
  unfold symmetricUtility
  exact hf (Fin.mk_le_mk.mpr (Finset.card_le_card hST))

end ForestPersuasion.T2Aux

open ForestPersuasion.Symmetric ForestPersuasion.T2Aux in
theorem solution {n : ℕ} (I : Model n) (hI : I.Valid)
    (f : Fin (n + 1) → ℝ≥0) (hf : Monotone f) :
    (∀ X : Weights I, LP1Feasible I X → LP2Feasible I X) ∧
    (∀ X : Weights I, LP2Feasible I X →
      ∃ (M : Type) (σ : Scheme n M), value I (symmetricUtility f) σ =
        objective I (symmetricUtility f) X) ∧
    (∃ v : ℝ,
      IsGreatest (lpValues I (symmetricUtility f) (LP1Feasible I)) v ∧
      IsGreatest (lpValues I (symmetricUtility f) (LP2Feasible I)) v) := by
  obtain ⟨-, hbdd, -, -, hg1⟩ := lemma_5 I hI (symmetricUtility f) (symm_monotone f hf)
  refine ⟨lp1_to_lp2 I, fun X hX => lp2_realizable I hI f X hX, Vstar I (symmetricUtility f),
    hg1, ?_, ?_⟩
  · obtain ⟨X, hX, hv⟩ := hg1.1
    exact ⟨X, lp1_to_lp2 I X hX, hv⟩
  · rintro v ⟨X, hX, rfl⟩
    obtain ⟨M, σ, hσ⟩ := lp2_realizable I hI f X hX
    rw [← hσ]
    exact le_csSup hbdd ⟨M, σ, rfl⟩
