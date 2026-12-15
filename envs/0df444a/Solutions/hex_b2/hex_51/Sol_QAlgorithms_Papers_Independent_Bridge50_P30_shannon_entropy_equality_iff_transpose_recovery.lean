-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P30.shannon_entropy_equality_iff_transpose_recovery
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:36:32.460769+00:00
-- url     : https://prove2.me/submissions/519de9d6-15bf-4e4d-8779-c8a025243b21

import Definitions.hex_2f.hex_99.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder

open QAlgorithms
open QAlgorithms.Papers.Independent.Bridge50.P30
open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)
open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

namespace P30ShannonAux

open Matrix Polynomial

noncomputable def TsumX (φ : ℝ → ℝ) (q : ℂ[X]) : ℝ := (q.roots.map fun z => φ z.re).sum

lemma trace_cfc_reX {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℂ) (hM : M.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ M).trace).re = TsumX φ M.charpoly := by
  rw [TsumX, hM.roots_charpoly_eq_eigenvalues, hM.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Multiset.map_map, Function.comp_def, Matrix.trace_diagonal]

lemma trace_cfc_diag {Q : Type} [Fintype Q] [DecidableEq Q] (d : Q → ℝ) (φ : ℝ → ℝ) :
    ((cfc φ (diagonal (fun s => (d s : ℂ)))).trace).re = ∑ s, φ (d s) := by
  have hH : (diagonal (fun s => (d s : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext s; simp
  rw [trace_cfc_reX _ hH]
  have hcp : (diagonal (fun s => (d s : ℂ))).charpoly = ∏ s, (X - C (d s : ℂ)) := by
    simp [Matrix.charpoly_diagonal]
  rw [hcp, TsumX]
  have : (∏ s, (X - C (d s : ℂ))) =
      ((Finset.univ.val.map (fun s => (d s : ℂ))).map (fun a => X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [Multiset.map_map, Function.comp_def]

lemma classicalEntropy_eq {N : ℕ} (p : Fin N → ℝ) :
    classicalEntropy p = (∑ i, Real.negMulLog (p i)) / Real.log 2 := by
  unfold classicalEntropy vnEntropy
  rw [trace_cfc_diag]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.negMulLog, Real.logb]
  ring

/-- Jensen, row by row. -/
lemma mono {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (hB : B ∈ doublyStochastic ℝ (Fin N))
    (x : Fin N → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ j, Real.negMulLog (x j) ≤ ∑ i, Real.negMulLog (B.mulVec x i) := by
  have hrow : ∀ i, ∑ j, B i j • Real.negMulLog (x j) ≤ Real.negMulLog (B.mulVec x i) := by
    intro i
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => B i j)
      (p := x) (fun j _ => nonneg_of_mem_doublyStochastic hB)
      (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hx j))
    simpa [Matrix.mulVec, dotProduct] using this
  calc ∑ j, Real.negMulLog (x j) = ∑ i, ∑ j, B i j • Real.negMulLog (x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hB j, one_smul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i

end P30ShannonAux

open P30ShannonAux in
theorem solution
    {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ)
    (hp : p ∈ stdSimplex ℝ (Fin N))
    (hB : B ∈ doublyStochastic ℝ (Fin N)) :
    classicalEntropy (B.mulVec p) = classicalEntropy p ↔
      B.transpose.mulVec (B.mulVec p) = p := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : ∀ j, 0 ≤ p j := hp.1
  have hq0 : ∀ i, 0 ≤ B.mulVec p i := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (nonneg_of_mem_doublyStochastic hB) (hp0 j)
  have hBt : B.transpose ∈ doublyStochastic ℝ (Fin N) :=
    transpose_mem_doublyStochastic_iff.2 hB
  rw [classicalEntropy_eq, classicalEntropy_eq, div_left_inj' hl.ne']
  constructor
  · intro heq
    -- each row Jensen inequality is an equality
    have hrow : ∀ i, ∑ j, B i j • Real.negMulLog (p j) ≤ Real.negMulLog (B.mulVec p i) := by
      intro i
      have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => B i j)
        (p := p) (fun j _ => nonneg_of_mem_doublyStochastic hB)
        (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hp0 j))
      simpa [Matrix.mulVec, dotProduct] using this
    have hsum : ∑ i, ∑ j, B i j • Real.negMulLog (p j) = ∑ j, Real.negMulLog (p j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hB j, one_smul]
    have heqrow : ∀ i, Real.negMulLog (B.mulVec p i) = ∑ j, B i j • Real.negMulLog (p j) := by
      have h0 : ∑ i, (Real.negMulLog (B.mulVec p i) - ∑ j, B i j • Real.negMulLog (p j)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, heq, sub_self]
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hrow i))).1 h0 i
        (Finset.mem_univ _)
      linarith
    have hkey : ∀ i j, B i j ≠ 0 → p j = B.mulVec p i := by
      intro i j hij
      have h := (Real.strictConcaveOn_negMulLog.map_sum_eq_iff' (t := Finset.univ)
        (w := fun j => B i j) (p := p) (fun j _ => nonneg_of_mem_doublyStochastic hB)
        (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hp0 j))).1
        (by simpa [Matrix.mulVec, dotProduct] using heqrow i) j (Finset.mem_univ _) hij
      simpa [Matrix.mulVec, dotProduct] using h
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ i, B i j * (∑ k, B i k * p k) = ∑ i, B i j * p j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : B i j = 0
          · simp [h]
          · have := hkey i j h
            simp only [Matrix.mulVec, dotProduct] at this
            rw [← this]
      _ = p j := by rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hB j, one_mul]
  · intro hrec
    apply le_antisymm
    · have := mono B.transpose hBt (B.mulVec p) hq0
      rwa [hrec] at this
    · exact mono B hB p hp0
