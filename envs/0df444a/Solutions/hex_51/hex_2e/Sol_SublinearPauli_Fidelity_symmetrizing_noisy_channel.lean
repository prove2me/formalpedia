-- Prove2me | solution 1 for SublinearPauli.Fidelity.symmetrizing_noisy_channel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:58.876982+00:00
-- url     : https://prove2.me/submissions/0faa08db-3d33-4fe7-bb67-c85e4ac1b72d

import Mathlib
import Definitions.hex_42.hex_2b.Def_SublinearPauli_Fidelity_NoisyChannel

open SublinearPauli.Fidelity

lemma ltAux_block (p u v w : ℝ) (hp : p ≤ (7 - Real.sqrt 33) / 16) :
    0 ≤ (1 / 8 - p) * u ^ 2 + (3 / 8 - p) * v ^ 2 + 1 / 2 * v * w +
      (4 * p ^ 2 - 4 * p + 1 / 2) * w ^ 2 := by
  have hs : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs1 : (5 : ℝ) < Real.sqrt 33 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp8 : p < 1 / 8 := by linarith
  have hq : 0 ≤ 16 * p ^ 2 - 14 * p + 1 := by
    have h1 : 16 * p - 7 + Real.sqrt 33 ≤ 0 := by linarith
    have h2 : 16 * p - 7 - Real.sqrt 33 ≤ 0 := by linarith
    have := mul_nonneg_of_nonpos_of_nonpos h1 h2
    nlinarith
  have hA : 0 < 3 / 8 - p := by linarith
  have hdet : 0 ≤ (3 / 8 - p) * (4 * p ^ 2 - 4 * p + 1 / 2) - 1 / 16 := by
    have : (3 / 8 - p) * (4 * p ^ 2 - 4 * p + 1 / 2) - 1 / 16 =
        (1 - 2 * p) * (16 * p ^ 2 - 14 * p + 1) / 8 := by ring
    rw [this]
    apply div_nonneg (mul_nonneg (by linarith) hq) (by norm_num)
  have hblock : 0 ≤ (3 / 8 - p) * v ^ 2 + 1 / 2 * v * w + (4 * p ^ 2 - 4 * p + 1 / 2) * w ^ 2 := by
    have h := add_nonneg (sq_nonneg ((3 / 8 - p) * v + 1 / 4 * w)) (mul_nonneg hdet (sq_nonneg w))
    have e : (3 / 8 - p) * ((3 / 8 - p) * v ^ 2 + 1 / 2 * v * w + (4 * p ^ 2 - 4 * p + 1 / 2) * w ^ 2) =
        ((3 / 8 - p) * v + 1 / 4 * w) ^ 2 +
          ((3 / 8 - p) * (4 * p ^ 2 - 4 * p + 1 / 2) - 1 / 16) * w ^ 2 := by ring
    rw [← e] at h
    exact (mul_nonneg_iff_of_pos_left hA).mp h
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 8 - p by linarith) (sq_nonneg u)]

theorem solution (p : ℝ) (hp : p ≤ (7 - Real.sqrt 33) / 16) :
    (bsc2 p - channelCBits).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [Matrix.conjTranspose_apply, bsc2, bsc, channelCBits, channelC, Letter.ofBits,
        QAlgorithms.Papers.Independent.Intakethird100.P74.bscProbability] <;> ring
  · intro x
    have h := ltAux_block p (x (0,0) - x (0,1) + x (1,0) - x (1,1) - (x (0,0) + x (0,1) - x (1,0) - x (1,1)))
      (x (0,0) - x (0,1) + x (1,0) - x (1,1) + (x (0,0) + x (0,1) - x (1,0) - x (1,1)))
      (x (0,0) - x (0,1) - x (1,0) + x (1,1)) hp
    simp (config := {decide := true}) only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, star_trivial,
      Matrix.sub_apply, bsc2, Matrix.kroneckerMap_apply, bsc, channelCBits, Matrix.submatrix_apply,
      channelC, Letter.ofBits, QAlgorithms.Papers.Independent.Intakethird100.P74.bscProbability,
      reduceCtorEq, if_true, if_false, or_self, or_false, false_or, true_or, or_true]
    norm_num
    nlinarith [h]
