-- Prove2me | solution 1 for GlobalTheory.ShortVec.one_lt_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:46.196481+00:00
-- url     : https://prove2.me/submissions/ee41d8c0-0975-4134-bd56-ad4d1c3cb40a

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_47.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiDegC
import Definitions.hex_ab.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.ShortVec
namespace GlobalTheory.ShortVec
theorem _root_.solution {f : ℕ} (hf : 0 < f) {D P n : ℝ} (hD : 0 < D) (hP : 0 < P) (hPn : P ≤ n) :
    1 < (Real.pi ^ 2 / 2) ^ f * D / P /
      (2 ^ (4 * f) * (((2 : ℝ)⁻¹ ^ f * Real.sqrt D) ^ 2 / n)) := by
  have hn : 0 < n := hP.trans_le hPn
  have h4 : (0 : ℝ) < 4 ^ f := by positivity
  have hs : ((2 : ℝ)⁻¹ ^ f * Real.sqrt D) ^ 2 = D / 4 ^ f := by
    rw [mul_pow, Real.sq_sqrt hD.le, ← pow_mul, mul_comm f 2, pow_mul,
      show ((2 : ℝ)⁻¹ ^ 2) = (4 : ℝ)⁻¹ by norm_num, inv_pow, div_eq_mul_inv, mul_comm]
  have h8 : (1 : ℝ) < (Real.pi ^ 2 / 8) ^ f :=
    one_lt_pow₀ (by nlinarith [Real.pi_gt_three]) hf.ne'
  have e1 : (2 : ℝ) ^ (4 * f) = 4 ^ f * 4 ^ f := by
    rw [← mul_pow, pow_mul]; norm_num
  have e2 : (Real.pi ^ 2 / 2) ^ f = (Real.pi ^ 2 / 8) ^ f * 4 ^ f := by
    rw [← mul_pow]; ring_nf
  rw [hs, lt_div_iff₀ (by positivity), one_mul, e1, e2]
  calc 4 ^ f * 4 ^ f * (D / 4 ^ f / n) = 4 ^ f * D / n := by
        field_simp
    _ ≤ 4 ^ f * D / P := div_le_div_of_nonneg_left (by positivity) hP hPn
    _ < (Real.pi ^ 2 / 8) ^ f * 4 ^ f * D / P := by
        rw [div_lt_div_iff_of_pos_right hP]
        nlinarith [mul_pos h4 hD]
end GlobalTheory.ShortVec
