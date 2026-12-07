-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.radial_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:53.267654+00:00
-- url     : https://prove2.me/submissions/89074618-cf9d-450c-9973-36ec5b828568

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC
namespace GlobalTheory.CompanionTheory.MajC
theorem _root_.solution (ε β r : ℝ) (N : ℕ) (hε : 0 < ε) (hβ : 0 < β) (hr : 0 < r)
    (hN : 2 * ε ≤ N) :
    r ^ (-(2 + ε)) * ((1 + β / r) ^ N)⁻¹ ≤
      β ^ (-ε) * ((r ^ 2)⁻¹ * min ((r / β) ^ ε) ((β / r) ^ ε)) := by
  have hw : 0 < β / r := div_pos hβ hr
  set a := r ^ ε with ha
  set b := β ^ ε with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hr _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hβ _
  set W := (1 + β / r) ^ N with hWdef
  have hW1 : 1 ≤ W := one_le_pow₀ (by linarith)
  have hW0 : 0 < W := by linarith
  have e1 : (β / r) ^ ε = b / a := Real.div_rpow hβ.le hr.le _
  have e2 : (r / β) ^ ε = a / b := Real.div_rpow hr.le hβ.le _
  have e3 : r ^ (-(2 + ε)) = (r ^ 2)⁻¹ * a⁻¹ := by
    rw [neg_add, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg hr.le, Real.rpow_two]
  have e4 : β ^ (-ε) = b⁻¹ := Real.rpow_neg hβ.le _
  have hW2 : (b / a) ^ 2 ≤ W := by
    have s1 : (b / a) ^ 2 = (β / r) ^ (2 * ε) := by
      rw [← e1, mul_comm, Real.rpow_mul hw.le, Real.rpow_two]
    have s2 : (β / r) ^ (2 * ε) ≤ (1 + β / r) ^ (2 * ε) :=
      Real.rpow_le_rpow hw.le (by linarith) (by positivity)
    have s3 : (1 + β / r) ^ (2 * ε) ≤ (1 + β / r) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hN
    rw [Real.rpow_natCast] at s3
    rw [s1]
    exact s2.trans s3
  rw [e1, e2, e3, e4]
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  have key : a⁻¹ * W⁻¹ ≤ b⁻¹ * min (a / b) (b / a) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · have : W⁻¹ ≤ ((b / a) ^ 2)⁻¹ := inv_anti₀ (by positivity) hW2
      calc a⁻¹ * W⁻¹ ≤ a⁻¹ * ((b / a) ^ 2)⁻¹ := by gcongr
        _ = b⁻¹ * (a / b) := by field_simp
    · have : W⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW1
      calc a⁻¹ * W⁻¹ ≤ a⁻¹ * 1 := by gcongr
        _ = b⁻¹ * (b / a) := by field_simp
  calc (r ^ 2)⁻¹ * a⁻¹ * W⁻¹ = (r ^ 2)⁻¹ * (a⁻¹ * W⁻¹) := by ring
    _ ≤ (r ^ 2)⁻¹ * (b⁻¹ * min (a / b) (b / a)) := by gcongr
    _ = b⁻¹ * ((r ^ 2)⁻¹ * min (a / b) (b / a)) := by ring
end GlobalTheory.CompanionTheory.MajC
