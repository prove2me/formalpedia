-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.ev_loglog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:21:20.243415+00:00
-- url     : https://prove2.me/submissions/c4642996-184f-43d0-bbe5-c148effd68c4

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (ka : ℝ) (hk : 0 < ka) :
    ∃ x0 : ℝ, ∀ x ≥ x0, 2 * Real.log (Real.log x) ≤ ka * Real.log x := by
  refine ⟨Real.exp ((4 / ka) ^ 2), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy : (4 / ka) ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have h4 : 0 < 4 / ka := by positivity
  have hy0 : 0 < Real.log x := lt_of_lt_of_le (by positivity) hy
  have hs : 4 / ka ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le hy
  have hs0 : 0 < Real.sqrt (Real.log x) := lt_of_lt_of_le h4 hs
  have hss : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x := Real.mul_self_sqrt hy0.le
  have hlog : Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) := by
    have h := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have h5 : 4 ≤ ka * Real.sqrt (Real.log x) := by
    have := mul_le_mul_of_nonneg_left hs hk.le
    rwa [mul_div_cancel₀ _ hk.ne'] at this
  have h6 : 4 * Real.sqrt (Real.log x) ≤ ka * Real.log x := by
    have h7 := mul_le_mul_of_nonneg_right h5 hs0.le
    rw [mul_assoc, hss] at h7
    exact h7
  linarith
end Formalism.MainNotions.Lnk
