-- Prove2me | solution 1 for Formalism.MainNotions.N.exponential_tail_fourth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:32:44.770458+00:00
-- url     : https://prove2.me/submissions/c8a694a0-ec80-44ab-aaf8-1b14a8f9efb6

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution (x c f r : ℝ) (hx2 : 2 ≤ x) (hc : 0 < c) (hf_lo : 2 * x ^ 2 ≤ f) (hr_hi : r ≤ 2 * x ^ 5)
    (hr2 : 2 ≤ r) :
    Real.exp (-(c * f / Real.log r)) ≤ 1 * x ^ 0 * Real.exp (-(c / 3 * x ^ (1 : ℝ))) := by
  have hx0 : 0 < x := by linarith
  have hr0 : 0 < r := by linarith
  have hlr : 0 < Real.log r := Real.log_pos (by linarith)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hlr_le : Real.log r ≤ 6 * x := by
    have h1 : Real.log r ≤ Real.log (2 * x ^ 5) := Real.log_le_log hr0 hr_hi
    have h2 : Real.log (2 * x ^ 5) = Real.log 2 + 5 * Real.log x := by
      rw [Real.log_mul (by norm_num) (pow_pos hx0 5).ne', Real.log_pow]
      push_cast
      ring
    linarith
  have key : c / 3 * x ≤ c * f / Real.log r := by
    rw [le_div_iff₀ hlr]
    have h3 : c / 3 * x * Real.log r ≤ c / 3 * x * (6 * x) :=
      mul_le_mul_of_nonneg_left hlr_le (by positivity)
    have h4 : c * (2 * x ^ 2) ≤ c * f := mul_le_mul_of_nonneg_left hf_lo hc.le
    nlinarith
  rw [Real.rpow_one, pow_zero, one_mul, one_mul]
  exact Real.exp_le_exp.mpr (by linarith)
end Formalism.MainNotions.N
