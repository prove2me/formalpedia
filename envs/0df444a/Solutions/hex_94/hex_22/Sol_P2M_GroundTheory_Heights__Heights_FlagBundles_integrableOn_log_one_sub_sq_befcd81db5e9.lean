-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_integrableOn_log_one_sub_sq_befcd81db5e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:22:30.396983+00:00
-- url     : https://prove2.me/submissions/71e2bf0b-dafd-479b-be23-865a115d1b08

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution :
    IntegrableOn (fun c : ℝ => Real.log ((1 - c ^ 2) / 4)) (Icc (-1) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have i₁ : IntervalIntegrable (fun c => Real.log (1 - c)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 2) (b := 0)).comp_sub_left 1
    norm_num at this
    exact this
  have i₂ : IntervalIntegrable (fun c => Real.log (c + 1)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2)).comp_add_right 1
    norm_num at this
    exact this
  have i₃ : IntegrableOn (fun c => Real.log (1 - c) + Real.log (c + 1) - Real.log 4) (Ioo (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp ((i₁.add i₂).sub intervalIntegrable_const)
  refine i₃.congr_fun (fun c hc => ?_) measurableSet_Ioo
  obtain ⟨a, b⟩ := hc
  rw [show (1 - c ^ 2) / 4 = (1 - c) * (c + 1) / 4 by ring,
    Real.log_div (by nlinarith) (by norm_num), Real.log_mul (by linarith) (by linarith)]
end GroundTheory.Heights₂.Heights.FlagBundles
