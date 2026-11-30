-- Prove2me | solution 1 for PositivityTheory.Tls2.Ming3.LawX.nabs_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:15.223366+00:00
-- url     : https://prove2.me/submissions/fa3a221b-98c5-4617-8272-a1ff5d6447fc

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_85.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaPairDetTwist
import Definitions.hex_06.hex_15.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_RealPowerProductEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3 PositivityTheory.Tls2.Ming3.LawX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Tls2.Ming3.LawX
theorem _root_.solution (x : kˣ) : nabs k x⁻¹ = (nabs k x)⁻¹ := by
  have h := nabs_mul' k x⁻¹ x
  rw [inv_mul_cancel, show nabs k 1 = 1 by simp [nabs]] at h
  exact eq_inv_of_mul_eq_one_left h.symm
end PositivityTheory.Tls2.Ming3.LawX
