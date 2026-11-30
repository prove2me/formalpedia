-- Prove2me | solution 1 for PositivityTheory.Tls2.Ming3.LawX.rpow_product_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:17.347135+00:00
-- url     : https://prove2.me/submissions/1d1559f7-c461-4ad7-87c0-884662804c70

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
theorem _root_.solution {A D : ℝ} (hA : 0 < A) (hD : 0 < D) (r t : ℝ) :
    A ^ (-(r + t) / 2) * (A * D) ^ (r / 2) * (A ^ (t / 2) * D ^ (-r / 2)) = 1 := by
  have : A ^ (-(r + t) / 2) * (A * D) ^ (r / 2) * (A ^ (t / 2) * D ^ (-r / 2)) =
      A ^ (-(r + t) / 2 + r / 2 + t / 2) * D ^ (r / 2 + -r / 2) := by
    rw [Real.mul_rpow hA.le hD.le, Real.rpow_add hA, Real.rpow_add hA, Real.rpow_add hD]; ring
  rw [this, show -(r + t) / 2 + r / 2 + t / 2 = (0 : ℝ) by ring, show r / 2 + -r / 2 = (0 : ℝ) by ring]
  simp
end PositivityTheory.Tls2.Ming3.LawX
