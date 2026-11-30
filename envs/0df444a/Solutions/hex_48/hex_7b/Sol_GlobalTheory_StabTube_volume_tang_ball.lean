-- Prove2me | solution 1 for GlobalTheory.StabTube.volume_tang_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:40:40.209389+00:00
-- url     : https://prove2.me/submissions/98adb8c9-0d21-4704-8c13-3e79ef6d41b7

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_a7.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PhiDiff
import Definitions.hex_db.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PolarDec
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_3e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptotic
import Theorems.hex_7b.hex_a9.Thm_GlobalTheory_StabTube_measurePreserving_tang

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI.RhsWLim PI.RhsWLim.W
open GlobalTheory GlobalTheory.StabTube
variable {k r : ℕ}
namespace GlobalTheory.StabTube
theorem _root_.solution (ρ : ℝ) : volume (tangEquiv k r '' Metric.ball 0 ρ) =
    volume (Metric.ball (0 : TrE k) ρ) * volume (Metric.ball (0 : lieE (Kw k r)) ρ) := by
  have ho : IsOpen (tangEquiv k r '' Metric.ball 0 ρ) := (tangEquiv k r).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hp : tang k r ⁻¹' (tangEquiv k r '' Metric.ball 0 ρ) = Metric.ball 0 ρ :=
    Set.preimage_image_eq _ (tangEquiv k r).injective
  rw [← measurePreserving_tang.measure_preimage ho.measurableSet.nullMeasurableSet, hp, ← Measure.prod_prod,
    ball_prod_same]
  rfl
end GlobalTheory.StabTube
