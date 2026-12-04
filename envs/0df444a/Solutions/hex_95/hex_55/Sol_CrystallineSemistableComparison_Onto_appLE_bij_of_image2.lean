-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.appLE_bij_of_image2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:18:17.425907+00:00
-- url     : https://prove2.me/submissions/c82c2337-453f-4317-9083-4727f9d19021

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (U : Y.Opens) (V : X.Opens)
    (hU : f ''ᵁ V = U) (e : V ≤ f ⁻¹ᵁ U) : Function.Bijective (f.appLE U V e).hom := by
  subst hU
  rw [← Scheme.Hom.appIso_hom']
  exact (f.appIso V).commRingCatIsoToRingEquiv.bijective
end CrystallineSemistableComparison.Onto
