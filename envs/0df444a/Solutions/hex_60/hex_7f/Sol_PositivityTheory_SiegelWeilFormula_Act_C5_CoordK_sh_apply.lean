-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.sh_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:28.288528+00:00
-- url     : https://prove2.me/submissions/df2e9978-11c2-47ef-abc4-252cd6c5cc7e

import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Definitions.hex_94.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableProdSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {U N Z N' : Type} [AddCommGroup U] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup N']
  [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Z] [MeasurableSpace N']
  [MeasurableAdd₂ U] [MeasurableAdd₂ N] [MeasurableAdd₂ Z] [MeasurableAdd₂ N'] [MeasurableNeg Z] [MeasurableSub₂ Z]
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution {τ : U × N' → Z} (hτ : Measurable τ) (w : N' × (U × Z)) :
    sh τ hτ w = (w.1, (w.2.1, w.2.2 + τ (w.2.1, w.1))) := rfl
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
