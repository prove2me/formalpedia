-- Prove2me | solution 1 for UpperTheory.Esk.AnnihilatorQuotientResidues.embed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:11:16.169094+00:00
-- url     : https://prove2.me/submissions/4322956a-4dd7-42a1-ac89-5e70dece86e3

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e2.hex_98.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ActionIntegralSwapProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.AnnihilatorQuotientResidues
variable {G Y : Type} [Group G] [MeasurableSpace Y] [MulAction G Y] {μ : Measure Y}
namespace UpperTheory.Esk.AnnihilatorQuotientResidues
theorem _root_.solution (hP : Pres G μ) (g : G) : MeasurableEmbedding (fun y : Y => g • y) :=
  (actEquiv hP g).measurableEmbedding
end UpperTheory.Esk.AnnihilatorQuotientResidues
