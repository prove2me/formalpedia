-- Prove2me | solution 1 for UpperTheory.Esk.HalfPlaneMeasureLemmas.openEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:32:43.377806+00:00
-- url     : https://prove2.me/submissions/e25092e7-ecae-45a8-ab2e-5ddaa09187ab

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
import Theorems.hex_c3.hex_ab.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_isOpen_U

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
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HalfPlaneMeasureLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.HalfPlaneMeasureLemmas
theorem _root_.solution : Topology.IsOpenEmbedding val :=
  isOpen_U.isOpenEmbedding_subtypeVal
end UpperTheory.Esk.HalfPlaneMeasureLemmas
