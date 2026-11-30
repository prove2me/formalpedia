-- Prove2me | solution 1 for UpperTheory.Esk.HalfPlaneMeasureLemmas.measEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:44:46.966527+00:00
-- url     : https://prove2.me/submissions/c0c3b651-ca9b-4598-9adc-2b4955a65b7f

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
import Theorems.hex_9c.hex_f0.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_openEmb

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
theorem _root_.solution : MeasurableEmbedding val :=
  openEmb.measurableEmbedding
end UpperTheory.Esk.HalfPlaneMeasureLemmas
