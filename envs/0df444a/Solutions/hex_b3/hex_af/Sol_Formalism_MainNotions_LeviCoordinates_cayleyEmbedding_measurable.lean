-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:53:30.462928+00:00
-- url     : https://prove2.me/submissions/fa119842-0700-4abd-a80a-7d742cbd34c4

import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Definitions.hex_f4.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SigmaFiniteRestrictSubgroup
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {P : Mat k r} (hP : IsCayleyU k r ε P) : MeasurableEmbedding (cayleyEmbedding (ε := ε) P) := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.1.1
  have h1 : Topology.IsClosedEmbedding (fun g : Formalism.REAL.UJ ε => (conjHomeomorphOfUnitDet P hu) (umat g)) :=
    (conjHomeomorphOfUnitDet P hu).isClosedEmbedding.comp (Formalism.REAL.isClosedEmbeddingMatrix _ ε).1
  have h2 : Topology.IsClosedEmbedding (cayleyEmbedding (ε := ε) P) := h1
  exact h2.measurableEmbedding
end Formalism.MainNotions.LeviCoordinates
