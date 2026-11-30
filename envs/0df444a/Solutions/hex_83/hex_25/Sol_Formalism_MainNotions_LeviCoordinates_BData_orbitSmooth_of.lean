-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.orbitSmooth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:40.247959+00:00
-- url     : https://prove2.me/submissions/f082e79e-bd01-4b15-a201-470a857d0900

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
import Theorems.hex_eb.hex_1f.Thm_Formalism_MainNotions_LeviCoordinates_smooth_vectors_translate_unitary
import Theorems.hex_8f.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_map_mul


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
open scoped InnerProductSpace ENNReal ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) (hw : X.LowSmooth) : X.OrbitSmooth :=
  fun _ hg => smooth_vectors_translate_unitary (fun _ ha _ hb => discrete_series_map_mul hX.2.1 ha hb) hw hg
end Formalism.MainNotions.LeviCoordinates.BData
