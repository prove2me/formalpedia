-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LeviCoordinates_BData_meas___89d0edcdfde8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:49.553834+00:00
-- url     : https://prove2.me/submissions/a78ce120-c41f-4370-84b9-4c77d65adae1

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_fe.hex_94.Thm_Formalism_MainNotions_LeviCoordinates_BData_mp_left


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
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ) {x : Mat X.k X.r} (hx : x ∈ X.G) :
    AEStronglyMeasurable (fun y => X.Φ B χ (x * Matrix.of y)) X.μG :=
  hχ.2.2.1.comp_measurePreserving (mp_left hX hx)
end Formalism.MainNotions.LeviCoordinates.BData
