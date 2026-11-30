-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.idempotent_translate_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:58:14.5776+00:00
-- url     : https://prove2.me/submissions/cb1970eb-2727-4c2c-8fc8-67f4646c04b8

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_69.hex_ae.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_inner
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
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {g y : Mat X.k X.r} (hg : g ∈ X.G) (hy : y ∈ X.G) : X.E2 g (g * y) = X.e y := by
  show (fdegH X.μG X.σ X.w : ℂ) * star ⟪X.σ g X.w, X.σ (g * y) X.w⟫_ℂ =
    (fdegH X.μG X.σ X.w : ℂ) * star ⟪X.w, X.σ y X.w⟫_ℂ
  rw [discrete_series_map_mul hX.2.1 hg hy, ContinuousLinearMap.comp_apply, discrete_series_inner hX.2.1 hg]
end Formalism.MainNotions.LeviCoordinates.BData
