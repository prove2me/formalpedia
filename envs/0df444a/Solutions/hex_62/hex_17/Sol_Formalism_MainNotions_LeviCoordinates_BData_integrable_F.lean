-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.integrable_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:17:39.498711+00:00
-- url     : https://prove2.me/submissions/c9b37b41-1c24-4809-bfb1-6f5dca695b24

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_e6.hex_94.Thm_Formalism_MainNotions_LeviCoordinates_BData_meas_F
import Theorems.hex_82.hex_a9.Thm_Formalism_MainNotions_LeviCoordinates_BData_integrable_conv
import Theorems.hex_fe.hex_94.Thm_Formalism_MainNotions_LeviCoordinates_BData_mp_left
import Theorems.hex_b0.hex_63.Thm_Formalism_MainNotions_LeviCoordinates_unitary_group_mul_mem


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
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ) (he : X.ConvolutionKernelIntegrable)
    {x g : Mat X.k X.r} (hx : x ∈ X.G) (hg : g ∈ X.G) :
    Integrable (fun y => X.E2 g (Matrix.of y) • X.Φ B χ (x * Matrix.of y)) X.μG := by
  have h1 : Integrable (fun y => X.e (Matrix.of y) • X.Φ B χ (x * g * Matrix.of y)) X.μG :=
    integrable_conv hX hχ he (unitary_group_mul_mem hx hg)
  have h2 := h1.congr (subst hX B χ x hg).symm
  exact ((mp_left hX hg).integrable_comp (meas_F hX hχ hx g)).1 h2
end Formalism.MainNotions.LeviCoordinates.BData
