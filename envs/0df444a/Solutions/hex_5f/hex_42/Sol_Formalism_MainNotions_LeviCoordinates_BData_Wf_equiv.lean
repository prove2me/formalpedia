-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.Wf_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:18.14218+00:00
-- url     : https://prove2.me/submissions/a007e055-ca8d-44c4-9528-13466de523a1

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_b0.hex_63.Thm_Formalism_MainNotions_LeviCoordinates_unitary_group_mul_mem
import Theorems.hex_09.hex_d5.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData___equiv_3b2daae3637c
import Theorems.hex_5d.hex_d5.Thm_Formalism_MainNotions_LeviCoordinates_BData_ae_mem
import Theorems.hex_82.hex_a9.Thm_Formalism_MainNotions_LeviCoordinates_BData_integrable_conv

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
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (hs : X.OrbitSmooth) {χ : Mat X.k X.r → ℝ}
    (hχ : X.IsCut B χ) (he : X.ConvolutionKernelIntegrable) : IsSPsiEquiv X.z X.ψ X.π (X.Wf B χ) := by
  intro h hh m hm g hg
  unfold Wf rconv
  have h1 : ∀ᵐ y ∂X.μG, X.e (Matrix.of y) • X.Φ B χ (h * m * g * Matrix.of y) =
      X.ψ m • X.π h (X.e (Matrix.of y) • X.Φ B χ (g * Matrix.of y)) := by
    filter_upwards [ae_mem hX] with y hy
    rw [Matrix.mul_assoc (h * m) g, Φ_equiv hX hB hs hχ h hh m hm _ (unitary_group_mul_mem hg hy), map_smul, smul_comm]
  rw [integral_congr_ae h1, integral_smul, ContinuousLinearMap.integral_comp_comm _ (integrable_conv hX hχ he hg)]
end Formalism.MainNotions.LeviCoordinates.BData
