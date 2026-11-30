-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.integrable_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:29:17.016951+00:00
-- url     : https://prove2.me/submissions/e8e0651c-acdd-4aa0-952a-899e122b2fc0

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_b0.hex_63.Thm_Formalism_MainNotions_LeviCoordinates_unitary_group_mul_mem
import Theorems.hex_fe.hex_94.Thm_Formalism_MainNotions_LeviCoordinates_BData_mp_left
import Theorems.hex_5d.hex_d5.Thm_Formalism_MainNotions_LeviCoordinates_BData_ae_mem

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
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ) (he : X.ConvolutionKernelIntegrable)
    {g : Mat X.k X.r} (hg : g ∈ X.G) :
    Integrable (fun y => X.e (Matrix.of y) • X.Φ B χ (g * Matrix.of y)) X.μG := by
  obtain ⟨M, hM⟩ := hχ.2.2.2.1
  have hm : AEStronglyMeasurable (fun y => X.Φ B χ (g * Matrix.of y)) X.μG :=
    hχ.2.2.1.comp_measurePreserving (mp_left hX hg)
  refine he.smul_bdd M hm ?_
  filter_upwards [ae_mem hX] with y hy
  exact hM _ (unitary_group_mul_mem hg hy)
end Formalism.MainNotions.LeviCoordinates.BData
