-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphericalVector.ord_det_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:15.225266+00:00
-- url     : https://prove2.me/submissions/2f622afb-7af3-4ccd-9e2a-72c762b82179

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_2a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramified
import Theorems.hex_6a.hex_99.Thm_GlobalTheory_CompanionTheory_SphericalVector_mem_O_iff
import Theorems.hex_43.hex_46.Thm_GroundTheory_LocalField_ord_units_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphericalVector
theorem _root_.solution {x : GL (Fin 2) F} (hx : x ∈ GLnLocal.integralGL F 2) :
    ord ((GeneralLinearGroup.det x : Fˣ) : F) = 0 := by
  obtain ⟨h1, h2⟩ := (GLnLocal.mem_integralGL_iff F 2).1 hx
  have key : ∀ y : GL (Fin 2) F, (∀ i j, y i j ∈ 𝒪[F]) →
      ((GeneralLinearGroup.det y : Fˣ) : F) ∈ 𝒪[F] := by
    intro y hy
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    exact sub_mem (mul_mem (hy _ _) (hy _ _)) (mul_mem (hy _ _) (hy _ _))
  have a := (mem_O_iff (Units.ne_zero _)).1 (key x h1)
  have b := (mem_O_iff (Units.ne_zero _)).1 (key x⁻¹ h2)
  rw [map_inv, ord_units_inv] at b
  omega
end GlobalTheory.CompanionTheory.SphericalVector
