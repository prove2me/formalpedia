-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFSmooth.modulus_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:24.01148+00:00
-- url     : https://prove2.me/submissions/cb983723-b7a7-4722-942f-caae0bf859f6

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_20.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerSmooth
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.LFS
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFSmooth
theorem _root_.solution {u : GL (Fin 3) F} (hu : u ∈ GLnLocal.integralGL F 3) :
    modulus ((GeneralLinearGroup.det u : Fˣ) : F) = 1 := by
  have key : ∀ w ∈ GLnLocal.integralGL F 3,
      modulus ((GeneralLinearGroup.det w : Fˣ) : F) ≤ 1 := by
    rintro _ ⟨v, rfl⟩
    rw [modulus_le_one_iff]
    have h : ((GeneralLinearGroup.det (GLnLocal.integralGLHom F 3 v) : Fˣ) : F) =
        (𝒪[F]).subtype (v : Matrix (Fin 3) (Fin 3) 𝒪[F]).det := by
      rw [RingHom.map_det]
      rfl
    rw [h]
    exact Subtype.property _
  have h1 := key u hu
  have h2 := key u⁻¹ (inv_mem hu)
  rw [map_inv, Units.val_inv_eq_inv_val, modulus_inv] at h2
  exact le_antisymm h1 ((inv_le_one₀ (modulus_pos (Units.ne_zero _))).1 h2)
end GlobalTheory.CompanionTheory.LFSmooth
