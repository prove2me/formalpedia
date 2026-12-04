-- Prove2me | solution 1 for GlobalTheory.RayMaximal.eq_of_forall_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:15:08.928817+00:00
-- url     : https://prove2.me/submissions/eca8da28-c6af-4ca4-8202-c5dc2887187f

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayMaximal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayMaximal
theorem _root_.solution {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {σ τ : L ≃ₐ[K] L} (h : ∀ χ : (L ≃ₐ[K] L) →* ℂˣ, χ σ = χ τ) : σ = τ := by
  by_contra hne
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := mul_comm' }
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (L ≃ₐ[K] L) ℂ
    (mt mul_inv_eq_one.1 hne)
  exact hχ (by rw [map_mul, map_inv, h χ, mul_inv_cancel])
end GlobalTheory.RayMaximal
