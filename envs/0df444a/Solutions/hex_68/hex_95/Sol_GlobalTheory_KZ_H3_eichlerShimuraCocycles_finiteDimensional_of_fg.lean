-- Prove2me | solution 1 for GlobalTheory.KZ.H3.eichlerShimuraCocycles_finiteDimensional_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:30.579702+00:00
-- url     : https://prove2.me/submissions/21bc1669-423e-4a47-895a-57807d7d4360

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraCocyclesGammaOneGammaZeroFiniteDim
import Theorems.hex_f0.hex_da.Thm_GlobalTheory_KZ_H3_eichlerShimuraCocycle_eq_zero_of_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3
namespace GlobalTheory.KZ.H3
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) [Group.FG Γ] (w : ℕ) :
    FiniteDimensional ℂ (GlobalTheory.HeckeFamilyMatrices.Z1 Γ w) := by
  obtain ⟨S, hS⟩ := (Group.fg_def).1 (inferInstance : Group.FG Γ)
  haveI : Module.Finite ℂ (Polynomial.degreeLT ℂ (w + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv ℂ (w + 1)).symm
  let g : GlobalTheory.HeckeFamilyMatrices.Z1 Γ w →ₗ[ℂ] (S → Polynomial.degreeLT ℂ (w + 1)) :=
    LinearMap.pi fun s => LinearMap.codRestrict (Polynomial.degreeLT ℂ (w + 1))
      ((LinearMap.proj (s : Γ)).comp (GlobalTheory.HeckeFamilyMatrices.Z1 Γ w).subtype) (fun z => z.2.1 s)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h0 := eichlerShimuraCocycle_eq_zero_of_closure Γ w z (S : Set Γ) hS (fun s hs => by
      have := congrArg Subtype.val (congrFun hz ⟨s, hs⟩)
      exact this)
    exact Subtype.ext h0
  exact Module.Finite.of_injective g hg
end GlobalTheory.KZ.H3
