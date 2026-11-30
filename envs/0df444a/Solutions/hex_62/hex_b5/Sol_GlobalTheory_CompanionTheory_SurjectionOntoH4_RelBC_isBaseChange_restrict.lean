-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.isBaseChange_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:12.639139+00:00
-- url     : https://prove2.me/submissions/824fb4af-649f-4e5c-ae54-b159a1cd5138

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
theorem _root_.solution {P Q U M V N : Type*} [CommRing P] [CommRing Q] [Algebra P Q] [Module.Flat P Q]
    [AddCommGroup U] [Module P U] [AddCommGroup M] [Module P M] [AddCommGroup V] [Module P V] [Module Q V]
    [IsScalarTower P Q V] [AddCommGroup N] [Module P N] [Module Q N] [IsScalarTower P Q N]
    (f : M →ₗ[P] N) (hf : IsBaseChange Q f) (u : U →ₗ[P] M) (hu : Function.Injective u) (g : U →ₗ[P] V)
    (j : V →ₗ[Q] N) (hj : Function.Injective j) (hg : ∀ x, j (g x) = f (u x))
    (hs : ∀ v, j v ∈ Submodule.span Q (Set.range fun x => f (u x))) : IsBaseChange Q g := by
  have hc : ∀ z : Q ⊗[P] U, j (g.liftBaseChange Q z) = hf.equiv (u.lTensor Q z) := by
    intro z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s m => simp [hg]
  have hinj : Function.Injective (g.liftBaseChange Q) := fun x y h => by
    have h2 := congrArg j h
    rw [hc, hc] at h2
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := Q) u hu (hf.equiv.injective h2)
  have hsurj : Function.Surjective (g.liftBaseChange Q) := by
    intro v
    have h3 : j v ∈ LinearMap.range (j ∘ₗ g.liftBaseChange Q) := by
      refine (Submodule.span_le.2 ?_) (hs v)
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ x, by simp [hg]⟩
    obtain ⟨z, hz⟩ := h3
    exact ⟨z, hj hz⟩
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective (g.liftBaseChange Q) ⟨hinj, hsurj⟩) fun x => ?_
  change (g.liftBaseChange Q) (1 ⊗ₜ x) = g x
  rw [LinearMap.liftBaseChange_tmul, one_smul]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
