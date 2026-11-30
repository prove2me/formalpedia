-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.isBaseChange_of_pushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:11.441298+00:00
-- url     : https://prove2.me/submissions/4dce33d6-8a46-4d08-86a9-f7b461d21c30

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
theorem _root_.solution {P Q R₀ R M N : Type*} [CommRing P] [CommRing Q] [CommRing R₀] [CommRing R]
    [Algebra P Q] [Algebra P R₀] [Algebra P R] [Algebra Q R] [Algebra R₀ R] [IsScalarTower P Q R] [IsScalarTower P R₀ R]
    [Algebra.IsPushout P Q R₀ R] [AddCommGroup M] [Module P M] [Module R₀ M] [IsScalarTower P R₀ M]
    [AddCommGroup N] [Module P N] [Module Q N] [Module R N] [Module R₀ N] [IsScalarTower P Q N] [IsScalarTower Q R N]
    [IsScalarTower R₀ R N] (φ : M →ₗ[R₀] N) (f : M →ₗ[P] N) (e : ∀ x, f x = φ x) (hφ : IsBaseChange R φ) :
    IsBaseChange Q f := by
  have hc : (f.liftBaseChange Q : Q ⊗[P] M → N) =
      φ.liftBaseChange R ∘ (Algebra.IsPushout.cancelBaseChange P Q R₀ R M).symm := by
    funext z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul s m => simp [e]
  have hb : Function.Bijective (φ.liftBaseChange R) := by
    have : (φ.liftBaseChange R : R ⊗[R₀] M → N) = hφ.equiv := by
      funext z
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul s m => simp
    rw [this]
    exact hφ.equiv.bijective
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective (f.liftBaseChange Q) ?_) fun x => ?_
  swap
  · change (f.liftBaseChange Q) (1 ⊗ₜ x) = f x
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  rw [hc]
  exact hb.comp (LinearEquiv.bijective _)
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
