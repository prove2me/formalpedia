-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.isBaseChange_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:42.878149+00:00
-- url     : https://prove2.me/submissions/316f4ffb-0b6f-486a-99e1-810119177d88

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_isBaseChange_of_pushout
import Theorems.hex_62.hex_b5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_isBaseChange_restrict
import Theorems.hex_4c.hex_67.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_mem_span_of_mem_span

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
theorem _root_.solution {P Q R₀ R M N U V : Type*} [CommRing P] [CommRing Q] [CommRing R₀] [CommRing R]
    [Algebra P Q] [Algebra P R₀] [Algebra P R] [Algebra Q R] [Algebra R₀ R] [IsScalarTower P Q R] [IsScalarTower P R₀ R]
    [Algebra.IsPushout P Q R₀ R] [Module.Flat P Q] [AddCommGroup M] [Module P M] [Module R₀ M] [IsScalarTower P R₀ M]
    [AddCommGroup N] [Module R N] [Module R₀ N] [IsScalarTower R₀ R N] [AddCommGroup U] [Module P U]
    [AddCommGroup V] [Module P V] [Module Q V] [IsScalarTower P Q V]
    (φ : M →ₗ[R₀] N) (hφ : IsBaseChange R φ) (u : U →ₗ[P] M) (hu : Function.Injective u)
    (hU : ∀ (c : R₀) x, ∃ x', u x' = c • u x) (g : U →ₗ[P] V) (j : V →+ N) (hj : Function.Injective j)
    (hq : ∀ (q : Q) v, j (q • v) = algebraMap Q R q • j v) (hg : ∀ x, j (g x) = φ (u x))
    (hs : ∀ v, j v ∈ Submodule.span R (Set.range fun x => φ (u x))) : IsBaseChange Q g := by
  letI : Module Q N := Module.compHom N (algebraMap Q R)
  letI : Module P N := Module.compHom N (algebraMap P R)
  haveI : IsScalarTower Q R N := ⟨fun q r n => by
    change (q • r) • n = algebraMap Q R q • (r • n)
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower P Q N := ⟨fun p q n => by
    change algebraMap Q R (p • q) • n = algebraMap P R p • algebraMap Q R q • n
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul]⟩
  let f : M →ₗ[P] N :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun p x => by
        change φ (p • x) = algebraMap P R p • φ x
        rw [← algebraMap_smul R₀ p x, map_smul, ← algebraMap_smul R (algebraMap P R₀ p),
          ← IsScalarTower.algebraMap_apply] }
  have hf : IsBaseChange Q f := isBaseChange_of_pushout φ f (fun _ => rfl) hφ
  let jq : V →ₗ[Q] N := { toFun := j, map_add' := map_add j, map_smul' := hq }
  refine isBaseChange_restrict f hf u hu g jq hj hg fun v => ?_
  refine mem_span_of_mem_span (Set.range (algebraMap R₀ R)) (fun r => ?_) _ ?_ (hs v)
  · have hpo : IsBaseChange Q (IsScalarTower.toAlgHom P R₀ R).toLinearMap := Algebra.IsPushout.out
    induction r using hpo.inductionOn with
    | zero => exact Submodule.zero_mem _
    | tmul m => exact Submodule.subset_span ⟨m, rfl⟩
    | smul s n h => exact Submodule.smul_mem _ s h
    | add a b ha hb => exact Submodule.add_mem _ ha hb
  · rintro _ ⟨c, rfl⟩ _ ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := hU c x
    refine ⟨x', ?_⟩
    change φ (u x') = _
    rw [hx', map_smul]
    exact (algebraMap_smul R c _).symm
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
