-- Prove2me | solution 1 for GlobalTheory.finite_cubeComplex_grCube_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:29.732309+00:00
-- url     : https://prove2.me/submissions/01c22cf3-13f3-4a9c-8f36-97423f79890b

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_c9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGrFreeFiniteAndExactAt
import Definitions.hex_4d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteHomologyCubeComplexGradedModule
import Theorems.hex_4a.hex_a8.Thm_GlobalTheory_GradedShortExact_cubeComplex_shortExact
import Theorems.hex_a0.hex_eb.Thm_GlobalTheory_IsGradedMap_isHomogeneous_ker
import Theorems.hex_9e.hex_88.Thm_GlobalTheory_IsGradedMap_shortExact_ker
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_cubeComplex_grFree_finite_and_exactAt
import Theorems.hex_c4.hex_01.Thm_GlobalTheory_exists_graded_surjection
import Theorems.hex_db.hex_e9.Thm_GlobalTheory_isZero_cubeComplex_homology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
namespace GlobalTheory
private theorem finite_of_exact_of_finite {R A B C : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) (hA : Module.Finite R A)
    (hC : Module.Finite R C) : Module.Finite R B :=
  have := isNoetherian_of_range_eq_ker f g h.linearMap_ker_eq.symm
  inferInstance
end GlobalTheory
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R] [IsNoetherianRing R]
      (M : Type) [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M]
      [IsScalarTower R (MvPolynomial ι R) M] (ℳ : ℤ → Submodule R M) [PolyGradedSMul ι ℳ]
      [Decomposition ℳ], Module.Finite (MvPolynomial ι R) M →
      ∀ n p, Module.Finite R ((cubeComplex (grCube ι ℳ n)).homology p) := by
  intro ι _ _ R _ _
  suffices key : ∀ (j p : ℕ), Fintype.card ι < p + j →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M]
      [IsScalarTower R (MvPolynomial ι R) M] (ℳ : ℤ → Submodule R M) [PolyGradedSMul ι ℳ]
      [Decomposition ℳ], Module.Finite (MvPolynomial ι R) M →
      ∀ n, Module.Finite R ((cubeComplex (grCube ι ℳ n)).homology p) by
    intro M _ _ _ _ ℳ _ _ hM n p
    exact key (Fintype.card ι + 1) p (by omega) M ℳ hM n
  intro j
  induction j with
  | zero =>
    intro p hp M _ _ _ _ ℳ _ _ _ n
    have := ModuleCat.subsingleton_of_isZero
      (isZero_cubeComplex_homology (grCube ι ℳ n) (p := p) hp)
    infer_instance
  | succ j ih =>
    intro p hp M _ _ _ _ ℳ _ _ hM n
    obtain ⟨r, d, g, hg, hs⟩ := exists_graded_surjection (ι := ι) ℳ
    let _ := grSubDecomposition (grFree ι R d) hg.isHomogeneous_ker
    have hK := ih (p + 1) (by omega) _ (grSub (grFree ι R d) (LinearMap.ker g)) inferInstance n
    have hF := (cubeComplex_grFree_finite_and_exactAt ι R r d).1 n p
    have hse := (hg.shortExact_ker hs).cubeComplex_shortExact n
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hse.homology_exact₃ p (p + 1) rfl)
    exact finite_of_exact_of_finite hex hF hK
end GlobalTheory
