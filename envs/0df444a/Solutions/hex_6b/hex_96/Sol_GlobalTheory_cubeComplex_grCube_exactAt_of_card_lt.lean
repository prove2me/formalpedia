-- Prove2me | solution 1 for GlobalTheory.cubeComplex_grCube_exactAt_of_card_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:54.028042+00:00
-- url     : https://prove2.me/submissions/87ff4be8-672c-4e24-8a92-0a19e0ee7909

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_c9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGrFreeFiniteAndExactAt
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Theorems.hex_92.hex_b5.Thm_GlobalTheory_exactAt_quot_of_shortExact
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
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type)
    [CommRing R] [IsNoetherianRing R] (q : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M]
      [IsScalarTower R (MvPolynomial ι R) M] (ℳ : ℤ → Submodule R M) [PolyGradedSMul ι ℳ]
      [Decomposition ℳ], Module.Finite (MvPolynomial ι R) M →
      ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → ∀ p, Fintype.card ι < p + q →
        (cubeComplex (grCube ι ℳ n)).ExactAt p := by
  induction q with
  | zero =>
    intro M _ _ _ _ ℳ _ _ _
    exact ⟨0, fun n _ p hp => (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (isZero_cubeComplex_homology _ hp)⟩
  | succ q ih =>
    intro M _ _ _ _ ℳ _ _ _
    obtain ⟨r, d, f, hf, hs⟩ := exists_graded_surjection (ι := ι) ℳ
    letI : Decomposition (grSub (grFree ι R d) (LinearMap.ker f)) :=
      grSubDecomposition _ hf.isHomogeneous_ker
    obtain ⟨a, ha⟩ := ih (LinearMap.ker f) (grSub (grFree ι R d) (LinearMap.ker f)) inferInstance
    obtain ⟨b, hb⟩ := (cubeComplex_grFree_finite_and_exactAt ι R r d).2
    refine ⟨max a b, fun n hn p hp => ?_⟩
    exact exactAt_quot_of_shortExact ((hf.shortExact_ker hs).cubeComplex_shortExact n) p
      (hb n (le_of_max_le_right hn) p) (ha n (le_of_max_le_left hn) (p + 1) (by omega))
end GlobalTheory
