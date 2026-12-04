-- Prove2me | solution 1 for GlobalTheory.T.finite_homology_cubeComplex_gradedModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:38:51.087472+00:00
-- url     : https://prove2.me/submissions/306cc904-5e74-4745-aa19-9d0816e77eb4

import Mathlib
import Definitions.hex_4d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteHomologyCubeComplexGradedModule
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_18.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteHomologyCubeComplexGradedModuleStatement
import Theorems.hex_81.hex_20.Thm_GlobalTheory_finite_cubeComplex_grCube_homology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R] [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M] [IsScalarTower R (MvPolynomial ι R) M] (ℳ : ℤ → Submodule R M) [PolyGradedSMul ι ℳ] [Decomposition ℳ], Module.Finite (MvPolynomial ι R) M → ∀ n p, Module.Finite R ((cubeComplex (grCube ι ℳ n)).homology p) := by
  first | exact @GlobalTheory.finite_cubeComplex_grCube_homology | exact GlobalTheory.finite_cubeComplex_grCube_homology | (intros; apply GlobalTheory.finite_cubeComplex_grCube_homology <;> assumption)
end _root_.GlobalTheory.T
