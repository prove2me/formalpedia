-- Prove2me | solution 1 for GlobalTheory.proj_smul_of_mem_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T23:36:10.607028+00:00
-- url     : https://prove2.me/submissions/0607d61b-d334-416c-87a5-b041ec0559f7

import Mathlib
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_XSmulMemWeightedHomogeneousSubmodule
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_WeightAddLeOfMemSupportDividedContraction
import Definitions.hex_b7.hex_89.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsGradedMapLinearCombination
import Theorems.hex_f6.hex_c7.Thm_GlobalTheory_proj_grShift
import Theorems.hex_e8.hex_0d.Thm_GlobalTheory_isGradedMap_toSpanSingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DirectSum MvPolynomial
noncomputable section
open GlobalTheory
open GradedHilbert
variable {ι : Type*} {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M]
  {N : Type*} [AddCommGroup N] [Module R N] [Module (MvPolynomial ι R) N]
  {P : Type*} [AddCommGroup P] [Module R P] [Module (MvPolynomial ι R) P]
variable [IsScalarTower R (MvPolynomial ι R) M] [IsScalarTower R (MvPolynomial ι R) N]
namespace GlobalTheory
theorem _root_.solution (ℳ : ℤ → Submodule R M) [Decomposition ℳ] [PolyGradedSMul ι ℳ]
    (p : MvPolynomial ι R) {d : ℤ} {m : M} (hm : m ∈ ℳ d) (n : ℤ) :
    proj ℳ n (p • m) = proj (polyGrading ι R) (n - d) p • m := by
  have := (isGradedMap_toSpanSingleton (ι := ι) ℳ hm).proj_apply n p
  rwa [proj_grShift] at this
end GlobalTheory
