-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.pref_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:31.989565+00:00
-- url     : https://prove2.me/submissions/459c0228-084e-4eb8-bc68-b427fe2d06c6

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_d0.hex_13.Thm_P2M_GlobalTheory_CompanionTheory_HalfIntPR_cpow_ne__037469d21f5f
import Theorems.hex_8f.hex_93.Thm_GlobalTheory_CompanionTheory_HalfIntPR_w_im_pos
import Theorems.hex_37.hex_af.Thm_GlobalTheory_CompanionTheory_HalfIntPR_u_ne
import Theorems.hex_9f.hex_a8.Thm_GlobalTheory_CompanionTheory_HalfIntPR_v_ne
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution (L k ν : ℕ) (hL : 0 < L) (z : ℍ) : Differentiable ℂ fun s => pref L k ν s z := by
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hu := u_ne (w_im_pos z) (-1 / (z : ℂ)).re
  have hv := v_ne (w_im_pos z) (-1 / (z : ℂ)).re
  intro s
  unfold pref KK al be om
  refine DifferentiableAt.div (DifferentiableAt.mul ?_ ?_) (DifferentiableAt.mul ?_ ?_) ?_
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hy)
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hLc)
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hu)
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hv)
  · exact mul_ne_zero (cpow_ne' hu _) (cpow_ne' hv _)
end GlobalTheory.CompanionTheory.HalfIntPR
