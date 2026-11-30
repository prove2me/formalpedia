-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_GKernelIdentity_proof_17effe80108a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:07.725429+00:00
-- url     : https://prove2.me/submissions/f4e1d4be-acf4-4b94-a432-1d6aff0b0fd2

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
import Theorems.hex_c6.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_add_mul_kernelSum_cf9e68a30f29
import Theorems.hex_86.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_one_one_190f0000e997
import Theorems.hex_2e.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_neg_one_neg_one_413ad60cf588
import Theorems.hex_68.hex_63.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_one_neg_one_1878f4691fbc
import Theorems.hex_45.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_neg_one_one_4642579579b2
import Theorems.hex_1e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eq_kernelSum_4084084eeee5
import Theorems.hex_e3.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_eval_gKernel_710f0b68f9a0
import Theorems.hex_ed.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_isHomogeneous_af9a0170f185
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace GKernelIdentity
theorem _root_.solution : GKernelIdentity.Statement := by
  intro R _ k
  refine ⟨?_, gKernel_isHomogeneous R k, ?_, ?_, ?_, ?_, fun c => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [gKernel_eq_kernelSum, add_mul_kernelSum]
  · rw [eval_gKernel, kernelSum_one_one]
  · rw [eval_gKernel, kernelSum_neg_one_neg_one]
  · rw [eval_gKernel, kernelSum_one_neg_one]
  · rw [eval_gKernel, kernelSum_neg_one_one]
  · have h := add_mul_kernelSum c (-1 : R) k
    rw [eval_gKernel, mul_comm]
    rw [neg_pow, pow_mul] at h
    rw [show c + -1 = c - 1 by ring] at h
    rw [h, pow_mul]
    simp
    ring
  · have h := add_mul_kernelSum (-1 : R) c k
    rw [eval_gKernel, mul_comm, show c - 1 = -1 + c by ring, h, pow_mul, pow_mul]
    simp
    ring
  · have h := add_mul_kernelSum (1 : R) c k
    rw [eval_gKernel, mul_comm, h]
    simp
  · have h := add_mul_kernelSum c (1 : R) k
    rw [eval_gKernel, mul_comm, h]
    simp
end GKernelIdentity
end GroundTheory.Heights₂.Heights.FlagBundles
