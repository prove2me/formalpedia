-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_neg_one_one_4642579579b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:24:59.688793+00:00
-- url     : https://prove2.me/submissions/a749fbcf-35f5-4e77-8797-8022774a611c

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
import Theorems.hex_50.hex_69.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_zero_36fa03a9e5d4
import Theorems.hex_fc.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_succ_4194d3a14b3c
import Theorems.hex_6a.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_neg_one_pow_two_mul_d8051d5bb9a3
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
variable {S : Type*} [CommRing S]
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (k : ℕ) : kernelSum (-1 : S) 1 k = -(2 * k : S) := by
  induction k with
  | zero => simp [kernelSum_zero]
  | succ k ih =>
    rw [kernelSum_succ, ih, pow_succ (-1 : S) (2 * k), neg_one_pow_two_mul]
    push_cast
    ring
end GroundTheory.Heights₂.Heights.FlagBundles
