-- Prove2me | solution 1 for FourierJacobi.Analysis.hasSum_i1r3c_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:25:09.989842+00:00
-- url     : https://prove2.me/submissions/9d7d32f2-c29f-4f31-8960-4e0c534d22c8

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_86.hex_ee.Thm_FourierJacobi_Analysis_i1_qinv_eq
import Theorems.hex_60.hex_fd.Thm_FourierJacobi_Analysis_i1_summable_norm_prob_tail
import Theorems.hex_57.hex_f9.Thm_FourierJacobi_Analysis_i1_hasSum_product
import Theorems.hex_2d.hex_9c.Thm_FourierJacobi_Analysis_i1r3c_master_reindexed
import Theorems.hex_ce.hex_a7.Thm_FourierJacobi_Analysis_hasSum_collisionProbability_tail
import Theorems.hex_f9.hex_08.Thm_FourierJacobi_Analysis_hasSum_i1r3c_raw
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_45.hex_61.Thm_FourierJacobi_Analysis_i1r10DepthEquiv_val
import Theorems.hex_90.hex_87.Thm_FourierJacobi_Analysis_i1r10Equiv_val
import Theorems.hex_7d.hex_f5.Thm_FourierJacobi_Analysis_masterTerm_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
import Theorems.hex_f6.hex_d6.Thm_FourierJacobi_Analysis_summable_norm_i1r3c_raw
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.i1r10DepthEquiv_val
attribute [local simp] FourierJacobi.Analysis.i1r10Equiv_val
attribute [local simp] FourierJacobi.Analysis.masterTerm_zero
attribute [local simp] FourierJacobi.Analysis.shellMonomial_zero



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ)
    (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q-1 ≠ 0)
    (hqt : q*t^2=1) (h : GeometricRange t d U V T) :
    HasSum (fun p : I1Cell 5 => masterTerm q t d U V T 1 p.val)
      (((1 - t ^ 2) ^ 3 * d * (T * V)^2 / t) * (1 - d * T * V * t)⁻¹ * (1 - (T * V) ^ 2 * t ^ 2)⁻¹ * (q⁻¹ * (1 - q⁻¹)⁻¹)) := by
  have hq : ‖q⁻¹‖ < 1 := by rw [i1_qinv_eq q t ht hqt]; exact h.t2
  have hs := hasSum_i1r3c_raw t d U V T ht 1 (by omega) h.p h.e
  have hn := summable_norm_i1r3c_raw t d U V T ht 1 (by omega) h.p h.e
  apply i1r3cDepthEquiv.hasSum_iff.mp
  have hg := hasSum_collisionProbability_tail q 0 hq
  simp only [Nat.add_zero, zero_add, pow_one] at hg
  convert i1_hasSum_product (fun p : I1R3CRow => i1Raw t d U V T p.val 1)
    (fun c : ℕ => collisionProbability q (c+1)) _ _ hs hg hn
    (i1_summable_norm_prob_tail q hq) using 1
  exact funext fun p => i1r3c_master_reindexed q t d U V T ht hqt p
end FourierJacobi.Analysis
