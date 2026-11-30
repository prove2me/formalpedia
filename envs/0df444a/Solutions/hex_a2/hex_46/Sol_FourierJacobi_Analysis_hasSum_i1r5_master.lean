-- Prove2me | solution 1 for FourierJacobi.Analysis.hasSum_i1r5_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:25:53.927143+00:00
-- url     : https://prove2.me/submissions/5a87f4b0-bcf0-4353-8b96-d266318bfdec

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_86.hex_ee.Thm_FourierJacobi_Analysis_i1_qinv_eq
import Theorems.hex_93.hex_95.Thm_FourierJacobi_Analysis_i1r5_master_reindexed
import Theorems.hex_c7.hex_45.Thm_FourierJacobi_Analysis_hasSum_i1r5_raw
import Theorems.hex_a8.hex_c6.Thm_FourierJacobi_Analysis_hasSum_weighted_collision
import Theorems.hex_9c.hex_9e.Thm_FourierJacobi_Analysis_summable_norm_i1r5_raw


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
    HasSum (fun p : I1Cell 7 => masterTerm q t d U V T 1 p.val)
      (((1 - t ^ 2) ^ 3 * d * (T * U)^2 * (T * V) * t^5) * (1 - d * T * V * t)⁻¹ * (1 - T * U * t ^ 2)⁻¹ * (1 - T * U * t ^ 4)⁻¹) := by
  have hq : ‖q⁻¹‖ < 1 := by rw [i1_qinv_eq q t ht hqt]; exact h.t2
  have hs := hasSum_i1r5_raw t d U V T 0 h.p h.f h.g
  have hn := summable_norm_i1r5_raw t d U V T 0 h.p h.f h.g
  apply i1r5DepthEquiv.hasSum_iff.mp
  convert hasSum_weighted_collision q 1
    (fun p : I1R5Row => p.val.2.1) (fun p : I1R5Row => p.val.2.2)
    (fun p : I1R5Row => i1Raw t d U V T p.val 0) _ hq0 hq1 hq hs hn using 1
  exact funext fun p => i1r5_master_reindexed q t d U V T ht hqt p
end FourierJacobi.Analysis
