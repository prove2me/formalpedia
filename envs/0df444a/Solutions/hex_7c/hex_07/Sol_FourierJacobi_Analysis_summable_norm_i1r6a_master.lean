-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i1r6a_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:28:30.750678+00:00
-- url     : https://prove2.me/submissions/7f21e107-0a7e-40cc-8933-bd029c72e2b7

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
import Theorems.hex_86.hex_ee.Thm_FourierJacobi_Analysis_i1_qinv_eq
import Theorems.hex_37.hex_4b.Thm_FourierJacobi_Analysis_i1r6a_master_reindexed
import Theorems.hex_c6.hex_6f.Thm_FourierJacobi_Analysis_summable_norm_i1r6a_raw
import Theorems.hex_22.hex_bd.Thm_FourierJacobi_Analysis_summable_norm_weighted_collision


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
    (ht : t ≠ 0) (hqt : q*t^2=1) (h : GeometricRange t d U V T) :
    Summable (fun p : I1Cell 8 => ‖masterTerm q t d U V T 1 p.val‖) := by
  have hq : ‖q⁻¹‖ < 1 := by rw [i1_qinv_eq q t ht hqt]; exact h.t2
  have hn := summable_norm_i1r6a_raw t d U V T 0 h.t2 h.t2
  apply i1r6aDepthEquiv.summable_iff.mp
  convert summable_norm_weighted_collision q 1
    (fun p : I1R6ARow => p.val.2.1) (fun p : I1R6ARow => p.val.2.2)
    (fun p : I1R6ARow => i1Raw t d U V T p.val 0) hq hn using 1
  exact funext fun p => congrArg norm (i1r6a_master_reindexed q t d U V T ht hqt p)
end FourierJacobi.Analysis
