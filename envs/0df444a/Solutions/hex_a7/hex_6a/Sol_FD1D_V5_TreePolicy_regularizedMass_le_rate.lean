-- Prove2me | solution 1 for FD1D.V5.TreePolicy.regularizedMass_le_rate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:57:25.994799+00:00
-- url     : https://prove2.me/submissions/6243cbc1-5ea2-4570-ad7e-6eafcb9c8240

import Definitions.hex_a0.hex_65.Def_FD1D_V5_LocalBellman
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Theorems.hex_29.hex_65.Thm_FD1D_V5_TreePolicy_node_invariants

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreePolicy
noncomputable section
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreePolicy
theorem _root_.solution
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    regularizedMass I a d v ≤ rate I a d v :=
  (node_invariants I ha hm d hdL v).2.2
end FD1D.V5.TreePolicy
