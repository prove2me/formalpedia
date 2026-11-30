-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.kernel_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:22:16.2187+00:00
-- url     : https://prove2.me/submissions/c1ba6625-2f3e-4951-af50-f78d4e11d922

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_9a.hex_a3.Thm_FD1D_HierarchicalDynamics_deletionRule_kernel_irreducible

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (kernel (L := L) a ha hm).Irreducible :=
  deletionRule_kernel_irreducible (deletionRule a ha hm)
end FD1D.HierarchicalDynamics
