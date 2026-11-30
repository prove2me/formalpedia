-- Prove2me | solution 1 for FD1D.V5.Dynamics.kernel_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:38:06.19805+00:00
-- url     : https://prove2.me/submissions/b75002bb-ab61-4a6d-8084-d2975d7a8d03

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_9a.hex_a3.Thm_FD1D_HierarchicalDynamics_deletionRule_kernel_irreducible


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (kernel (L := L) a ha hm).Irreducible :=
  FD1D.HierarchicalDynamics.deletionRule_kernel_irreducible
    (deletionRule a ha hm)
end FD1D.V5.Dynamics
