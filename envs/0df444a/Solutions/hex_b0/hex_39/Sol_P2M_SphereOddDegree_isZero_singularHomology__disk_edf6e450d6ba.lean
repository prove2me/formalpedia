-- Prove2me | solution 1 for P2M_SphereOddDegree_isZero_singularHomology__disk_edf6e450d6ba
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:21:04.735848+00:00
-- url     : https://prove2.me/submissions/fb872391-92b1-4366-986f-b4d32eff4ff7

import Definitions.hex_70.hex_75.Def_NRR_OddSphereDegree_ReducedToUnreducedSphereTopHomology
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Theorems.hex_c8.hex_72.Thm_P2M_SphereOddDegree_isZero_singularHomology__of_contractibleSpace_37d5703b4fe0

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (k n : ℕ) (hk : 1 ≤ k) :
    IsZero ((singularHomologyℤ k).obj (TopCat.of (Disk n))) :=
  isZero_singularHomologyℤ_of_contractibleSpace k hk (Disk n)
end SphereOddDegree
