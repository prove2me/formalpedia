-- Prove2me | solution 1 for P2M_SphereOddDegree_rp0_singularHomology__isZero_c35de7bb0caa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:53:30.863635+00:00
-- url     : https://prove2.me/submissions/b6ed0465-5d6b-4679-923d-42822fd4253d

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (hn : n ≠ 0) :
    Limits.IsZero ((singularHomologyℤ n).obj (TopCat.of (RP 0))) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of (RP 0)) hn
end SphereOddDegree
