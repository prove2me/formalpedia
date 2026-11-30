-- Prove2me | solution 1 for SphereOddDegree.projLiftPath_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:53:38.545215+00:00
-- url     : https://prove2.me/submissions/b79023bd-2b18-4825-a743-7bbbe8742531

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (e : Sphere n) (x : RP n) (hpe : x = proj n e) :
    projLiftPath n (.const _ x) e hpe = .const _ e := by
  unfold projLiftPath
  exact (proj_isCoveringMap n).liftPath_const hpe
end SphereOddDegree
