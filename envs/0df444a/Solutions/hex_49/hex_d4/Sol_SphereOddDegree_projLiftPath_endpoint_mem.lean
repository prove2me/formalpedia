-- Prove2me | solution 1 for SphereOddDegree.projLiftPath_endpoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:52:37.60101+00:00
-- url     : https://prove2.me/submissions/aedfbbf5-401b-4752-9bc0-3df21b8d72a5

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_e0.hex_72.Thm_SphereOddDegree_projLiftPath_lifts

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)
namespace SphereOddDegree
theorem _root_.solution : proj n (projLiftPath n γ e h 1) = γ 1 :=
  congrFun (projLiftPath_lifts n γ e h) 1
end SphereOddDegree
