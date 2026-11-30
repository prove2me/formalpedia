-- Prove2me | solution 1 for SphereOddDegree.projLiftPath_apply_one_eq_of_homotopicRel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:54:50.775225+00:00
-- url     : https://prove2.me/submissions/58480ade-592f-4609-8b51-2cdb7b3bd670

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ)
    {γ₀ γ₁ : C(unitInterval, RP n)} (hh : γ₀.HomotopicRel γ₁ {0, 1}) (e : Sphere n)
    (h₀ : γ₀ 0 = proj n e) (h₁ : γ₁ 0 = proj n e) :
    projLiftPath n γ₀ e h₀ 1 = projLiftPath n γ₁ e h₁ 1 :=
  (proj_isCoveringMap n).liftPath_apply_one_eq_of_homotopicRel hh e h₀ h₁
end SphereOddDegree
