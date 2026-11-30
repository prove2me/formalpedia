-- Prove2me | solution 1 for SphereOddDegree.proj_path_lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:52:41.595073+00:00
-- url     : https://prove2.me/submissions/5eb87192-d5d6-4f38-9f70-bf5167f74dfb

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {Γ₁ Γ₂ : C(unitInterval, Sphere n)}
    (h₁ : proj n ∘ Γ₁ = proj n ∘ Γ₂) (t : unitInterval) (ht : Γ₁ t = Γ₂ t) :
    Γ₁ = Γ₂ :=
  DFunLike.coe_injective
    ((proj_isCoveringMap n).eq_of_comp_eq Γ₁.continuous Γ₂.continuous h₁ t ht)
end SphereOddDegree
