-- Prove2me | solution 1 for SphereOddDegree.cohPullback_cupZMod2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:30:00.740334+00:00
-- url     : https://prove2.me/submissions/b4af0aa6-62e9-4312-8b38-c78f530114ad

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Theorems.hex_14.hex_ec.Thm_SphereOddDegree_cocycleClass_surjective
import Theorems.hex_49.hex_c0.Thm_SphereOddDegree_cupZMod2_mk
import Theorems.hex_b3.hex_ec.Thm_SphereOddDegree_cohPullback_cocycleClass
import Theorems.hex_5d.hex_e2.Thm_SphereOddDegree_cochainCup_naturality


set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (a : cohomologyZMod2 Y p) (b : cohomologyZMod2 Y q) :
    (cohPullback f (p + q)).hom (cupZMod2 a b)
      = cupZMod2 ((cohPullback f p).hom a) ((cohPullback f q).hom b) := by
  obtain ⟨φ, hφ, rfl⟩ := cocycleClass_surjective Y p a
  obtain ⟨ψ, hψ, rfl⟩ := cocycleClass_surjective Y q b
  rw [cupZMod2_mk, cohPullback_cocycleClass, cohPullback_cocycleClass, cohPullback_cocycleClass,
    cupZMod2_mk]
  exact cocycleClass_congr X (p + q) (cochainCup_naturality f p q φ ψ) _ _
end SphereOddDegree
