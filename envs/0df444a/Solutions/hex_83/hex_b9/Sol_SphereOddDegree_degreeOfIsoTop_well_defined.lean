-- Prove2me | solution 1 for SphereOddDegree.degreeOfIsoTop_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:03.702214+00:00
-- url     : https://prove2.me/submissions/916cf8af-7cba-460d-8018-538f4946547c

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
attribute [local simp] SphereOddDegree.degreeRingEquivOfIso_apply



set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e e' : SphereTopHomologyIso n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    degreeOfIsoTop e g = degreeOfIsoTop e' g := by
  have key :
      (degreeRingEquivOfIso _ e).toRingHom.comp (degreeRingEquivOfIso _ e').symm.toRingHom
        = RingHom.id ℤ := Subsingleton.elim _ _
  have h := RingHom.ext_iff.mp key (degreeRingEquivOfIso _ e' ((singularHomologyℤ n).map g))
  rw [RingHom.comp_apply, RingHom.id_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, degreeRingEquivOfIso_apply,
    degreeRingEquivOfIso_apply] at h
  exact h
end SphereOddDegree
