-- Prove2me | solution 1 for SphereOddDegree.classifyingHom_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:39:14.398809+00:00
-- url     : https://prove2.me/submissions/b606df60-9612-46ec-9312-6f12d82c5b4b

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Theorems.hex_d8.hex_a8.Thm_SphereOddDegree_permToZMod2_eq_one_iff
import Theorems.hex_d1.hex_ac.Thm_SphereOddDegree_proj_fiber_nat_card_eq_two


set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHom n x a = 1 ↔ projMonodromyHom n x a = 1 := by
  rw [classifyingHom, MonoidHom.comp_apply,
    permToZMod2_eq_one_iff (proj_fiber_nat_card_eq_two x)]
end SphereOddDegree
