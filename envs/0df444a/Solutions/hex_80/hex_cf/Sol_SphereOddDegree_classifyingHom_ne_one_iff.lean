-- Prove2me | solution 1 for SphereOddDegree.classifyingHom_ne_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:58:34.679791+00:00
-- url     : https://prove2.me/submissions/d99f6d32-3fb4-4435-a4de-3caf78f9b06b

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
import Theorems.hex_ef.hex_01.Thm_SphereOddDegree_projMonodromyPerm_eq_one_or_swaps
import Theorems.hex_b3.hex_52.Thm_SphereOddDegree_classifyingHom_eq_one_iff
import Theorems.hex_c3.hex_48.Thm_SphereOddDegree_projMonodromyHom_apply
import Theorems.hex_d1.hex_ac.Thm_SphereOddDegree_proj_fiber_nat_card_eq_two
attribute [local simp] SphereOddDegree.projMonodromyHom_apply



set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHom n x a ≠ 1 ↔ ∀ e, projMonodromyPerm n (FundamentalGroup.toPath a) e ≠ e := by
  rw [Ne, classifyingHom_eq_one_iff, projMonodromyHom_apply]
  constructor
  · intro hne
    rcases projMonodromyPerm_eq_one_or_swaps n (FundamentalGroup.toPath a) with h1 | hfpf
    · exact absurd h1 hne
    · exact hfpf
  · intro hfpf hp
    have hne : Nonempty (proj n ⁻¹' {x}) :=
      (Nat.card_ne_zero.mp (by rw [proj_fiber_nat_card_eq_two]; norm_num)).1
    obtain ⟨e⟩ := hne
    exact hfpf e (by rw [hp]; rfl)
end SphereOddDegree
