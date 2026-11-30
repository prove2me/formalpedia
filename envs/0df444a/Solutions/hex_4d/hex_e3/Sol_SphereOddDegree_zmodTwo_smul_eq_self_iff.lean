-- Prove2me | solution 1 for SphereOddDegree.zmodTwo_smul_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:21.924889+00:00
-- url     : https://prove2.me/submissions/a042b3c3-897f-4c9d-aa42-324f3684d16a

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {x : M} (hx : x ≠ 0) (a : ZMod 2) : a • x = x ↔ a = 1 := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  constructor
  · intro h
    rcases ha with rfl | rfl
    · rw [zero_smul] at h; exact absurd h.symm hx
    · rfl
  · rintro rfl; rw [one_smul]
end SphereOddDegree
