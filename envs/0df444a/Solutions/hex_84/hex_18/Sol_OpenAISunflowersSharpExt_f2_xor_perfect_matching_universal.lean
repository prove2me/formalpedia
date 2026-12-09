-- Prove2me | solution 1 for OpenAISunflowersSharpExt.f2_xor_perfect_matching_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:06:20.452428+00:00
-- url     : https://prove2.me/submissions/e6c3d7a7-c223-43f9-b09c-f8ad9193410e

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_19.hex_c2.Thm_OpenAISunflowersSharpExt_vXor_assoc
import Theorems.hex_6a.hex_86.Thm_OpenAISunflowersSharpExt_vXor_comm
import Theorems.hex_f6.hex_7d.Thm_OpenAISunflowersSharpExt_vXor_eq_zero_iff
import Theorems.hex_74.hex_c4.Thm_OpenAISunflowersSharpExt_vXor_involution
import Theorems.hex_bc.hex_1c.Thm_OpenAISunflowersSharpExt_vXor_self
import Theorems.hex_c3.hex_ae.Thm_OpenAISunflowersSharpExt_vXor_zero

open OpenAISunflowersSharpExt

theorem solution (b : Nat) :
    (∀ x p : Vec2 b, vXor (vXor x p) p = x) ∧
    (∀ x p : Vec2 b, p ≠ vZero → vXor x p ≠ x) ∧
    (∀ x p : Vec2 b, p ≠ vZero → samePair x (vXor x p) x (vXor x p)) ∧
    (∀ x y : Vec2 b, x ≠ y →
      vXor x y ≠ vZero ∧
      (∀ p : Vec2 b, p ≠ vZero → (samePair x (vXor x p) y (vXor y p) ↔ p = vXor x y))) ∧
    (checkF2Matching4 = true) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro x p; exact vXor_involution x p
  · intro x p hp heq
    apply hp
    have h1 : vXor x (vXor x p) = vXor x x := congrArg (vXor x) heq
    rw [← vXor_assoc, vXor_self, vXor_comm, vXor_zero] at h1
    exact h1
  · intro x p _hp
    exact Or.inl ⟨rfl, rfl⟩
  · intro x y hxy
    refine ⟨?_, ?_⟩
    · intro hz
      exact hxy ((vXor_eq_zero_iff x y).mp hz)
    · intro p _hp
      constructor
      · intro hsp
        rcases hsp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hxy h1)
        · have h2 : vXor x (vXor y p) = vXor x x := by rw [← h1]
          have h3 : vXor (vXor x y) p = vZero := by
            rw [vXor_assoc, h2, vXor_self]
          exact ((vXor_eq_zero_iff (vXor x y) p).mp h3).symm
      · intro hpeq
        subst hpeq
        right
        refine ⟨?_, ?_⟩
        · rw [vXor_comm x y, vXor_comm y (vXor y x), vXor_comm y x, vXor_involution]
        · rw [vXor_comm x y, vXor_comm x (vXor y x), vXor_involution]
