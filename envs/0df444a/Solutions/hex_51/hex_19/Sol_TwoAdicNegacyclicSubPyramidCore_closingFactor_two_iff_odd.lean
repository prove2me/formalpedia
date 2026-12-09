-- Prove2me | solution 1 for TwoAdicNegacyclicSubPyramidCore.closingFactor_two_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:57:10.778628+00:00
-- url     : https://prove2.me/submissions/8e7a6a51-a86c-441b-95d6-06daf5c95958

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem solution (n : Nat) :
    closingFactor n = 2 ↔ n % 2 = 1 := by
  unfold closingFactor altSign
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  cases h : n % 2 with
  | zero =>
    constructor
    · intro h2
      simp at h2
    · intro h1
      exact False.elim (Nat.zero_ne_one h1)
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    exact ⟨fun _ => rfl, fun _ => by decide⟩
