-- Prove2me | solution 1 for APFPaper5.K1.Foundation.turn_fixes_total
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T21:54:25.143209+00:00
-- url     : https://prove2.me/submissions/e29c4d37-769b-41ac-9557-38f714f6457f

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem solution (B : V → V → ℝ) (hB : IsBilinear B) (Marks : Set V)
    (hspan : ∀ v : V, (∀ m ∈ Marks, B v m = 0) → v = 0) (T : V → V)
    (hiso : ∀ a b : V, B (T a) (T b) = B a b)
    (honto : ∀ m ∈ Marks, ∃ n ∈ Marks, T n = m) (e : V)
    (hnorm : ∀ m ∈ Marks, B e m = 1) : T e = e := by
  obtain ⟨h1, h2, _, _⟩ := hB
  have hd : T e + (-1 : ℝ) • e = 0 := by
    apply hspan
    intro m hm
    obtain ⟨n, hn, rfl⟩ := honto m hm
    simp only [h1, h2, hiso]
    rw [hnorm n hn, hnorm (T n) hm]
    ring
  rw [neg_one_smul] at hd
  have h := eq_neg_of_add_eq_zero_left hd
  rw [neg_neg] at h
  exact h
