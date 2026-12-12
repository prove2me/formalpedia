-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sum1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:03:50.300947+00:00
-- url     : https://prove2.me/submissions/c3f560c9-0c01-4e5c-8d03-84585832e317

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open EigenvalueLocalizationRootGeometry

theorem solution {f : Nat → Int} (n : Nat) (h : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) :
    0 ≤ sum1 f n := by
  induction n with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1]
    have := ih (fun k a b => h k a (by omega))
    have := h (n+1) (by omega) le_rfl
    omega
