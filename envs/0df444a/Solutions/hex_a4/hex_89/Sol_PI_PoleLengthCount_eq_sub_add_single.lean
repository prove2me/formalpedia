-- Prove2me | solution 1 for PI.PoleLengthCount.eq_sub_add_single
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T11:05:33.114227+00:00
-- url     : https://prove2.me/submissions/731a250e-e66a-472b-9d85-9386852b9437

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {d : ℕ} (δ : Fin d → ℕ) (l : Fin d) (h : 1 ≤ δ l) :
    δ = (δ - Pi.single l 1) + Pi.single l 1 := by
  funext i
  by_cases hi : i = l
  · subst i
    simp [Pi.sub_apply, Pi.add_apply, Nat.sub_add_cancel h]
  · simp [Pi.sub_apply, Pi.add_apply, Pi.single_apply, hi, Ne.symm hi]
