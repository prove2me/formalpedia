-- Prove2me | solution 1 for BornRigidity.onb_denom_min_at_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:33:52.171668+00:00
-- url     : https://prove2.me/submissions/c917f49f-2ef2-4d63-9c70-5b1080147a79

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA
import Theorems.hex_a1.hex_11.Thm_BornRigidity_choose_diag_mono

open BornRigidity

theorem solution (d : Nat) (hd : d >= 2) :
    ∀ k : Nat, k >= 3 -> choose (d + 1) 3 <= choose (d + k - 2) k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : k + 1 = 3
    · have hk2 : k = 2 := by omega
      subst hk2
      have : d + (2 + 1) - 2 = d + 1 := by omega
      rw [this]
      exact Nat.le_refl _
    · have hk3 : k >= 3 := by omega
      have hprev := ih hk3
      have hstep := choose_diag_mono d k hd
      have h1 : d + (k + 1) - 2 = d + k - 1 := by omega
      rw [h1]
      exact Nat.le_trans hprev hstep
