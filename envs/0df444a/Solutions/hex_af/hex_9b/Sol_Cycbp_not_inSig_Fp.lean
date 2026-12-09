-- Prove2me | solution 1 for Cycbp.not_inSig_Fp
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:35:15.578221+00:00
-- url     : https://prove2.me/submissions/454608ff-aa8c-4006-bf84-fc02ce4088b4

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Mathlib.Tactic.LinearCombination

open Cycbp

theorem solution {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ}
    (hX : 2 * X = (k : ℤ) ^ 2 - 6 * k + 4) : ¬ InSig k X := by
  rintro ⟨α, β, hrep⟩
  obtain ⟨m, rfl⟩ := heven
  push_cast at hX hrep
  have hm : (2 : ℤ) ≤ m := by omega
  have hα : (0 : ℤ) ≤ α := by positivity
  have hβ : (0 : ℤ) ≤ β := by positivity
  -- m² − 3m + 1 = α(m−1) + βm, so β + 1 = (m−1)(m−2−α−β)
  have hc : (β : ℤ) + 1 = ((m : ℤ) - 1) * ((m : ℤ) - 2 - α - β) := by
    have h2 : 4 * ((β : ℤ) + 1) = 4 * (((m : ℤ) - 1) * ((m : ℤ) - 2 - α - β)) := by
      linear_combination hX - 2 * hrep
    linarith
  have hc1 : (1 : ℤ) ≤ (m : ℤ) - 2 - α - β := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith
