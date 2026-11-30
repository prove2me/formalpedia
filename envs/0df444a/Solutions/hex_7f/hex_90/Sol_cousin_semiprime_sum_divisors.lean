-- Prove2me | solution 1 for cousin_semiprime_sum_divisors
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:58:00.7071+00:00
-- url     : https://prove2.me/submissions/8a00b8cc-d5a7-46ee-a3c3-072def4e0a2a

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_c9.hex_3a.Thm_gap_semiprime_sum_divisors

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      ∑ d ∈ n.divisors, d = (p + 1) * (p + 5) := by
  obtain ⟨p, hp, hq, rfl, hsum⟩ :=
    gap_semiprime_sum_divisors 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
  refine ⟨p, hp, hq, rfl, ?_⟩
  rw [hsum]
