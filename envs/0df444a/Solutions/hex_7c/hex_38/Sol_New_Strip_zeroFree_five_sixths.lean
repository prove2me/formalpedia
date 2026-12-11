-- Prove2me | solution 1 for New.Strip.zeroFree_five_sixths
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:08.445978+00:00
-- url     : https://prove2.me/submissions/352bbb40-780b-4ec9-a434-28aba9635636

import Mathlib
import Theorems.hex_a2.hex_85.Thm_AlpoegeClaudeRH_EveryCharacter

theorem solution (s : ℂ) (hs : 5 / 6 < s.re) : riemannZeta s ≠ 0 := by
  have hre : 1 / 2 < (s).re := by linarith
  by_cases h1 : 1 ≤ (s).re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · have hs1 : s ≠ 1 := by
      intro h
      rw [h] at h1
      simp at h1
    have h := AlpoegeClaudeRH.EveryCharacter 1 (1 : DirichletCharacter ℂ 1) s hre (Or.inr hs1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
