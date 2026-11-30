-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.ptCorner_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:49:14.308406+00:00
-- url     : https://prove2.me/submissions/6f2dfa64-5a71-47c4-a3e5-e9ea3cf0f626

import Mathlib
import Definitions.hex_e7.hex_00.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Colour

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (p : Colour × Arrow) (N X Y : ℤ) (hX0 : 0 ≤ X) (hXN : X ≤ N)
    (hY0 : 0 ≤ Y) (hYN : Y ≤ N) :
    |(ptCorner p N X Y).v| ≤ 5 * N + 20 ∧ |(ptCorner p N X Y).gx| ≤ 1 ∧
      |(ptCorner p N X Y).gy| ≤ 1 := by
  obtain ⟨c, a⟩ := p
  have hv : |(c.val N X Y : ℤ)| ≤ 5 * N + 20 := by
    rw [abs_le]
    cases c <;> simp only [Colour.val] <;> constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [ptCorner, mkCorner]
    have : ((|(c.val N X Y : ℤ)| : ℤ) : ℝ) ≤ ((5 * N + 20 : ℤ) : ℝ) := by exact_mod_cast hv
    push_cast at this
    exact this
  · cases a <;> simp [ptCorner, mkCorner, Arrow.gx, abs_div] <;> norm_num
  · cases a <;> simp [ptCorner, mkCorner, Arrow.gy, abs_div] <;> norm_num
