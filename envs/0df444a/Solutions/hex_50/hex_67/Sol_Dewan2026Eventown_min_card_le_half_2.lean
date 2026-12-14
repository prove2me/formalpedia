-- Prove2me | solution 2 for Dewan2026Eventown.min_card_le_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:25.989088+00:00
-- url     : https://prove2.me/submissions/a0619afb-1fa8-402b-aa72-6f10d026b901

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib
open Dewan2026Eventown
open Finset
theorem solution (n a : ℕ) : a ≤ n / 2 ∨ n - a ≤ n / 2 := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
