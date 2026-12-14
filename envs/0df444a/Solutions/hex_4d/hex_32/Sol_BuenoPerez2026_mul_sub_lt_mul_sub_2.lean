-- Prove2me | solution 2 for BuenoPerez2026.mul_sub_lt_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:39.21925+00:00
-- url     : https://prove2.me/submissions/9485fafb-1d3f-4034-919d-77a0a5e1e84c

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026
open Matrix
theorem solution (N s t : ℝ) (hst : s < t) (ht : t ≤ N / 2) :
    s * (N - s) < t * (N - t) := by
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
