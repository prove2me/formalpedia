-- Prove2me | solution 2 for Erdos919.mk_ulift_nat_le_aleph1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:16:08.443741+00:00
-- url     : https://prove2.me/submissions/5de5d110-81d2-4a74-aa27-7868400b6aba

module
public import Mathlib
public import Definitions.hex_36.hex_17.Def_Erdos919Palomar_Solution
set_option autoImplicit false
@[expose] public section
public section
universe u
open Cardinal Ordinal Set SimpleGraph
open Erdos919
noncomputable section
theorem solution : #(ULift.{u} ℕ) ≤ ℵ₁ := by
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
  | (try unfold ULift; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
