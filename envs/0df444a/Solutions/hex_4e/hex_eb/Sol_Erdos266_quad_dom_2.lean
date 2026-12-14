-- Prove2me | solution 2 for Erdos266.quad_dom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:20.529423+00:00
-- url     : https://prove2.me/submissions/a93c38ee-d457-4245-9b2f-2a288f99e2e5

module
public import Definitions.hex_11.hex_53.Def_Erdos266_Defs
public import Definitions.hex_22.hex_26.Def_Erdos266_Growth
set_option autoImplicit false
@[expose] public section
public section
open Erdos266
open Finset
theorem solution (c₀ c₁ : ℕ) : ∀ k, c₀ + c₁ + 2 ≤ k → c₁ * k + c₀ ≤ k * k := by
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
