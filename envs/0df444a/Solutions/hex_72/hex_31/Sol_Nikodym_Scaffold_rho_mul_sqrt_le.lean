-- Prove2me | solution 1 for Nikodym.Scaffold.rho_mul_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:40:25.310135+00:00
-- url     : https://prove2.me/submissions/66e8d390-87d4-45ed-b2d1-b98fe55c7588

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_08.hex_49.Thm_Nikodym_Scaffold_one_le_sqrt_n
import Theorems.hex_87.hex_d8.Thm_Nikodym_Scaffold_rho_pos
import Theorems.hex_f6.hex_9c.Thm_Nikodym_Scaffold_rho_mul_eq

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) :
    ρ * Real.sqrt n ≤ 1 / 100 := by
  have hs := one_le_sqrt_n hn1
  have h := rho_mul_eq hn1 hρ
  have h0 : 0 ≤ ρ * Real.sqrt n := by
    have := rho_pos hn1 hρ
    positivity
  have hk : (1 : ℝ) ≤ k + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  nlinarith
end Nikodym.Scaffold
