-- Prove2me | solution 1 for Nikodym.Scaffold.two_rho_sqrt_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:49:19.684938+00:00
-- url     : https://prove2.me/submissions/c172eff2-e219-487e-a395-6080f6bd0b7d

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_72.hex_31.Thm_Nikodym_Scaffold_rho_mul_sqrt_le

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (hn1 : 1 ≤ n) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) :
    2 * ρ * Real.sqrt n < 1 := by
  have := rho_mul_sqrt_le hn1 hρ
  linarith
end Nikodym.Scaffold
