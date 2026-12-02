-- Prove2me | solution 1 for UnitaryProducts.abs_sub_truncBits_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:07.18927+00:00
-- url     : https://prove2.me/submissions/7a7e2e83-ed2a-46f2-ad8b-4bd08b0510b4

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_78.hex_2a.Thm_UnitaryProducts_abs_sub_truncBits_lt

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (k : ℕ) (x : ℝ) : |x - truncBits k x| ≤ ((2 : ℝ) ^ k)⁻¹ :=
  (abs_sub_truncBits_lt k x).le
end UnitaryProducts
