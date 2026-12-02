-- Prove2me | solution 1 for UnitaryProducts.abs_sub_truncBits_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:38.838554+00:00
-- url     : https://prove2.me/submissions/a9bf5d2c-d942-4160-a671-8ad69fb359e0

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_b0.hex_fe.Thm_UnitaryProducts_abs_sub_level_lt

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
theorem _root_.solution (k : ℕ) (x : ℝ) : |x - truncBits k x| < ((2 : ℝ) ^ k)⁻¹ := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have e : x - truncBits k x = ((2 : ℝ) ^ k * x - level k x) / 2 ^ k := by
    rw [truncBits]; field_simp
  rw [e, abs_div, abs_of_pos hp, div_lt_iff₀ hp, inv_mul_cancel₀ hp.ne']
  exact abs_sub_level_lt k x
end UnitaryProducts
