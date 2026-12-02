-- Prove2me | solution 1 for UnitaryProducts.level_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:07.037169+00:00
-- url     : https://prove2.me/submissions/9c4893bc-1a00-4e32-b64e-25638de3d99c

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation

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
theorem _root_.solution (k : ℕ) (x : ℝ) : level k (-x) = -level k x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [level, level, if_pos (by linarith), if_neg (by linarith), mul_neg, Int.floor_neg]
  · simp [level]
  · rw [level, level, if_neg (by linarith), if_pos hx.le, mul_neg, Int.ceil_neg]
end UnitaryProducts
