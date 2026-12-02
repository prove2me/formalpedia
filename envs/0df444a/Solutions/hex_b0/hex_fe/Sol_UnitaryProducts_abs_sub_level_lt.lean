-- Prove2me | solution 1 for UnitaryProducts.abs_sub_level_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:01.668165+00:00
-- url     : https://prove2.me/submissions/fdcc69f6-d33d-4070-8407-03889586da4b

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
theorem _root_.solution (k : ℕ) (x : ℝ) : |(2 : ℝ) ^ k * x - level k x| < 1 := by
  rw [abs_lt, level]
  split_ifs with hx
  · constructor <;> linarith [Int.floor_le ((2 : ℝ) ^ k * x), Int.lt_floor_add_one ((2 : ℝ) ^ k *
    x)]
  · constructor <;> linarith [Int.le_ceil ((2 : ℝ) ^ k * x), Int.ceil_lt_add_one ((2 : ℝ) ^ k * x)]
end UnitaryProducts
