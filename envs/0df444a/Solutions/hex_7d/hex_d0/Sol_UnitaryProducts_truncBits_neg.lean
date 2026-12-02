-- Prove2me | solution 1 for UnitaryProducts.truncBits_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:55.426442+00:00
-- url     : https://prove2.me/submissions/87f95adb-4f6c-4319-a9b2-d5def72f4ce5

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_97.hex_f3.Thm_UnitaryProducts_level_neg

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
theorem _root_.solution (k : ℕ) (x : ℝ) : truncBits k (-x) = -truncBits k x := by
  rw [truncBits, truncBits, level_neg, Int.cast_neg, neg_div]
end UnitaryProducts
