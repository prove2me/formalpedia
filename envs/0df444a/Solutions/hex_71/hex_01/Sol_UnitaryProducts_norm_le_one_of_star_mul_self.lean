-- Prove2me | solution 1 for UnitaryProducts.norm_le_one_of_star_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:03:55.738805+00:00
-- url     : https://prove2.me/submissions/05ec9aea-173c-44ff-93f2-1eabca5ce67f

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
theorem _root_.solution {X : 𝕄} (h : star X * X = 1) : ‖X‖ ≤ 1 := by
  nontriviality 𝕄
  exact (CStarRing.norm_of_mem_unitary (Matrix.mem_unitaryGroup_iff'.mpr h)).le
end UnitaryProducts
