-- Prove2me | solution 1 for UnitaryProducts.truncBits_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:26.280329+00:00
-- url     : https://prove2.me/submissions/0a812969-40c0-4406-b052-84a391001b41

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
theorem _root_.solution (k : ℕ) (x : ℝ) : truncBits k x = x ↔ ∃ m : ℤ, x = m / 2 ^ k := by
  refine ⟨fun h ↦ ⟨level k x, h.symm⟩, ?_⟩
  rintro ⟨m, rfl⟩
  -- `2^k x` is the integer `m`, so rounding it toward zero returns `m`.
  have hl : level k ((m : ℝ) / 2 ^ k) = m := by
    rw [level, show (2 : ℝ) ^ k * ((m : ℝ) / 2 ^ k) = m by field_simp]
    split_ifs
    exacts [Int.floor_intCast m, Int.ceil_intCast m]
  rw [truncBits, hl]
end UnitaryProducts
