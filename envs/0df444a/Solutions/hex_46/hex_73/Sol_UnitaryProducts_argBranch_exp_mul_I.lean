-- Prove2me | solution 1 for UnitaryProducts.argBranch_exp_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:06:03.640187+00:00
-- url     : https://prove2.me/submissions/d7c29e78-c8d9-433e-a625-3604c257945e

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Theorems.hex_40.hex_10.Thm_UnitaryProducts_toIocMod_eq_of_abs_lt
public import Theorems.hex_31.hex_0b.Thm_UnitaryProducts_exp_mul_I_mul_exp

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {α θ : ℝ} (h : |θ - α| < π) :
    argBranch α (Complex.exp ((θ : ℂ) * I)) = -(θ : ℂ) := by
  rw [argBranch, exp_mul_I_mul_exp, Complex.arg_exp_mul_I, toIocMod_eq_of_abs_lt h]
  push_cast; ring
end UnitaryProducts
