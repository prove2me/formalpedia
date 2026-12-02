-- Prove2me | solution 1 for UnitaryProducts.exp_mul_I_mem_argDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:05:59.61733+00:00
-- url     : https://prove2.me/submissions/3471d2f4-9d60-4869-b5bb-07229308b72e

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
    Complex.exp ((θ : ℂ) * I) ∈ argDomain α := by
  have him : (((θ - α : ℝ) : ℂ) * I).im = θ - α := by simp
  change _ ∈ Complex.slitPlane
  rw [exp_mul_I_mul_exp, Complex.exp_mem_slitPlane, him, toIocMod_eq_of_abs_lt h]
  exact ne_of_lt (abs_lt.mp h).2
end UnitaryProducts
