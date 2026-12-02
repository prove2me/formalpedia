-- Prove2me | solution 1 for UnitaryProducts.exp_neg_I_mul_argBranch
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:04:55.292822+00:00
-- url     : https://prove2.me/submissions/05325da5-e120-4b28-8e6a-77d9c69e1b81

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch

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
theorem _root_.solution {α : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (-I * argBranch α z) = z := by
  set w : ℂ := z * Complex.exp (-(α : ℝ) * I) with hw
  have hexpn : ‖Complex.exp (-(α : ℝ) * I)‖ = 1 := by simp [Complex.norm_exp]
  have hwn : ‖w‖ = 1 := by rw [hw, norm_mul, hz, hexpn, one_mul]
  have key : Complex.exp ((w.arg : ℂ) * I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rwa [hwn, Complex.ofReal_one, one_mul] at h
  have hstep : -I * argBranch α z = (α : ℂ) * I + (w.arg : ℂ) * I := by
    rw [argBranch, ← hw]
    ring
  have hcancel : Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℝ) * I) = 1 := by
    rw [← Complex.exp_add, show (α : ℂ) * I + -(α : ℝ) * I = 0 by ring,
      Complex.exp_zero]
  rw [hstep, Complex.exp_add, key, hw, mul_left_comm, hcancel, mul_one]
end UnitaryProducts
