-- Prove2me | solution 1 for UnitaryProducts.continuousOn_argBranch
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:04:52.863158+00:00
-- url     : https://prove2.me/submissions/c96674b0-4899-4cd2-a064-842bc743423a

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
theorem _root_.solution (α : ℝ) : ContinuousOn (argBranch α) (argDomain α) := by
  intro z hz
  have h : ContinuousAt (fun w : ℂ ↦ (w * Complex.exp (-(α : ℝ) * I)).arg) z :=
    ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ ↦ w * Complex.exp (-(α : ℝ) * I))
      (Complex.continuousAt_arg hz) (continuous_id.mul continuous_const).continuousAt
  have h3 : ContinuousAt
      (fun w : ℂ ↦ -((α : ℂ) + (((w * Complex.exp (-(α : ℝ) * I)).arg : ℝ) : ℂ))) z :=
    (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.comp h)).neg
  exact h3.continuousWithinAt
end UnitaryProducts
