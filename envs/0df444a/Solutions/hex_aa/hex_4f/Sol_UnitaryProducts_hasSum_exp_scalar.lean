-- Prove2me | solution 1 for UnitaryProducts.hasSum_exp_scalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:06:13.345655+00:00
-- url     : https://prove2.me/submissions/bd4012d7-fcf2-41fd-b4f9-1755ae3c8452

module
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open scoped Matrix
open NormedSpace Complex Set Real
open UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * z ^ n)) (Complex.exp z) := by
  simpa only [div_eq_inv_mul, Complex.exp_eq_exp_ℂ] using
    NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
end UnitaryProducts
