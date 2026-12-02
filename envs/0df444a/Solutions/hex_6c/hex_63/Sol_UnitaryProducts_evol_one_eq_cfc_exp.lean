-- Prove2me | solution 1 for UnitaryProducts.evol_one_eq_cfc_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:04:56.545821+00:00
-- url     : https://prove2.me/submissions/818d723f-0561-4dd5-a42d-0d4af5279c79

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
theorem _root_.solution (H : 𝕄) (hH : H.IsHermitian) :
    evol H 1 = cfc (fun z : ℂ ↦ Complex.exp (-I * z)) H := by
  have := (Matrix.isHermitian_iff_isSelfAdjoint.mp hH).isStarNormal
  rw [evol, one_smul, cfc_comp_const_mul (-I) Complex.exp H Complex.continuous_exp.continuousOn,
    CFC.complex_exp_eq_normedSpace_exp]
end UnitaryProducts
