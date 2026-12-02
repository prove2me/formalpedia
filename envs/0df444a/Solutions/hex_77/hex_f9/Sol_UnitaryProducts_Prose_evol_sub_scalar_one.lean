-- Prove2me | solution 1 for UnitaryProducts.Prose.evol_sub_scalar_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:43.516307+00:00
-- url     : https://prove2.me/submissions/22a66b00-1db9-463d-8034-9606c94eeabc

module
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set Complex Filter NormedSpace
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Prose
omit [NeZero d]
namespace UnitaryProducts.Prose
theorem _root_.solution (H : 𝕄) (c : ℝ) :
    evol (H - (c : ℂ) • 1) 1 = Complex.exp (I * (c : ℂ)) • evol H 1 := by
  have he : -I • (H - (c : ℂ) • (1 : 𝕄)) =
      algebraMap ℂ 𝕄 (I * (c : ℂ)) + (-I) • H := by
    rw [Algebra.algebraMap_eq_smul_one]
    module
  let +nondep : NormedAlgebra ℚ 𝕄 := .restrictScalars ℚ ℂ 𝕄
  rw [evol, one_smul, he, NormedSpace.exp_add_of_commute (Algebra.commutes _ _)]
  rw [← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp only [evol, one_smul]
end UnitaryProducts.Prose
