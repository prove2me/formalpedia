-- Prove2me | solution 1 for UnitaryProducts.PaperProof.phase_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:43:15.473773+00:00
-- url     : https://prove2.me/submissions/e5020e98-b49f-4f3d-8540-c2bdc095fd06

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (θ : ℝ) (V X : 𝕄) :
    star (Complex.exp ((θ : ℂ) * I) • V) * X *
      (Complex.exp ((θ : ℂ) * I) • V) = star V * X * V := by
  simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  have he : star (Complex.exp ((θ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [mul_comm, he, one_smul]
end UnitaryProducts.PaperProof
