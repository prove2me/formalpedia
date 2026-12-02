-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_eigenbasis_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:46.471164+00:00
-- url     : https://prove2.me/submissions/ae73b00a-2828-4d86-bc5f-7ae42ca73351

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_81.hex_e8.Def_UnitaryProducts_PaperProof_CellEquations
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (lam : Fin d → ℝ) (D : 𝕄) (τ : ℝ) (p q : Fin d) :
    (evol (diagonal (fun k ↦ (lam k : ℂ))) (-τ) * (τ • D) *
      evol (diagonal (fun k ↦ (lam k : ℂ))) τ) p q =
      (τ : ℂ) * Complex.exp (I * τ * (lam p - lam q)) * D p q := by
  have he (u : ℝ) : evol (diagonal (fun k ↦ (lam k : ℂ))) u =
      diagonal (fun k ↦ Complex.exp ((u : ℂ) * (-I * (lam k : ℂ)))) := by
    rw [evol, ← diagonal_smul, ← diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul]
  rw [he, he, mul_diagonal, diagonal_mul]
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_neg]
  rw [show Complex.exp (-(τ : ℂ) * (-I * (lam p : ℂ))) *
      ((τ : ℂ) * D p q) * Complex.exp ((τ : ℂ) * (-I * (lam q : ℂ))) =
      (τ : ℂ) * (Complex.exp (-(τ : ℂ) * (-I * (lam p : ℂ))) *
      Complex.exp ((τ : ℂ) * (-I * (lam q : ℂ)))) * D p q by ring,
    ← Complex.exp_add]
  congr 2
  ring
end UnitaryProducts.PaperProof
