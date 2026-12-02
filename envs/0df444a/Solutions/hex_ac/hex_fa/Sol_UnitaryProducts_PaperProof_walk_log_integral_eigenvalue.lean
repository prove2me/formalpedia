-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_log_integral_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:37.219749+00:00
-- url     : https://prove2.me/submissions/10c5c2bd-ff4c-464f-83a2-691bc673029b

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_29.hex_6a.Thm_UnitaryProducts_Prose_exp_neg_I_mem_slitPlane
public import Theorems.hex_9c.hex_b7.Thm_UnitaryProducts_Prose_integral_log_chord
public import Theorems.hex_10.hex_71.Thm_UnitaryProducts_Prose_log_exp_I_mul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {φ : ℝ} (hφ : |φ| < π) :
    (∫ u : ℝ in (0 : ℝ)..1,
      (Complex.exp (-I * (φ : ℂ)) - 1) /
        (1 + (u : ℂ) * (Complex.exp (-I * (φ : ℂ)) - 1))) = -I * (φ : ℂ) := by
  rw [integral_log_chord (exp_neg_I_mem_slitPlane (abs_lt.mp hφ))]
  simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
    log_exp_I_mul (θ := -φ) (by simpa using hφ)
end UnitaryProducts.PaperProof
