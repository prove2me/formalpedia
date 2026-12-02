-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centeredRemainder_commutator_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:12.375526+00:00
-- url     : https://prove2.me/submissions/6397ee73-89a6-4440-a42b-01be7fdbfef4

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_90.hex_c6.Thm_UnitaryProducts_PaperProof_centered_conjugation_commutator_eq_deriv
public import Theorems.hex_bd.hex_72.Thm_UnitaryProducts_PaperProof_centeredRemainder_commutator_integral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω D : 𝕄) :
    adL Ω (centeredRemainder Ω D) =
      -(∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∫ σ in (0 : ℝ)..τ,
          deriv (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t) σ) := by
  rw [centeredRemainder_commutator_integral]
  simp_rw [centered_conjugation_commutator_eq_deriv,
    intervalIntegral.integral_smul]
  rw [smul_smul, show (-I) * (-I) = (-1 : ℂ) by simp, neg_one_smul]
end UnitaryProducts.PaperProof
