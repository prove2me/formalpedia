-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_conjugation_commutator_eq_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:42.447031+00:00
-- url     : https://prove2.me/submissions/467cb9e9-27b4-4fe2-9e4e-bb560d83e9c8

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_a2.hex_ca.Thm_UnitaryProducts_PaperProof_centered_conjugation_hasDerivAt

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
theorem _root_.solution (Ω D : 𝕄) (σ : ℝ) :
    adL Ω (evol Ω (-σ) * D * evol Ω σ) =
      -I • deriv (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t) σ := by
  rw [(centered_conjugation_hasDerivAt Ω D σ).deriv, smul_smul]
  simp
end UnitaryProducts.PaperProof
