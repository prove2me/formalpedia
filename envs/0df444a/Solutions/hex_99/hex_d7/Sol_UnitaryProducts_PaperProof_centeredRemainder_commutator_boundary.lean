-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centeredRemainder_commutator_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:24:10.63384+00:00
-- url     : https://prove2.me/submissions/98fd6699-d71f-41b2-9855-c77f84802256

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_87.hex_12.Thm_UnitaryProducts_PaperProof_continuous_centeredConjugation
public import Theorems.hex_a2.hex_ca.Thm_UnitaryProducts_PaperProof_centered_conjugation_hasDerivAt
public import Theorems.hex_f4.hex_1c.Thm_UnitaryProducts_PaperProof_conjugation_sub_eq_commutator_integral
public import Theorems.hex_b2.hex_bb.Thm_UnitaryProducts_PaperProof_centeredRemainder_commutator_deriv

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
        (evol Ω (-τ) * D * evol Ω τ - D)) := by
  rw [centeredRemainder_commutator_deriv]
  congr 1
  apply intervalIntegral.integral_congr
  intro τ _
  simp_rw [(centered_conjugation_hasDerivAt Ω D _).deriv,
    intervalIntegral.integral_smul]
  rw [(adL Ω).intervalIntegral_comp_comm
    ((continuous_centeredConjugation Ω D).intervalIntegrable 0 τ)]
  exact (conjugation_sub_eq_commutator_integral Ω D τ).symm
end UnitaryProducts.PaperProof
