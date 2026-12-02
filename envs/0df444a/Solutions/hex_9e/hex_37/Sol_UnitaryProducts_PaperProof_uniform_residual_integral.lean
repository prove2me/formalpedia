-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_residual_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:40.964338+00:00
-- url     : https://prove2.me/submissions/f8eeedfa-751d-49ca-9057-5c447ad909a8

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_85.hex_8b.Thm_UnitaryProducts_PaperProof_uniform_aestronglyMeasurable_pieceResidual
public import Theorems.hex_c2.hex_7d.Thm_UnitaryProducts_PaperProof_uniformResidual_profile_bound
public import Theorems.hex_10.hex_53.Thm_UnitaryProducts_PaperProof_uniform_residual_integral_of_profile
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (hN : 0 < N) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ}
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w) :
    let R := uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH)
    let c₀ := frameBound w-frameBound (w/2)/2
    IntervalIntegrable R volume 0 1 ∧
    IntervalIntegrable (fun s ↦ ‖R s‖) volume 0 1 ∧
    (∫ s in (0:ℝ)..1, ‖R s‖) ≤
      T/(N:ℝ)^2 * (M/24+(c₀/4+1/64)*(T/N)*L^2) := by
  intro R c₀
  exact uniform_residual_integral_of_profile hN R
    (uniform_aestronglyMeasurable_pieceResidual T N H Hd hH (HasDerivWithinAt.continuousOn hd)) L
      M c₀
    (fun s hs _hr ↦ (uniformResidual_profile_bound hT hN H Hd hH hd hbd hl hs hw hwidth).1.trans_eq
      (uniformResidual_profile_bound hT hN H Hd hH hd hbd hl hs hw hwidth).2)
end UnitaryProducts.PaperProof
