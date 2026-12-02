-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitPhysicalResidual_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:46.361241+00:00
-- url     : https://prove2.me/submissions/0ccf7ce0-0f8e-491d-be4d-02a014c80eeb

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
public import Theorems.hex_ec.hex_fe.Thm_UnitaryProducts_PaperProof_uniformPieceResidual_local_cell
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution {T : ℕ} (hT : 0 < T) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let j : ℤ := clock t
    let τ := t - j
    let K := fun σ : ℝ ↦ H (((j : ℝ) + σ) / T)
    let Kd := fun σ : ℝ ↦ (1 / T : ℝ) • Hd (((j : ℝ) + σ) / T)
    unitPhysicalResidual T H Hd hH t =
      (∫ σ in (0 : ℝ)..τ, Kd σ - Kd 0) -
        I • ((K τ - K 0) * allSampleCorrectorFamily T T H Hd hH j τ) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩
  rw [unitPhysicalResidual, uniformPieceResidual_local_cell T hT H Hd hH hd hc hs]
  simp only [smul_smul, one_div_mul_cancel hTr.ne', one_smul, div_self hTr.ne',
    pow_two, div_mul_eq_div_div, mul_div_cancel₀ _ hTr.ne', uniformCorrectionPiece]
end UnitaryProducts.PaperProof
