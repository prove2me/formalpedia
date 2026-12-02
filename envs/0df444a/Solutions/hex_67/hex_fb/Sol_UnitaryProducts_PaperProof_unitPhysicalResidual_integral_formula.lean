-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitPhysicalResidual_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:35.72914+00:00
-- url     : https://prove2.me/submissions/0153fc6a-9825-4407-bfd9-63ada1857e24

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
public import Theorems.hex_85.hex_8d.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_local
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
    unitPhysicalResidual T H Hd hH t =
      (∫ σ in (clock t : ℝ)..t, (1 / T : ℝ) • Hd (σ / T) -
        (1 / T : ℝ) • Hd ((clock t : ℝ) / T)) -
      I • ((H (t / T) - H ((clock t : ℝ) / T)) *
        allSampleCorrectorFamily T T H Hd hH (clock t) (t - clock t)) := by
  rw [unitPhysicalResidual_local hT H Hd hH hd hc ht]
  dsimp only
  have hshift := intervalIntegral.integral_comp_add_right
    (fun σ ↦ (1 / T : ℝ) • Hd (σ / T) - (1 / T : ℝ) • Hd ((clock t : ℝ) / T))
    (clock t : ℝ) (a := 0) (b := t - clock t)
  simp only [zero_add, sub_add_cancel] at hshift
  simpa only [add_comm (clock t : ℝ), zero_add, sub_add_cancel] using
    congrArg (fun Z ↦ Z - I • ((H (t / T) - H ((clock t : ℝ) / T)) *
      allSampleCorrectorFamily T T H Hd hH (clock t) (t - clock t))) hshift
end UnitaryProducts.PaperProof
