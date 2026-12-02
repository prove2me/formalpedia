-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_clocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:17:03.116397+00:00
-- url     : https://prove2.me/submissions/619dd1ea-a3a0-400a-bb02-f0d50818d9a3

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_3b.hex_06.Thm_UnitaryProducts_PaperProof_clock_series_bound
public import Theorems.hex_c4.hex_7d.Thm_UnitaryProducts_PaperProof_paperClockJump_sum_eq
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_46.hex_be.Thm_UnitaryProducts_Paper_roundedEvolution_spec
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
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
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H) {L w : ℝ}
    (hder : HasLipschitzDerivative H Hd L) (hw : w < 2 * π)
    (hwidth : HasSampleWidth H T w) :
    let c₀ := cellConstant w
    let c₁ := c₀ / 4 + 1 / 64
    let Δ := paperClockJump H Hd T
    ‖roundedEvolution H T T - evolution H T T‖ ≤
      (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) +
        L / 24 + c₁ * unitSupNorm Hd ^ 2) + ∑ j ∈ Finset.Icc 1 T, ‖Δ j‖ := by
  have hwidth := (hasSampleWidth_iff hH).1 hwidth
  dsimp only
  rw [paperClockJump_sum_eq H Hd hH hw hwidth]
  exact clock_series_bound hT H Hd _ _ hH hder.1 hder.2 hw hwidth
    (evolution_spec (Nat.cast_pos.mpr hT) hH
      (UnitaryProducts.Prose.regulated_of_continuousOn hder.continuousOn))
    (roundedEvolution_spec hT hH)
end UnitaryProducts.PaperProof
