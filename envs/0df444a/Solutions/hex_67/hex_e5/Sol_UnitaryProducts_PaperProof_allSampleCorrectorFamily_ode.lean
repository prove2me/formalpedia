-- Prove2me | solution 1 for UnitaryProducts.PaperProof.allSampleCorrectorFamily_ode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:34:12.449158+00:00
-- url     : https://prove2.me/submissions/6e9f9339-c676-489a-9fc7-9de5f460ea7e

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
public import Theorems.hex_b3.hex_ad.Thm_UnitaryProducts_Paper_UnitStepsProse_hasDerivAt_periodic_corrector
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
theorem _root_.solution (T : ℝ) (N : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) {r : ℤ}
    (hr : 0 ≤ r ∧ r ≤ (N : ℤ)) (t : ℝ) :
    HasDerivAt (allSampleCorrectorFamily T N H Hd hH r)
      (t • ((T / (N : ℝ) ^ 2) • Hd ((r : ℝ) / N)) -
        I • (((T / N) • H ((r : ℝ) / N)) * allSampleCorrectorFamily T N H Hd hH r t -
          allSampleCorrectorFamily T N H Hd hH r t * ((T / N) • H ((r : ℝ) / N)))) t := by
  simp only [allSampleCorrectorFamily, dif_pos hr]
  exact hasDerivAt_periodic_corrector _ _ _ _
end UnitaryProducts.PaperProof
