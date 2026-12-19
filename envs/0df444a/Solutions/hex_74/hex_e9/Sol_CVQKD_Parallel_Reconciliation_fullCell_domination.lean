-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.fullCell_domination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:40.847086+00:00
-- url     : https://prove2.me/submissions/b48e0361-726d-4c7a-81cf-95b77e1ecf82

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_ce.hex_58.Def_CVQKD_Parallel_Reconciliation_PrehashTransport
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section

/-! Transport of a YE marginal domination through a measurable scalar cell,
starting from the explicit full XYE witness. Neither Alice's marginal nor her
correlations with the witness are prescribed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (k : Y → ℝ) (hk : Measurable k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∀ y, k y ≤ 1)
    {w : X × Y → HermitianTC E} (hwi : Integrable w (μ.prod ν))
    (hwp : ∀ᵐ xy ∂μ.prod ν, Positive (w xy))
    {R : Y → HermitianTC E} (hRi : Integrable R ν)
    (hRp : ∀ᵐ y ∂ν, Positive (R y)) (A : ℝ)
    (hdom : ∀ᵐ y ∂ν, operator (densityIntegral (fun x => w (x,y)) μ) ≤
      A • operator (R y)) :
    operator (fullCell k w μ ν) ≤
      A • operator (densityIntegral (selectedDensity k R) ν) := by
  have hwki : Integrable (fun xy : X × Y => k xy.2 • w xy) (μ.prod ν) :=
    selectedDensity_integrable (hk.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun xy => hk0 xy.2))
      (Eventually.of_forall (fun xy => hk1 xy.2)) hwi
  have hwkp : ∀ᵐ xy ∂μ.prod ν, Positive (k xy.2 • w xy) :=
    hwp.mono fun xy h => h.smul (hk0 xy.2)
  have hRki := selectedDensity_integrable hk.aestronglyMeasurable
    (Eventually.of_forall hk0) (Eventually.of_forall hk1) hRi
  have hRkp := selectedDensity_positive (Eventually.of_forall hk0) hRp
  have hwpf := Measure.ae_ae_of_ae_prod
    (measurePreserving_swap.quasiMeasurePreserving.ae hwp)
  rw [fullCell, densityIntegral_operator hwki hwkp, densityIntegral_operator hRki hRkp]
  change (∫ xy, operator (k xy.2 • w xy) ∂μ.prod ν) ≤
    A • ∫ y, operator (k y • R y) ∂ν
  rw [integral_prod_symm _ (ambient_integrable hwki), ← integral_smul]
  apply integral_mono_ae (ambient_integrable hwki).integral_prod_right
    ((ambient_integrable hRki).smul A)
  filter_upwards [hwi.prod_left_ae, hwpf, hdom] with y hy hpy hdy
  simp only [map_smul]
  rw [integral_smul]
  have hm := densityIntegral_operator hy hpy
  change operator (densityIntegral (fun x => w (x,y)) μ) =
    ∫ x, operator (w (x,y)) ∂μ at hm
  rw [← hm]
  exact (smul_le_smul_of_nonneg_left hdy (hk0 y)).trans_eq (smul_comm _ _ _)
