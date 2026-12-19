-- Prove2me | solution 1 for CVQKD.Discrete.word_cell
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:50.004147+00:00
-- url     : https://prove2.me/submissions/f43f8a0e-cd07-4ef7-bb5d-ae35761802e2

import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

theorem solution (k : Outcome n → ℝ) (hk : Measurable k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∀ y, k y ≤ 1)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    {R : Outcome n → HermitianTC E} (hi : Integrable R volume)
    (hq : ∀ᵐ y ∂volume, Positive (R y)) (A : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ A • operator (R y)) :
    operator (densityIntegral (fun x => k x.1 • f x) (sampleMeasure n m)) ≤
      A • operator (densityIntegral (selectedDensity k R) volume) := by
  rw [sample_word_product] at hf hp ⊢
  let _ : SFinite (wordMeasure n m) := by unfold wordMeasure; infer_instance
  have hw : Integrable (fun x : Sample n m => k x.1 • f x)
      ((volume : Measure (Outcome n)).prod (wordMeasure n m)) :=
    selectedDensity_integrable (hk.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall (fun x => hk0 x.1))
      (Eventually.of_forall (fun x => hk1 x.1)) hf
  have hw' := hp.mono (fun x h => h.smul (hk0 x.1))
  have hu := selectedDensity_integrable hk.aestronglyMeasurable
    (Eventually.of_forall hk0) (Eventually.of_forall hk1) hi
  have hu' := selectedDensity_positive (Eventually.of_forall hk0) hq
  rw [densityIntegral_operator hw hw',densityIntegral_operator hu hu']
  change (∫ x, operator (k x.1 • f x) ∂(volume.prod (wordMeasure n m))) ≤
    A • ∫ y, operator (k y • R y)
  rw [integral_prod _ (ambient_integrable hw), ← integral_smul]
  apply integral_mono_ae (ambient_integrable hw).integral_prod_left
    ((ambient_integrable hu).smul A)
  filter_upwards [hf.prod_right_ae,Measure.ae_ae_of_ae_prod hp,hd] with y hy hpy hdy
  simp only [map_smul]
  rw [integral_smul]
  have hm := densityIntegral_operator hy hpy
  change operator (wordMarginal f y) = ∫ r, operator (f (y,r)) ∂wordMeasure n m at hm
  rw [← hm]
  exact (smul_le_smul_of_nonneg_left hdy (hk0 y)).trans_eq (smul_comm _ _ _)
