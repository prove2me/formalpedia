-- Prove2me | solution 1 for CVQKD.Discrete.radial_fields
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:50:51.501336+00:00
-- url     : https://prove2.me/submissions/d95fdf1e-7196-40d0-9d5c-87f352134d1e

import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_5f.hex_b1.Def_CVQKD_Discrete_Projection_Criterion
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_ac.hex_97.Thm_CVQKD_Discrete_RadialExpansion_kept
import Theorems.hex_bf.hex_3e.Thm_CVQKD_Discrete_capped_positive
import Theorems.hex_fa.hex_5c.Thm_CVQKD_Discrete_contracted_cells
import Theorems.hex_63.hex_50.Thm_CVQKD_Discrete_contracted_distance
import Theorems.hex_ee.hex_a2.Thm_CVQKD_Discrete_radialOperator_bound
import Theorems.hex_92.hex_20.Thm_CVQKD_Discrete_radial_output

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}

theorem solution [SeparableSpace E] (hn : 4 ≤ n) (hn' : 4 ∣ n) (Q : Quantization)
    (h0 : 0 < η) (h1 : η < 1) (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
    (h : RadialExpansion n η g ψ) {G : Set ParameterMatrix} (hg : MeasurableSet G)
    {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ) (hf : FilterTest n η R δ G)
    (hx : Integrable (outputField T L D U (copyPiece n η g G)) (sampleMeasure n m)) :
    ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
      (∀ z, Positive (f z)) ∧ totalTrace (sampleMeasure n m) f ≤ 1 ∧
      CellBound hn' Q f (radialFactor n K q η R L) ∧
      (∫ z, ‖capped (sampleMeasure n m) (outputField T L D U (copyPiece n η g G)) z -
        f z‖ ∂sampleMeasure n m) ≤ 2 * Real.sqrt (keptCost n η g G * (frameConstant n L * δ)) := by
  obtain ⟨hb,hc,hbudget⟩ := h.kept hn h0 h1 hg
  let B := radialOperator n g
  let b := keptAmplitude n η g G
  let μ := normalizedMeasure n η
  let y := averagedField T L D U μ b (G.indicator (contractWave B (filteredWave n R)))
  have heq : averagedField T L D U μ b (G.indicator (contractWave B (originalWave n))) =
      outputField T L D U (copyPiece n η g G) := radial_output hn h0 h1 T L U D h G hg
  have hw := radialOperator_bound (by omega : 0 < n) g
  have hh := contracted_distance T L D U hn h0 h1 hR B h.normalized_operator hw hb hc.le hg hd hf
    (heq.symm ▸ hx)
  dsimp only at hh
  have hy : Integrable y (sampleMeasure n m) := hh.1
  refine ⟨capped (sampleMeasure n m) y,capped_integrable hy,
    capped_positive _ (fun z => D.emit_positive _),capped_mass _ _,
    contracted_cells T L D U hn h0 h1 hR B h.normalized_operator hw hb
      (hc.le.trans hbudget) hg hn' Q hy,?_⟩
  rw [← heq]
  exact hh.2
