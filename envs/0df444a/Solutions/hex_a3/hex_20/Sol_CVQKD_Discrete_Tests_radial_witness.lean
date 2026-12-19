-- Prove2me | solution 1 for CVQKD.Discrete.Tests.radial_witness
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:51:37.284479+00:00
-- url     : https://prove2.me/submissions/e6ae2c8b-06cb-42e8-a37a-906385af3872

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_5f.hex_b1.Def_CVQKD_Discrete_Projection_Criterion
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_46.hex_5d.Def_CVQKD_Discrete_Protocol_Exclusion
import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_c0.hex_46.Def_CVQKD_Discrete_Protocol_Reduction
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6d.hex_70.Def_CVQKD_Discrete_Refined_Coupling
import Definitions.hex_6a.hex_d2.Def_CVQKD_Discrete_Refined_Partition
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_da.hex_3e.Thm_CVQKD_Discrete_RadialExpansion_combine
import Theorems.hex_ee.hex_77.Thm_CVQKD_Discrete_Tests_actual_integrable
import Theorems.hex_1b.hex_ec.Thm_CVQKD_Discrete_Tests_field_facts
import Theorems.hex_d4.hex_6d.Thm_CVQKD_Discrete_Tests_physical_gap
import Theorems.hex_2f.hex_73.Thm_CVQKD_Discrete_Tests_recovered_gap
import Theorems.hex_c5.hex_9f.Thm_CVQKD_Discrete_field_triangle
import Theorems.hex_c0.hex_7b.Thm_CVQKD_Discrete_radial_exclusion
import Theorems.hex_63.hex_7b.Thm_CVQKD_Discrete_radial_fields
import Theorems.hex_03.hex_2b.Thm_CVQKD_Discrete_source_trace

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
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K j : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]
open CVQKD.Discrete.Tests

theorem solution (e : E) (he : ‖e‖ = 1) (hn : 4 ≤ n) (hn' : 4 ∣ n)
    (Q : Quantization) (hj : 0 < j) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hf : FilterTest n η R δ (P.removed u v)ᶜ) :
    ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
      (∀ z, Positive (f z)) ∧ totalTrace (sampleMeasure n m) f ≤ 1 ∧
      CellBound hn' Q f (radialFactor n K j η R (samplingMap C M)) ∧
      (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ P.radialLoss K j η u v δ := by
  let ρ := sourceInput C M N
  let τ := photonTruncate K ρ
  let hp := source_positive C M N
  have hτ : (TraceClass.trace (toTC τ)).re ≤ 1 :=
    (photonTruncate_trace_le K hp).trans (source_trace C M N).le
  obtain ⟨g,hg,_,hdist⟩ := radial_exclusion hn h0 h1 hj herr P.score P.bob
    P.bob_pass P.hs P.ht P.matrix P.bob_matrix _ P.score_disk P.bob_disk (toTC τ)
    (photonTruncate_positive K hp) (photonTruncate_supported K ρ) e he hτ u v
  let S := P.removed u v
  have hS : MeasurableSet S := (OpticalTilt.measurable_bad _ _ _ _).union
    (OpticalTilt.measurable_bad _ _ _ _)
  let x := canonicalInput n K (toTC τ)
  let y := copyPiece n η g Sᶜ
  let L := samplingMap C M
  let D := recoveryInstrument K hp e he
  let U := (fixedEnsemble n K).unitary
  have hm : totalTrace (sampleMeasure n m) (P.field N e he K (x-y)) ≤
      (j * (Real.exp (-u) + Real.exp (-v))) * ∫ Λ in S, radialEnergy g Λ ∂truncatedMeasure n η := by
    rw [totalTrace,(P.field_facts N e he K (x-y)).2]
    exact hdist
  have hy := (P.field_facts N e he K y).1
  obtain ⟨f,hi,hpos,ht,hc,hgap⟩ := radial_fields hn hn' Q h0 h1 P.score L D U hg
    hS.compl hR hd hf hy
  refine ⟨f,hi,hpos,ht,hc,?_⟩
  have hb := field_triangle (capped_integrable (P.field_facts N e he K x).1)
    (capped_integrable hy) hi (P.recovered_gap N e he K x y hm) hgap
  refine field_triangle (P.actual_integrable N)
    (capped_integrable (P.field_facts N e he K x).1) hi
    (P.physical_gap N e he K) (hb.trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hg.combine hn hj h0 h1 u v hd L hS) (by norm_num)
