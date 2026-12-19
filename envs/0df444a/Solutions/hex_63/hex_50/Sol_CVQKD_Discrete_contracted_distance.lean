-- Prove2me | solution 1 for CVQKD.Discrete.contracted_distance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:59.365617+00:00
-- url     : https://prove2.me/submissions/a54a40bd-4e47-405d-8d9f-5f45aff0f6de

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_5f.hex_b1.Def_CVQKD_Discrete_Projection_Criterion
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_d6.hex_88.Thm_CVQKD_Discrete_Instrument_compare
import Theorems.hex_a4.hex_6c.Thm_CVQKD_Discrete_assembled_meas
import Theorems.hex_17.hex_f5.Thm_CVQKD_Discrete_bounded_contracted
import Theorems.hex_84.hex_80.Thm_CVQKD_Discrete_bounded_indicator
import Theorems.hex_86.hex_6f.Thm_CVQKD_Discrete_bounded_original
import Theorems.hex_86.hex_0e.Thm_CVQKD_Discrete_bounded_protected
import Theorems.hex_d9.hex_b6.Thm_CVQKD_Discrete_collected_error
import Theorems.hex_a4.hex_5c.Thm_CVQKD_Discrete_contracted_error
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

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
open MeasureTheory.Measure CVQKD.Parallel.Reconciliation
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
variable {c : ℝ} (hn : 4 ≤ n) {η δ R : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (hR : 0 < R)
  (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
  (hmB : AEStronglyMeasurable B (normalizedMeasure n η)) (hB : ∀ Λ, ‖B Λ‖ ≤ 1)
  {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η))
  (hc : (∫ x, ‖b x‖^2 ∂normalizedMeasure n η) ≤ c)
  {G : Set ParameterMatrix} (hg : MeasurableSet G)
include hn h0 h1 hmB hB hR hb hc hg

theorem solution (hd : 0 ≤ δ) (hf : FilterTest n η R δ G)
    (hi : Integrable (averagedField T L D U (normalizedMeasure n η) b
      (G.indicator (contractWave B (originalWave n)))) (sampleMeasure n m)) :
    let μ := normalizedMeasure n η
    let x := averagedField T L D U μ b (G.indicator (contractWave B (originalWave n)))
    let y := averagedField T L D U μ b (G.indicator (contractWave B (filteredWave n R)))
    Integrable y (sampleMeasure n m) ∧
      (∫ z, ‖capped (sampleMeasure n m) x z - capped (sampleMeasure n m) y z‖
        ∂sampleMeasure n m) ≤ 2 * Real.sqrt ((c * (frameConstant n L * δ))) := by
  let _ := normalizedMeasure_probability n hn h0 h1
  have ha := bounded_indicator L (bounded_contracted L hmB hB (bounded_original L hn h0 h1)) hg
  have hz := bounded_indicator L (bounded_contracted L hmB hB (bounded_protected L hn h0 h1 hR)) hg
  have ht : 0 ≤ c :=
    le_trans (integral_nonneg (fun _ => sq_nonneg _)) hc
  have he : 0 ≤ (c * (frameConstant n L * δ)) := by
    unfold frameConstant
    positivity
  refine D.compare hi (assembled_meas T L U hb.1 ha.1)
    (assembled_meas T L U hb.1 hz.1) he ?_
  intro W hw
  refine collected_error T L U hb ha hz hc W ?_
  have hD : ∀ᵐ Λ ∂normalizedMeasure n η, Λ ∈ truncatedDomain η :=
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_truncatedDomain η)) _
  filter_upwards [hD,ae_parameter_posDef n h1] with Λ hΛ hp
  exact contracted_error L U B G (hB _) hp (by omega) hR W hw (fun hin => hf Λ hΛ hin _ hp hR)
