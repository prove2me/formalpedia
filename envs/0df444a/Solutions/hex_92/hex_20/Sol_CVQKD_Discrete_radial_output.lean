-- Prove2me | solution 1 for CVQKD.Discrete.radial_output
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:49:18.772725+00:00
-- url     : https://prove2.me/submissions/982b9ce7-f88c-45f1-84ae-4647a8a85903

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_1d.hex_2c.Def_CVQKD_Discrete_Contracted_Coefficients
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_8c.hex_8c.Thm_CVQKD_Discrete_RadialExpansion_integral
import Theorems.hex_a6.hex_9a.Thm_CVQKD_Discrete_eveBra_fiber
import Theorems.hex_6c.hex_c8.Thm_CVQKD_Discrete_normalized_integral
import Theorems.hex_97.hex_f3.Thm_CVQKD_Discrete_original_row
import Theorems.hex_e5.hex_e6.Thm_CVQKD_Discrete_output_eq

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable {K q : ℕ} {η : ℝ} {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}
  (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (U : J → ModeUnitary n)

include hn h0 h1

omit [Fintype J] in
private theorem radial_sample (h : RadialExpansion n η g ψ)
    (G : Set ParameterMatrix) (hg : MeasurableSet G) (r : Words n m) (y : Outcome n)
    (hy : y ∈ T.accepted r) (j : J) :
    assembled T L U (normalizedMeasure n η) (keptAmplitude n η g G)
      (G.indicator (contractWave (radialOperator n g) (originalWave n)))
      (y,r) j = sampleVector L (U j) (copyPiece n η g G) r y := by
  let B := (eveBra (abAction n (U j) (recordSample L r y)) :
    Joint n (CanonicalCopy n) →L[ℂ] CanonicalCopy n)
  let f := fun X => B (radialVector n g X)
  have hc := h.integral (by omega) h1 G
  have hh : (∫ X in G, radialAmplitude g X • f X ∂truncatedMeasure n η) =
      B (copyPiece n η g G) := by
    rw [← hc.2,← B.integral_comp_comm hc.1.integrableOn]
    simp only [map_smul,f]
  refine Eq.trans ?_ hh
  rw [← normalized_integral hn h0 h1 (radialAmplitude g) f G hg,assembled]
  refine integral_congr_ae ?_
  filter_upwards [ae_parameter_posDef n h1] with Λ hΛ
  by_cases hx : Λ ∈ G
  · simp only [testedRow,if_pos hy,Set.indicator_of_mem hx,contractRow,original_row hΛ,
      keptAmplitude,rescaled,f,B,radialVector,eveBra_fiber]
    rfl
  · simp [testedRow,rotatedRow,hx]
end CVQKD.Discrete
end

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
  (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
  (U : J → ModeUnitary n)
include hn h0 h1

theorem solution (D : Instrument (CanonicalCopy n) J E) (h : RadialExpansion n η g ψ)
    (G : Set ParameterMatrix) (hg : MeasurableSet G) :
    (fun z => D.emit (assembled T L U (normalizedMeasure n η) (keptAmplitude n η g G)
      (G.indicator (contractWave (radialOperator n g) (originalWave n))) z)) =
      outputField T L D U (copyPiece n η g G) := by
  funext z
  obtain ⟨y,r⟩ := z
  rw [output_eq]
  by_cases hy : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hy]
    unfold Instrument.emit
    simp_rw [radial_sample hn h0 h1 T L U h G hg r y hy]
  · have hh : assembled T L U (normalizedMeasure n η) (keptAmplitude n η g G)
        (G.indicator (contractWave (radialOperator n g) (originalWave n))) (y,r) =
        fun _ => 0 := by
      funext j
      simp [assembled,testedRow,hy]
    rw [hh,D.emit_zero,Set.indicator_of_notMem hy]
