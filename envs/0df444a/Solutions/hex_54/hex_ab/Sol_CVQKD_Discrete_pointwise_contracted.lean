-- Prove2me | solution 1 for CVQKD.Discrete.pointwise_contracted
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:38.399654+00:00
-- url     : https://prove2.me/submissions/9c6b9f29-818d-443b-807e-f8f1f293dcc5

import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_d6.hex_a9.Def_CVQKD_Discrete_Contracted_Reference
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_76.hex_1d.Thm_CVQKD_Discrete_Instrument_emit_scale
import Theorems.hex_d6.hex_65.Thm_CVQKD_Discrete_Instrument_word_bound
import Theorems.hex_97.hex_8e.Thm_CVQKD_Discrete_completeReference_facts
import Theorems.hex_0a.hex_82.Thm_CVQKD_Discrete_filtered_frame
import Theorems.hex_ae.hex_d6.Thm_CVQKD_Discrete_filtered_row
import Theorems.hex_a0.hex_84.Thm_CVQKD_Discrete_sandwich_words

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

theorem solution (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (D : Instrument (CanonicalCopy n) J E) (U : J → ModeUnitary n)
    (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Set ParameterMatrix) (y : Outcome n)
    {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) (hb : ‖B Λ‖ ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    operator (∑ r, D.emit (fun j =>
      testedRow T L (U j) (G.indicator (contractWave B (filteredWave n R))) r y Λ)) ≤
      operator (prefactor n L R • (gaussianDensity n (bobVariance Λ) y • contractedState D B Λ)) := by
  have hp := eveMarginal_positive n hn Λ hΛ
  have ht := eveMarginal_trace n hn Λ hΛ
  by_cases hg : Λ ∈ G
  · let w := fun j r => B Λ (filteredSample hΛ hn hR L U y j r)
    have hh (r : Words n m) : D.emit (fun j =>
        testedRow T L (U j) (G.indicator (contractWave B (filteredWave n R))) r y Λ) =
        ‖bobFactor Λ y‖^2 •
          (if y ∈ T.accepted r then D.emit (fun j => w j r) else 0) := by
      by_cases h : y ∈ T.accepted r
      · simp only [testedRow,if_pos h,Set.indicator_of_mem hg,contractRow,map_smul,filtered_row hΛ hn hR L U,
          Instrument.emit_scale,w]
      · simp only [testedRow,if_neg h,D.emit_zero,smul_zero]
    simp_rw [hh]
    rw [← Finset.smul_sum,map_smul,map_smul,map_smul]
    refine le_trans (smul_le_smul_of_nonneg_left (D.word_bound w _ (completeReference (B Λ)
      (eveMarginal n Λ)) ((‖L‖^2)^n * (R/4)) (fun j =>
        sandwich_words (B Λ) hb hp ht (by positivity) _
          (filtered_frame hΛ hn hR L (secondQuantizationEquiv (U j)) (outcomeAction n (U j) y))))
      (sq_nonneg _)) ?_
    rw [smul_smul,smul_smul,bobFactor_norm hΛ]
    unfold prefactor contractedState filterConstant frameConstant
    exact le_of_eq (by rw [mul_right_comm])
  · have hh (r : Words n m) (j : J) :
        testedRow T L (U j) (G.indicator (contractWave B (filteredWave n R))) r y Λ = 0 := by
      simp [testedRow,rotatedRow,hg]
    simp only [hh,D.emit_zero,Finset.sum_const_zero,map_zero]
    rw [nonneg_iff_isPositive]
    exact ((D.reference_positive (completeReference_facts _ hb _ hp ht).1).smul
      (gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y)).smul
        (prefactor_nonnegative L hR)
