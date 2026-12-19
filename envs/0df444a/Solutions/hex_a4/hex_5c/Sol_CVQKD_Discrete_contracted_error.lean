-- Prove2me | solution 1 for CVQKD.Discrete.contracted_error
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:12.843152+00:00
-- url     : https://prove2.me/submissions/c863d238-7c63-4d33-b018-df0ae1760c15

import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_89.hex_36.Def_CVQKD_Discrete_Assembly_WaveCost
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_ec.hex_27.Thm_CVQKD_Discrete_integrated_frame
import Theorems.hex_eb.hex_ae.Thm_CVQKD_Discrete_wave_mass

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

theorem solution (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
    (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Set ParameterMatrix) {Λ : ParameterMatrix} (hb : ‖B Λ‖ ≤ 1)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {δ : ℝ} (W : J → CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (hw : ∀ z, ∑ j, ‖W j z‖^2 = ‖z‖^2)
    (hf : Λ ∈ G → filterCost hn hΛ hR (chosenBasis (Space (Fin n))) ≤ ENNReal.ofReal δ) :
    (∑ j, ∑ r : Words n m, ∫⁻ y, mass (W j
      (rotatedRow L (U j) (G.indicator (contractWave B (originalWave n)) Λ -
        G.indicator (contractWave B (filteredWave n R)) Λ) r y))) ≤
          ENNReal.ofReal (Real.pi^n * (frameConstant n L * δ)) := by
  by_cases h : Λ ∈ G
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,← mul_assoc]
    let d := chosenBasis (Space (Fin n))
    let A := contractWave B (originalWave n) Λ - contractWave B (filteredWave n R) Λ
    refine (integrated_frame d L U A W hw).trans ?_
    have he (y : Outcome n) (x : Space (Fin n)) :
        mass (A y x) ≤ mass (waveError n R Λ y x) := by
      have hh : A y x = B Λ (waveError n R Λ y x) := by
        simp only [A,waveError,Pi.sub_apply,sub_apply,contractWave,comp_apply,map_sub]
      rw [hh]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (((B Λ).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)) 2)
    refine (mul_le_mul' le_rfl (lintegral_mono (fun y =>
      ENNReal.tsum_le_tsum (fun i => he y (d i))))).trans ?_
    rw [wave_mass hΛ hn hR d,frameConstant, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc,mul_left_comm]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hf h))
  · simp [h,rotatedRow,mass]
