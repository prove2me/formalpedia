-- Prove2me | solution 1 for CVQKD.Discrete.mixed_tail
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:02:40.580349+00:00
-- url     : https://prove2.me/submissions/e4e66266-32c1-4589-b63e-605369b26f74

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1f.hex_fe.Thm_CVQKD_Discrete_ScoreTest_measurable_accepted
import Theorems.hex_ef.hex_1b.Thm_CVQKD_Discrete_measurable_read_norm
import Theorems.hex_e4.hex_ee.Thm_CVQKD_Discrete_readDensity_eq
import Theorems.hex_0a.hex_5f.Thm_CVQKD_Discrete_readout_tail

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

private theorem measurable_readDensity (ρ : HermitianTC (Joint n E)) :
    StronglyMeasurable (fun z => readDensity T L z ρ) := by
  let f (r : Words n m) (y : Outcome n) := readDensity T L (y,r) ρ
  have hm (r : Words n m) : StronglyMeasurable (f r) := by
    unfold f
    simp_rw [readDensity_eq]
    exact ((continuous_sandwichMap ρ).comp (continuous_eveBra.comp
      (continuous_recordSample L r))).stronglyMeasurable.indicator (T.measurable_accepted r)
  have he : (fun z => readDensity T L z ρ) = fun z : Sample n m =>
      ∑ r, {z : Sample n m | z.2 = r}.indicator (fun z => f r z.1) z := by
    funext z
    simp [Set.indicator,f]
  rw [he]
  exact Finset.univ.stronglyMeasurable_fun_sum fun r _ =>
    ((hm r).comp_measurable measurable_fst).indicator
      (measurable_snd (measurableSet_singleton r))

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
variable [SeparableSpace E]

/-- Lift an amplitude estimate to every positive trace-class input via
columns of its positive square root. The test can be stricter than the bound. -/
private theorem read_columns (R : Joint n E →L[ℂ] Joint n E) {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ ψ, (∫⁻ z, ENNReal.ofReal (‖readout T L z (R ψ)‖^2) ∂sampleMeasure n m)
      ≤ ENNReal.ofReal (c * ‖ψ‖^2))
    {ρ : HermitianTC (Joint n E)} (hρ : Positive ρ) :
    Integrable (fun z => readDensity T L z (sandwichMap R ρ)) (sampleMeasure n m) ∧
    (∫ z, realTrace (readDensity T L z (sandwichMap R ρ)) ∂sampleMeasure n m) ≤ c * realTrace ρ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := Joint n E)
  let : Countable ι := CVQKD.TraceClass.hilbertBasis_countable b
  let v := fun i => CFC.sqrt (operator ρ) (b i)
  let D := fun z => readDensity T L z (sandwichMap R ρ)
  have hp (z) : Positive (D z) := read_positive T L z (sandwichMap_positive R hρ)
  have ht (z) : HasSum (fun i => ‖readout T L z (R (v i))‖^2) (realTrace (D z)) := by
    unfold D readDensity
    rw [sandwichMap_comp]
    exact positive_hasSum_sandwich_trace b hρ ((readout T L z).comp R)
  have he (z) : ENNReal.ofReal (realTrace (D z)) =
      ∑' i, ENNReal.ofReal (‖readout T L z (R (v i))‖^2) := by
    rw [← (ht z).tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (ht z).summable]
  have hu : (∫⁻ z, ENNReal.ofReal (realTrace (D z)) ∂sampleMeasure n m) ≤
      ENNReal.ofReal (c * realTrace ρ) := by
    simp_rw [he]
    rw [lintegral_tsum (fun i => (measurable_read_norm T L (R (v i))).aemeasurable)]
    refine (ENNReal.tsum_le_tsum (fun i => hR (v i))).trans_eq ?_
    simp_rw [ENNReal.ofReal_mul hc]
    rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      (positive_hasSum_sqrt_columns b hρ).summable]
    rw [(positive_hasSum_sqrt_columns b hρ).tsum_eq]
  have hn : ∀ᵐ z ∂sampleMeasure n m, 0 ≤ realTrace (D z) := Filter.Eventually.of_forall (fun z => (hp z).trace_nonneg)
  have hi : Integrable (fun z => realTrace (D z)) (sampleMeasure n m) := by
    refine ⟨((traceCLM (H := E)).continuous.comp_stronglyMeasurable
      (measurable_readDensity T L (sandwichMap R ρ))).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal hn).mpr (hu.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hu
  exact ⟨hi.mono' (measurable_readDensity T L (sandwichMap R ρ)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => (hp z).traceNorm_eq.le)),
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hρ.trace_nonneg)).mp hu⟩
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
variable [SeparableSpace E]

theorem solution {s : ℝ} (hs : 0 ≤ s) (hh : T.h = 1) (ha : T.a = 0)
    (hL : T.DiskBound s L) (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ)
    (ht : realTrace ρ ≤ 1) :
    (∫ z, realTrace (readDensity T L z (sandwichMap (1 - evePhotonCutoff K) ρ))
      ∂sampleMeasure n m) ≤ cutoffCharge n K s (T.exponent s) := by
  have hc : 0 ≤ cutoffCharge n K s (T.exponent s) := by unfold cutoffCharge; positivity
  exact (read_columns T L (1 - evePhotonCutoff K) hc (readout_tail T L hs hh ha hL K)
    hp).2.trans (mul_le_of_le_one_right hc ht)
