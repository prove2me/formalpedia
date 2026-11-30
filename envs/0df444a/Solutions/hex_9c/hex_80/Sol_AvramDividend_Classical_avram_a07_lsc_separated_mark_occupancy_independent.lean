-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_separated_mark_occupancy_independent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:08:11.100796+00:00
-- url     : https://prove2.me/submissions/aed34aee-d874-415f-8e5a-19e6b5cefad1

import Theorems.hex_6e.hex_f0.Thm_AvramDividend_Classical_avram_a07_independent_void_indicators_of_union_void_laws
import Theorems.hex_86.hex_08.Thm_AvramDividend_Classical_avram_p2_a_zero_rate_separated_borel_nu_finite
import Mathlib.Probability.Independence.Basic
import Definitions.hex_bc.hex_b7.Def_LevyStochCalc_Poisson_RandomMeasure_F000
import Theorems.hex_62.hex_77.Thm_AvramDividend_Classical_avram_a07_lsc_intrinsic_separated_mark_poisson_law
import Theorems.hex_37.hex_ab.Thm_AvramDividend_Classical_avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
import Theorems.hex_60.hex_ce.Thm_AvramDividend_Classical_avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- The intrinsic count on a separated mark band over any shifted deterministic interval
has precisely the extended-natural Poisson law used by LevyStochCalc. -/
private theorem a07_shifted_band_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let r : ℝ≥0∞ := ((t-s : ℝ≥0) : ℝ≥0∞) * X.ν B
    P.map (fun ω => NX ω (Ioc s t ×ˢ B)) =
      LevyStochCalc.Poisson.poissonMeasureENN r.toNNReal ∧
    P {ω | NX ω (Ioc s t ×ˢ B) = 0} =
      ENNReal.ofReal (Real.exp (-r.toReal)) := by
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let r : ℝ≥0∞ := ((t-s : ℝ≥0) : ℝ≥0∞) * X.ν B
  let N : Ω → ℝ≥0∞ := fun ω => NX ω (Ioc s t ×ˢ B)
  let N0 : Ω → ℝ≥0∞ := fun ω => NX ω (Ioc 0 (t-s) ×ˢ B)
  have hShift : P.map N = P.map N0 := by
    have h := avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
      X NX (fun _ => rfl) s (t-s) B hB
    rw [add_tsub_cancel_of_le hst] at h
    exact h
  obtain ⟨K,u,hK,hLaw,hEq,hu⟩ :=
    avram_a07_lsc_intrinsic_separated_mark_poisson_law X (t-s) B hB j hSep
  have hCast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  have hPo : P.map N = LevyStochCalc.Poisson.poissonMeasureENN r.toNNReal := by
    rw [hShift,Measure.map_congr hEq]
    have hu' : (u : ℝ≥0∞) = r := hu
    have heq : r.toNNReal = u := by rw [← hu']; simp
    rw [heq,LevyStochCalc.Poisson.poissonMeasureENN,← hLaw.map_eq,
      Measure.map_map hCast hK]
    rfl
  change P.map N = _ ∧ P {ω | N ω = 0} = _
  refine ⟨hPo,?_⟩
  have hNm : Measurable N :=
    (avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
      X s t B hB).mono (𝓕.le _) le_rfl
  change P (N ⁻¹' ({0} : Set ℝ≥0∞)) = _
  rw [← Measure.map_apply hNm (measurableSet_singleton 0),hPo,
    LevyStochCalc.Poisson.poissonMeasureENN,Measure.map_apply hCast (measurableSet_singleton 0)]
  have hPre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' ({0} : Set ℝ≥0∞) = {0} := by
    ext n
    simp
  rw [hPre,poissonMeasure_singleton]
  change ENNReal.ofReal (Real.exp (-(r.toNNReal : ℝ)) *
    (r.toNNReal : ℝ)^0 / (Nat.factorial 0 : ℝ)) = ENNReal.ofReal (Real.exp (-r.toReal))
  simp [ENNReal.toReal]

/-- Occupancy indicators of disjoint separated mark sets in one time interval are independent. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (m j : ℕ) (B : Fin m → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hSep : ∀ i, B i ⊆ Iic (-(1 / ((j : ℝ) + 1))))
    (hDisj : Pairwise fun i k => Disjoint (B i) (B k)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i ω => if NX ω (Ioc s t ×ˢ B i) = 0 then (0 : ℕ) else 1) P := by
  classical
  let : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let M : Ω → Measure ℝ := fun ω => ((NX ω).restrict (Ioc s t ×ˢ univ)).map Prod.snd
  let ν : Measure ℝ := ((t-s : ℝ≥0) : ℝ≥0∞) • X.ν
  have hM (A : Set ℝ) (hA : MeasurableSet A) (ω : Ω) :
      M ω A = NX ω (Ioc s t ×ˢ A) := by
    dsimp only [M]
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true]
    tauto
  have hν (A : Set ℝ) : ν A = ((t-s : ℝ≥0) : ℝ≥0∞) * X.ν A := by
    simp [ν,Measure.smul_apply]
  have hEval (i : Fin m) : Measurable (fun ω => M ω (B i)) := by
    simp_rw [hM (B i) (hB i)]
    exact (avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
      X s t (B i) (hB i)).mono (𝓕.le _) le_rfl
  have hFin (i : Fin m) : ν (B i) ≠ ⊤ := by
    rw [hν]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_of_lt (avram_p2_a_zero_rate_separated_borel_nu_finite X (B i) (hB i)
        (1 / ((j : ℝ)+1)) (by positivity) (hSep i)))
  have hVoid (S : Finset (Fin m)) :
      P {ω | M ω (⋃ i ∈ S, B i) = 0} =
        ENNReal.ofReal (Real.exp (-(ν (⋃ i ∈ S, B i)).toReal)) := by
    have hA : MeasurableSet (⋃ i ∈ S, B i) :=
      MeasurableSet.biUnion S.countable_toSet (fun i _ => hB i)
    have hAs : (⋃ i ∈ S, B i) ⊆ Iic (-(1 / ((j : ℝ)+1))) := by
      exact iUnion₂_subset fun i _ => hSep i
    simp_rw [hM _ hA,hν]
    exact (a07_shifted_band_law X s t hst _ hA j hAs).2
  have h := avram_a07_independent_void_indicators_of_union_void_laws
    P ν M B hB hEval hDisj hFin hVoid
  simpa only [hM _ (hB _)] using h
