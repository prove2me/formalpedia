-- Prove2me | solution 1 for Kyprianou.Ch06.compoundPoissonOpenUpperEntranceIsIrregularV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T15:45:16.00864+00:00
-- url     : https://prove2.me/submissions/d50bf2dd-061d-420e-801c-dce963804c08

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2

open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem positivePartPoissonIncrementsForceMonotoneCountsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : NNReal → Ω → ℕ) (hn : ∀ t : NNReal, Measurable (N t))
    (r : NNReal)
    (hPo : ∀ (t : NNReal) (n : ℕ), P {w | N t w = n} = poissonMeasure (r*t) {n})
    (hIncr : ∀ (s t : NNReal) (n : ℕ), P {w | N (s+t) w - N s w = n} = poissonMeasure (r*t) {n}) :
    ∀ᵐ w ∂P, Monotone (fun q : ℚ≥0 => N (q:NNReal) w) := by
  have hM (Z : Ω → ℕ) (hz : Measurable Z) (q : NNReal)
      (hLaw : ∀ n : ℕ, P {w | Z w = n} = poissonMeasure q {n}) :
      (∫⁻ w, (Z w:ENNReal) ∂P) = (q:ENNReal) := by
    rw [← lintegral_map (f := fun n : Nat => (n:ENNReal)) (measurable_of_countable _) hz]
    rw [lintegral_countable']
    let ν := poissonMeasure q
    have hm (n : ℕ) : P.map Z {n} = ν {n} := by
      rw [Measure.map_apply hz (measurableSet_singleton n)]
      exact hLaw n
    simp_rw [hm]
    have hs := poissonExpectation_hasSum q
    have he (n : ℕ) : (n:ENNReal) * ν {n} = ENNReal.ofReal ((n:ℝ)*ν.real {n}) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable,hs.tsum_eq]
    simp
  have hLt (s t : NNReal) : ∀ᵐ w ∂P, N s w ≤ N (s+t) w := by
    let Z (w : Ω) := N (s+t) w - N s w
    let W (w : Ω) := N s w - N (s+t) w
    have hZ : Measurable Z := (hn _).sub (hn _)
    have hW : Measurable W := (hn _).sub (hn _)
    have hEq (w : Ω) : (N (s+t) w:ENNReal) + W w = (N s w:ENNReal)+Z w := by
      norm_cast
      dsimp [Z,W]
      omega
    have he : (∫⁻ w, (N (s+t) w:ENNReal) ∂P) + (∫⁻ w, (W w:ENNReal) ∂P) =
        (∫⁻ w, (N s w:ENNReal) ∂P) + (∫⁻ w, (Z w:ENNReal) ∂P) := by
      have htM (u : NNReal) : Measurable (fun w => (N u w : ENNReal)) :=
        (measurable_of_countable (fun n : ℕ => (n:ENNReal))).comp (hn u)
      rw [← lintegral_add_left (htM (s+t)), ← lintegral_add_left (htM s)]
      exact lintegral_congr hEq
    rw [hM _ (hn _) _ (hPo _),hM _ (hn _) _ (hPo _),hM Z hZ _ (hIncr s t)] at he
    have he' : (∫⁻ w, (W w:ENNReal) ∂P) = 0 := by
      rw [mul_add,ENNReal.coe_add] at he
      have hfinite : ((r*s:NNReal):ENNReal)+((r*t:NNReal):ENNReal) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩
      exact (ENNReal.add_right_inj hfinite).mp (he.trans (add_zero _).symm)
    have hzero := (lintegral_eq_zero_iff ((measurable_of_countable (fun n : ℕ => (n:ENNReal))).comp hW)).mp he'
    filter_upwards [hzero] with w hw
    change (W w : ENNReal) = 0 at hw
    exact Nat.sub_eq_zero_iff_le.mp (by exact_mod_cast hw)
  have hAll : ∀ᵐ w ∂P, ∀ q a : ℚ≥0, (q ≤ a) → N (q:NNReal) w ≤ N (a:NNReal) w := by
    refine ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun a => ?_))
    by_cases hqa : q ≤ a
    · have hc : (q:NNReal) ≤ (a:NNReal) := by exact_mod_cast hqa
      filter_upwards [hLt (q:NNReal) ((a:NNReal)-(q:NNReal))] with w hw _
      rwa [add_tsub_cancel_of_le hc] at hw
    · exact Eventually.of_forall (fun w h => (hqa h).elim)
  exact hAll.mono (fun w hw q a hqa => hw q a hqa)

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (hCP : IsCompoundPoissonProcess P X) :
    IsIrregularFor P X 0 (Ioi 0) := by
  classical
  suffices hz : ∀ᵐ w ∂P, ∃ δ : ℚ≥0, 0 < δ ∧
      ∀ q : ℚ≥0, q < δ → X (q:NNReal) w = 0 by
    unfold IsIrregularFor
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hz,hX.2.2.2.2] with w hw hpath
    apply propext
    change firstEntranceTime X 0 (Ioi 0) w = 0 ↔ False
    constructor
    · intro he
      obtain ⟨δ,hδ,hN⟩ := hw
      have hδN : 0 < (δ:NNReal) := by exact_mod_cast hδ
      obtain ⟨t,ht,htd,htx⟩ :=
        ((Kyprianou.Ch06.entranceZeroAndPositivePersistence P X (Ioi 0)).1 w).mp he _ hδN
      have hv : ∀ᶠ u in 𝓝[Ici t] t, 0 < X u w :=
        (hpath t).1.tendsto (eventually_gt_nhds htx)
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hv
      have hh : (t:ℝ) < min ((t:ℝ)+ε) (δ:ℝ) := lt_min (by linarith) (by exact_mod_cast htd)
      obtain ⟨a,ha,hb⟩ := exists_rat_btwn hh
      have ha0 : 0 < (a:ℝ) := (NNReal.coe_nonneg _).trans_lt ha
      let q : ℚ≥0 := ⟨a,by exact_mod_cast ha0.le⟩
      have hqd : q < δ := by exact_mod_cast (hb.trans_le (min_le_right _ _))
      have hqt : t ≤ (q:NNReal) := by exact_mod_cast ha.le
      have hdist : dist (q:NNReal) t < ε := by
        rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hqt))]
        change (a:ℝ)-(t:ℝ) < ε
        linarith [hb.trans_le (min_le_left _ _)]
      exact (ne_of_gt (hsub ⟨hdist,hqt⟩)) (hN q hqd)
    · exact False.elim
  rcases hCP with hZ | ⟨r,N,Y,hRate,hNm,hY,hPo,hRep,hEq,hInd,hIncr,_⟩
  · filter_upwards [hZ] with w hw
    exact ⟨1,zero_lt_one,fun q _ => hw q⟩
  have hMon := positivePartPoissonIncrementsForceMonotoneCountsV1 P N hNm r hPo hIncr
  let B : Set Ω := {w | ∀ q : ℚ≥0, 0 < q → N (q:NNReal) w ≠ 0}
  let q (n : ℕ) : ℚ≥0 := (1/2)^n
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hL : Tendsto (fun n => ((q n:NNReal):ℝ)) atTop (𝓝 0) := by
    simpa [q] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2<1))
  have hB (n : ℕ) : P B ≤ 1-ENNReal.ofReal (Real.exp (-((r:ℝ)*((q n:NNReal):ℝ)))) := by
    have hs : MeasurableSet {w | N (q n:NNReal) w = 0} := measurableSet_eq_fun (hNm _) measurable_const
    have hm : P B ≤ P {w | N (q n:NNReal) w = 0}ᶜ :=
      measure_mono (show B ⊆ {w | N (q n:NNReal) w = 0}ᶜ from fun w hw => hw _ (hq n))
    rw [measure_compl hs (measure_ne_top P _),measure_univ,hPo _ 0,poissonMeasure_singleton] at hm
    simpa [NNReal.coe_mul] using hm
  have hEL : Tendsto (fun n => ENNReal.ofReal (Real.exp (-((r:ℝ)*((q n:NNReal):ℝ))))) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => -((r:ℝ)*((q n:NNReal):ℝ))) atTop (𝓝 0) := by simpa using (hL.const_mul (r:ℝ)).neg
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto 0).comp ht)
  have hLim : Tendsto (fun n => 1-ENNReal.ofReal (Real.exp (-((r:ℝ)*((q n:NNReal):ℝ))))) atTop (𝓝 0) := by
    have hk : Tendsto (fun _ : ℕ => (1:ENNReal)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using ENNReal.Tendsto.sub hk hEL (Or.inl (by simp))
  have hb : P B = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := P B)) hLim hB
  have hf : ∀ᵐ w ∂P, w ∉ B := by
    apply ae_iff.mpr
    simpa only [not_not, Set.setOf_mem_eq] using hb
  filter_upwards [hMon,hf,hRep] with w hm hw hr
  have he : ∃ δ : ℚ≥0, 0 < δ ∧ N (δ:NNReal) w = 0 := by
    by_contra! hn
    apply hw
    intro q hq
    exact hn q hq
  obtain ⟨δ,hδ,hN⟩ := he
  refine ⟨δ,hδ,?_⟩
  intro q hq
  have hn : N (q:NNReal) w = 0 := le_antisymm ((hm hq.le).trans_eq hN) bot_le
  rw [hr _,hn,Finset.range_zero,Finset.sum_empty]

