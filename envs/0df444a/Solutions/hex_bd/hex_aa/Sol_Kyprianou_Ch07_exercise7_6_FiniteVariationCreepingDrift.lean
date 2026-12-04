-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_6_FiniteVariationCreepingDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:15:27.169349+00:00
-- url     : https://prove2.me/submissions/de080987-1b5a-43b2-83fa-23b295ec899c

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_48.hex_6c.Thm_Kyprianou_Ch06_ascendingLadderTimeDriftV2
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_a9.hex_0f.Thm_realRayLadderBernsteinTripletExistsForCompatibleClockV1
import Theorems.hex_a9.hex_9d.Thm_runningMaximumInheritsPositivePartOfInitialSlopeV1
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_0e.hex_ce.Thm_realSourceBoundedVariationExactInitialSlopeV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_d3.hex_1c.Thm_Kyprianou_Ch06_WorkerC_maximumOccupationProportionality
import Theorems.hex_65.hex_b8.Thm_Kyprianou_Ch06_WorkerC3_negativeIrregularPositiveOccupationEveryHorizon
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA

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

private theorem compoundPoissonOpenUpperEntranceIsIrregularV1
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

private theorem measurablePositiveGermOfRightContinuousPathsV1 :
    ∃ B : Set (NNReal → ℝ), MeasurableSet B ∧
      ∀ p : NNReal → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        (p ∈ B ↔ ∀ d : NNReal, 0 < d → ∃ t : NNReal, 0 < t ∧ t < d ∧ 0 < p t) := by
  let qs : Set ℚ≥0 := Ioi 0
  let G (d : ℚ≥0) : Set (NNReal → ℝ) :=
    ⋃ q : ℚ≥0, if 0 < q ∧ q < d then {f | 0 < f (q:NNReal)} else ∅
  let B := ⋂ d : qs, G d.1
  have hMeas : MeasurableSet B := by
    apply MeasurableSet.iInter
    intro d
    apply MeasurableSet.iUnion
    intro q
    split_ifs
    · exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · exact MeasurableSet.empty
  refine ⟨B,hMeas,?_⟩
  intro p hp
  constructor
  · intro he d hd
    have hdr : (0:ℝ) < d := by exact_mod_cast hd
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hdr
    let q : ℚ≥0 := ⟨r,by exact_mod_cast hr.le⟩
    have hq : 0 < q := by exact_mod_cast hr
    have hqd : (q:NNReal) < d := by exact_mod_cast hr'
    have H := (mem_iInter.mp he) (⟨q,hq⟩ : qs)
    obtain ⟨a,ha⟩ := mem_iUnion.mp H
    change p ∈ (if 0<a ∧ a<q then {f : NNReal → ℝ | 0<f (a:NNReal)} else ∅) at ha
    split_ifs at ha with h
    · exact ⟨a,by exact_mod_cast h.1,(by exact_mod_cast h.2 : (a:NNReal) < (q:NNReal)).trans hqd,ha⟩
    · exact False.elim ha
  · intro H
    apply mem_iInter.mpr
    intro d
    have hd : (0:NNReal) < (d.1:NNReal) := by exact_mod_cast d.2
    obtain ⟨t,ht,htd,hpt⟩ := H (d.1:NNReal) hd
    have he := (hp t).tendsto (eventually_gt_nhds hpt)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    have htdr : (t:ℝ) < (d.1:ℝ) := by exact_mod_cast htd
    have hbetween : (t:ℝ) < min ((t:ℝ)+ε) (d.1:ℝ) := lt_min (by linarith) htdr
    obtain ⟨r,htr,hr⟩ := exists_rat_btwn hbetween
    have hr0 : 0 < (r:ℝ) := (NNReal.coe_nonneg _).trans_lt htr
    let a : ℚ≥0 := ⟨r,by exact_mod_cast hr0.le⟩
    have ha0 : 0 < a := by exact_mod_cast hr0
    have had : a < d.1 := by exact_mod_cast (hr.trans_le (min_le_right _ _))
    have hat : t ≤ (a:NNReal) := by exact_mod_cast htr.le
    have hdist : dist (a:NNReal) t < ε := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hat))]
      change (r:ℝ)-(t:ℝ)<ε
      linarith [hr.trans_le (min_le_left _ _)]
    have hpa : 0 < p (a:NNReal) := hsub ⟨hdist,hat⟩
    apply mem_iUnion.mpr
    exact ⟨a,by simp [ha0,had,hpa]⟩

private theorem openUpperIrregularExcludesCreepingAtStrictNaturalStopV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ioi 0))
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F)
    (x : ℝ) (hx : 0 < x)
    (hτ : IsStoppingTime F (strictUpcrossing (fun t w => if t = 0 then 0 else X t w)
      (fun _ => ⊤) x)) :
    creepingProbability P X (fun _ => ⊤) x = 0 := by
  classical
  let Y (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  have hEq := Bridges.genericZeroNormalisation P X hX.2.1
  let τ := strictUpcrossing Y (fun _ => ⊤) x
  let T (w : Ω) := (τ w).untopD 0
  have hTm : Measurable T := (WithTop.measurable_untopD 0).comp (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
  let V (w : Ω) (u : NNReal) := Y (T w+u) w-Y (T w) w
  let Z (w : Ω) (u : NNReal) := Y u w
  have hYm (u : NNReal) : Measurable (Y u) := by
    by_cases hu : u = 0 <;> simp [Y,hu,hX.1 u]
  have hZm : Measurable Z := measurable_pi_lambda _ hYm
  obtain ⟨E,hEm,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hYmrc : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2,hEq] with w hc he t
    have hp : (fun u => Y u w) = fun u => X u w := funext he
    rw [hp]
    exact (hc t).1
  have hVm : AEMeasurable V P := by
    let V' (w : Ω) (u : NNReal) := E (Z w,T w+u)-E (Z w,T w)
    have hm : Measurable V' := by
      apply measurable_pi_lambda
      intro u
      exact (hEm.comp (hZm.prodMk (hTm.add measurable_const))).sub
        (hEm.comp (hZm.prodMk hTm))
    refine hm.aemeasurable.congr ?_
    filter_upwards [hYmrc] with w hw
    funext u
    simp [V',V,Z,hEval _ hw]
  let Q := P.restrict {w | τ w ≠ ⊤}
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F Y hY hNatural τ hτ T
    (fun w hw => by
      have hn : τ w ≠ ⊤ := by simpa using hw
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
      dsimp [T]
      rw [← hv]
      rfl) univ
    (fun s => MeasurableSet.univ.inter (hτ.measurableSet_le s))
  simp only [bne_iff_ne, Set.indicator_univ] at hLaw
  change Measure.map (fun w => ((1:ℝ),V w)) Q =
    (Measure.map (fun _ : Ω => (1:ℝ)) Q).prod (Measure.map Z P) at hLaw
  obtain ⟨B,hB,hBg⟩ := measurablePositiveGermOfRightContinuousPathsV1
  have hZzero : P (Z ⁻¹' B) = 0 := by
    apply measure_mono_null_ae _ hirr
    filter_upwards [hYmrc,hEq] with w hw he hBmem
    apply (Kyprianou.Ch06.entranceZeroAndPositivePersistence P X (Ioi 0)).1 w |>.mpr
    intro d hd
    obtain ⟨u,hu,hud,hval⟩ := (hBg (Z w) hw).mp hBmem d hd
    change ∀ t, Y t w = X t w at he
    have hval' : 0 < Y u w := hval
    rw [he u] at hval'
    exact ⟨u,hu,hud,hval'⟩
  have hRect := congrArg (fun M : Measure (ℝ × (NNReal → ℝ)) => M (univ ×ˢ B)) hLaw
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk (hVm.mono_measure Measure.restrict_le_self)) (MeasurableSet.univ.prod hB),
    Measure.prod_prod, Measure.map_apply hZm hB,hZzero,mul_zero] at hRect
  have hQzero : Q (V ⁻¹' B) = 0 := by
    convert hRect using 1
    congr 1
    ext w
    simp
  have hMeas : NullMeasurableSet (V ⁻¹' B) Q :=
    (hVm.mono_measure Measure.restrict_le_self).nullMeasurable hB
  have hFin : MeasurableSet {w | τ w ≠ ⊤} :=
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton ⊤).compl
  have hOut : ∀ᵐ w ∂P, τ w ≠ ⊤ → V w ∉ B := by
    have hz : ∀ᵐ w ∂Q, V w ∉ B := by
      apply ae_iff.mpr
      simpa only [not_not] using (show Q {w | V w ∈ B} = 0 from hQzero)
    exact (ae_restrict_iff' hFin).mp hz
  suffices h : P {w | PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0} = 0 by simp [creepingProbability,h]
  have hnull : ∀ᵐ w ∂P, ¬ (PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0) := by
    filter_upwards [hOut,hEq,hYmrc] with w hout he hR
    rintro ⟨hf,hz⟩
    change ∀ t, Y t w = X t w at he
    have hSame : strictUpcrossing X (fun _ => ⊤) x w = τ w := by
      simp only [τ,strictUpcrossing,he]
    change strictUpcrossing X (fun _ => ⊤) x w ≠ ⊤ at hf
    rw [hSame] at hf
    have hval : Y (T w) w = x := by
      change X ((strictUpcrossing X (fun _ => ⊤) x w).untopD 0) w - x = 0 at hz
      rw [hSame, sub_eq_zero] at hz
      rw [he]
      exact hz
    apply hout hf
    have hVrc (r : NNReal) : ContinuousWithinAt (V w) (Ici r) r := by
      let shift (u : NNReal) := T w+u
      have hShift : ContinuousWithinAt shift (Ici r) r :=
        (continuous_const.add continuous_id).continuousWithinAt
      have hMaps : MapsTo shift (Ici r) (Ici (shift r)) :=
        fun u hu => by simpa only [shift,mem_Ici,add_comm] using add_le_add_left hu (T w)
      have hc : ContinuousWithinAt (fun u : NNReal => Y (shift u) w) (Ici r) r :=
        (hR (shift r)).comp hShift hMaps
      exact hc.sub continuousWithinAt_const
    apply (hBg (V w) hVrc).mpr
    intro d hd
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    have ht' : T w = t := by
      change (τ w).untopD 0 = t
      rw [← ht,WithTop.untopD_coe]
    let C : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
      {r | 0 < r ∧ (r : WithTop NNReal) < ⊤ ∧ x < Y r w}
    have htC : sInf C = (t : WithTop NNReal) := ht.symm
    have hh : sInf C < ((t+d : NNReal) : WithTop NNReal) := by
      rw [htC]
      exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ hd)
    obtain ⟨_,⟨u,⟨hu0,huTop,huX⟩,rfl⟩,hu⟩ := sInf_lt_iff.mp hh
    have hut : t ≤ u := by
      apply WithTop.coe_le_coe.mp
      rw [← htC]
      exact sInf_le ⟨u,⟨hu0,huTop,huX⟩,rfl⟩
    have hut' : t < u := by
      refine lt_of_le_of_ne hut ?_
      intro heq
      rw [← heq,← ht',hval] at huX
      exact (lt_irrefl _ huX)
    refine ⟨u-t,tsub_pos_of_lt hut', (tsub_lt_iff_left hut).2 (WithTop.coe_lt_coe.mp hu),?_⟩
    rw [show V w (u-t) = Y (t + (u-t)) w - Y (T w) w by simp only [V,ht']]
    rw [add_comm t,tsub_add_cancel_of_le hut,hval]
    exact sub_pos.mpr huX
  simpa only [not_not] using ae_iff.mp hnull

private theorem openUpperIrregularExcludesCreepingAnySpaceV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hIrr : IsIrregularFor P X 0 (Ioi 0)) :
    creepingProbability P X (fun _ => ⊤) 1 = 0 := by
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let Ωc := NullMeasurableSpace Omega P
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess P.completion Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hIc : IsIrregularFor P.completion Xc 0 (Ioi 0) := hIrr
  let Y (t : NNReal) (w : Ωc) := if t = 0 then 0 else Xc t w
  have hY : IsLevyProcess Y P.completion := Bridges.realLevySourceToPublished P.completion Xc hXc
  have hYm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0 <;> simp [Y,ht,hXc.1 t]
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P.completion Y hYm
  let e (w : Ωc) := (Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w).untopD 0
  let H (w : Ωc) := (Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w).untopD 0
  have hE (w : Ωc) (hw : Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w ≠ ⊤) :
      Kyprianou.Ch03.firstEntranceTime Y (Ioi (1:ℝ)) w = (e w : WithTop NNReal) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [e,← ht,WithTop.untopD_coe]
  have hH (w : Ωc) (hw : Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w ≠ ⊤) :
      Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) w = (H w : WithTop NNReal) := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hw
    simp only [H,← ht,WithTop.untopD_coe]
  have hStop := Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime P.completion F Y hY hF
    (Ioi (1:ℝ)) (Or.inl isOpen_Ioi) e H
    (fun w hw => hE w (by simpa using hw)) (fun w hw => hH w (by simpa using hw))
  have ht : Kyprianou.Ch03.firstHittingTime Y (Ioi (1:ℝ)) = strictUpcrossing Y (fun _ => ⊤) 1 := by
    funext w
    simp only [Kyprianou.Ch03.firstHittingTime,strictUpcrossing,WithTop.coe_lt_top,true_and,mem_Ioi]
  rw [ht] at hStop
  have hz : creepingProbability P.completion Xc (fun _ => ⊤) 1 = 0 :=
    openUpperIrregularExcludesCreepingAtStrictNaturalStopV1 P.completion Xc hXc hIc F hF 1 zero_lt_one hStop
  exact hz

private theorem nonnegativeClockCompositionInitialSlopeV1
    (M : NNReal → ℝ) (T : NNReal → NNReal) (d a : ℝ) (hM0 : M 0 = 0)
    (hm : Tendsto (fun t => M t/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 d))
    (hs : Tendsto (fun r => (T r:ℝ)/(r:ℝ)) (𝓝[Ioi 0] 0) (𝓝 a)) :
    Tendsto (fun r => M (T r)/(r:ℝ)) (𝓝[Ioi 0] 0) (𝓝 (d*a)) := by
  let G (t : NNReal) : ℝ := if t = 0 then d else M t/(t:ℝ)
  have hG : Tendsto G (𝓝 (0:NNReal)) (𝓝 d) := by
    have hUnion : Ioi (0:NNReal) ∪ {0} = univ := by
      ext t
      rcases eq_or_lt_of_le (show (0:NNReal) ≤ t from bot_le) with ht | ht
      · simp [← ht]
      · simp [ht]
    rw [← nhdsWithin_univ,← hUnion,nhdsWithin_union,tendsto_sup]
    constructor
    · apply hm.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:NNReal))] with t ht
      simp [G, (show 0<t from ht).ne']
    · rw [nhdsWithin_singleton]
      change Filter.map G (pure (0:NNReal)) ≤ 𝓝 d
      rw [Filter.map_pure,show G 0 = d by simp [G]]
      exact pure_le_nhds _
  have h0 : Tendsto (fun t : NNReal => (t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.continuousWithinAt
  have hTr : Tendsto (fun r => (T r:ℝ)) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have hh := hs.mul h0
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:NNReal))] with r hr
    exact div_mul_cancel₀ _ (show (r:ℝ) ≠ 0 by exact_mod_cast (show 0<r from hr).ne')
  have hT : Tendsto T (𝓝[Ioi 0] 0) (𝓝 0) := NNReal.tendsto_coe.mp hTr
  have hh := (hG.comp hT).mul hs
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:NNReal))] with r hr
  by_cases ht : T r = 0
  · simp [Function.comp_def,G,ht,hM0]
  · have hn : (T r:ℝ) ≠ 0 := by exact_mod_cast ht
    change G (T r)*((T r:ℝ)/(r:ℝ)) = M (T r)/(r:ℝ)
    simp only [G,ht,if_false]
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn]

private theorem initialKilledPathSlopeEqualsExponentSlopeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : NNReal → Ω → ℝ) (A : NNReal → Ω → Prop)
    [∀ s w, Decidable (A s w)]
    (φ : ℝ → ℝ) (d e : ℝ)
    (hNonnegative : ∀ s : NNReal, ∀ᵐ w ∂P, A s w → 0 ≤ H s w)
    (hSurvive : ∀ᵐ w ∂P, ∃ δ : NNReal, 0 < δ ∧ ∀ s : NNReal, s < δ → A s w)
    (hPath : ∀ᵐ w ∂P, Tendsto (fun s : NNReal => H s w/(s:ℝ)) (𝓝[Ioi 0] 0) (𝓝 d))
    (hLap : ∀ s : NNReal, ∀ q : ℝ, 0 ≤ q →
      (∫ w, if A s w then Real.exp (-q*H s w) else 0 ∂P) = Real.exp (-(s:ℝ)*φ q))
    (hRate : Tendsto (fun q : ℝ => φ q/q) atTop (𝓝 e))
    (r : ℕ → NNReal) (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝[Ioi 0] 0))
    (hInv : Tendsto (fun n => ((r n:NNReal):ℝ)⁻¹) atTop atTop) : d = e := by
  let q (n : ℕ) : ℝ := ((r n:NNReal):ℝ)⁻¹
  let f (n : ℕ) (w : Ω) : ℝ := if A (r n) w then Real.exp (-q n*H (r n) w) else 0
  have hq (n : ℕ) : 0 ≤ q n := by
    exact inv_nonneg.mpr (NNReal.coe_nonneg _)
  have hFormula (n : ℕ) : (∫ w, f n w ∂P) = Real.exp (-(r n:ℝ)*φ (q n)) :=
    hLap (r n) (q n) (hq n)
  have hFInt (n : ℕ) : Integrable (f n) P := by
    by_contra! hc
    have hn := hFormula n
    rw [integral_undef hc] at hn
    exact (Real.exp_ne_zero _) hn.symm
  have hB (n : ℕ) : ∀ᵐ w ∂P, ‖f n w‖ ≤ (1:ℝ) := by
    filter_upwards [hNonnegative (r n)] with w hw
    by_cases hA : A (r n) w
    · simp only [f,hA,if_true,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq n)) (hw hA))
    · simp [f,hA]
  have hCon : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (Real.exp (-d))) := by
    filter_upwards [hSurvive,hPath] with w hsur hpath
    obtain ⟨δ,hδ,hAlive⟩ := hsur
    have he : ∀ᶠ n in atTop, r n < δ := hr0 (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
    have hh := (Real.continuous_exp.tendsto (-d)).comp ((hpath.comp hr0).neg)
    apply hh.congr'
    filter_upwards [he] with n hn
    simp only [Function.comp_apply,f,q, hAlive (r n) hn,if_true,div_eq_mul_inv]
    congr 1
    ring
  have hdLim := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := P)
    (F := f) (f := fun _ : Ω => Real.exp (-d)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun n => (hFInt n).aestronglyMeasurable) (Eventually.of_forall hB)
    (integrable_const _) hCon
  have hMain : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (Real.exp (-d))) := by
    simpa using hdLim
  have heLim : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (Real.exp (-e))) := by
    have he := (Real.continuous_exp.tendsto (-e)).comp ((hRate.comp hInv).neg)
    apply he.congr
    intro n
    rw [hFormula]
    change Real.exp (-(φ (q n) / q n)) = _
    congr 1
    simp only [q,div_inv_eq_mul]
    ring
  have hf : -d = -e := Real.exp_injective (tendsto_nhds_unique hMain heLim)
  linarith

private theorem positiveInitialPathSlopeForcesLowerIrregularityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (d : ℝ) (hd : 0 < d)
    (hSlope : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 d)) :
    IsIrregularFor P X 0 (Iio 0) := by
  unfold IsIrregularFor
  rw [← measure_empty (μ := P)]
  apply measure_congr
  filter_upwards [hSlope] with w hw
  apply propext
  change firstEntranceTime X 0 (Iio 0) w = 0 ↔ False
  constructor
  · intro hh
    have he := hw (eventually_gt_nhds hd)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    let δ : NNReal := ε.toNNReal
    have hδ : 0 < δ := Real.toNNReal_pos.mpr hε
    have hlow : (δ : WithTop NNReal) ≤ firstEntranceTime X 0 (Iio 0) w := by
      apply le_sInf
      rintro _ ⟨t,⟨ht,hx⟩,rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! htδ
      have hdist : dist t 0 < ε := by
        rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)]
        have h' : (t:ℝ) < δ := by exact_mod_cast htδ
        simpa [δ,Real.coe_toNNReal _ hε.le] using h'
      have hPos : 0 < X t w := by
        have htR : 0 < (t:ℝ) := by exact_mod_cast ht
        have hRatio : 0 < X t w / (t:ℝ) := hsub ⟨hdist,ht⟩
        exact (div_pos_iff.mp hRatio).elim And.left (fun e => (not_lt_of_gt htR e.2).elim)
      exact (not_lt_of_ge hPos.le) (by simpa using hx)
    rw [hh] at hlow
    exact (not_le_of_gt hδ) (WithTop.coe_le_coe.mp hlow)
  · exact False.elim
private theorem boundedVariationCreepingFromActualClockSlopeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (δ : ℝ) (a : NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b))
    (hSlope : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 δ))
    (hOcc : ∀ᵐ w ∂P, ∀ t : NNReal,
      (∫ s in Icc (0:NNReal) t, if X s w = runningMaximum X s w then (1:ℝ) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))) = (a:ℝ)*(L t w:ℝ)) :
    (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔
      0 < max δ 0 * (a:ℝ)) := by
  classical
  obtain ⟨η,d,ν,Φ,hTrip,hΦ⟩ := realRayLadderBernsteinTripletExistsForCompatibleClockV1
    P X F L κ hX hL hComplete hAdapted hIndependent hκ
  obtain ⟨_,_,hT⟩ := Kyprianou.Ch06.ascendingLadderTimeDriftV2 P F X L a hX hL
    hComplete hAdapted hIndependent hOcc
  let H (s : NNReal) (w : Ω) : ℝ := runningMaximum X ((inverseLocalTime L s w).untopD 0) w
  let A (s : NNReal) (w : Ω) := inverseLocalTime L s w ≠ ⊤
  have hInitial : ∀ᵐ w ∂P, ∃ ε : NNReal, 0 < ε ∧ ∀ s : NNReal, s < ε → A s w :=
    hT.mono fun w hw => hw.1
  have hNonneg (r : NNReal) : ∀ᵐ w ∂P, A r w → 0 ≤ H r w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hp _
    let t := (inverseLocalTime L r w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hp u).1) (fun u => by
        rcases (hp u).2 with hu | hLim
        · subst u
          exact ⟨X 0 w, by simp⟩
        · exact hLim) t
    have hB : BddAbove ((fun u => X u w) '' Icc 0 t) :=
      ⟨b,fun y ⟨u,hu,e⟩ => e ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    change 0 ≤ runningMaximum X t w
    rw [← h0]
    exact le_csSup hB ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
  have hPath : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => H t w/(t:ℝ)) (𝓝[Ioi 0] 0)
      (𝓝 (max δ 0 * (a:ℝ))) := by
    filter_upwards [hT,hSlope,hX.2.1] with w htw hsw h0
    have hM := runningMaximumInheritsPositivePartOfInitialSlopeV1 X w δ h0 hsw
    have hZero : runningMaximum X 0 w = 0 := by
      unfold runningMaximum
      simp [h0]
    have hi : Tendsto (fun r : NNReal => (((inverseLocalTime L r w).untopD 0 / r : NNReal):ℝ))
        (𝓝[Ioi 0] 0) (𝓝 (a:ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp htw.2
    exact nonnegativeClockCompositionInitialSlopeV1 (fun t => runningMaximum X t w)
      (fun u => (inverseLocalTime L u w).untopD 0) (max δ 0) a hZero hM
      (by simpa only [NNReal.coe_div] using hi)
  have hLap (s : NNReal) (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, if A s w then Real.exp (-q*H s w) else 0 ∂P) = Real.exp (-(s:ℝ)*Φ q) := by
    have h := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
      intro t b hb
      simpa using hκ 0 b (by simp) hb t)
    have hs := (h q hq).2 s
    have he : (κ 0 (q:ℂ)).re = Φ q := by rw [hΦ q hq]; simp
    rw [he] at hs
    simpa [A,H,not_not] using hs
  have hRate := Kyprianou.Ch05.killedLaplaceExponentSlopeLimitV1 η d ν Φ hTrip
  let r (n : ℕ) : NNReal := (1/2)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr0r : Tendsto (fun n => (r n:ℝ)) atTop (𝓝 0) := by
    simpa [r,NNReal.coe_div,NNReal.coe_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))
  have hr0 : Tendsto r atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp hr0r,Eventually.of_forall hr⟩
  have hInv : Tendsto (fun n => (r n:ℝ)⁻¹) atTop atTop := by
    simpa [r,NNReal.coe_div,NNReal.coe_pow,inv_pow] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have he := initialKilledPathSlopeEqualsExponentSlopeV1 P H A Φ (max δ 0 * (a:ℝ)) d
    hNonneg hInitial hPath hLap hRate r hr hr0 hInv
  have hKrate : Tendsto (fun q : ℝ => (κ 0 (q:ℂ)).re/q) atTop (𝓝 d) := by
    apply hRate.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    simp [hΦ q hq]
  rw [he]
  constructor
  · intro h
    obtain ⟨d',hd',h'⟩ := Kyprianou.Ch07.creepingImpliesPositiveAscendingDrift P X F L κ hX hNC hL hκ 1 zero_lt_one h
    simpa only [tendsto_nhds_unique h' hKrate] using hd'
  · intro h
    exact Kyprianou.Ch07.positiveAscendingDriftImpliesCreeping P X F L κ hX hNC hL hκ 1 zero_lt_one ⟨d,h,hKrate⟩

private theorem positiveInitialPathSlopeForcesUpperRegularityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (d : ℝ) (hd : 0 < d)
    (hSlope : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 d)) :
    IsRegularFor P X 0 (Ioi 0) := by
  unfold IsRegularFor
  rw [← measure_univ (μ := P)]
  apply measure_congr
  filter_upwards [hSlope] with w hw
  apply propext
  change firstEntranceTime X 0 (Ioi 0) w = 0 ↔ True
  refine ⟨fun _ => trivial,fun _ => ?_⟩
  apply ((Kyprianou.Ch06.entranceZeroAndPositivePersistence P X (Ioi 0)).1 w).mpr
  intro r hr
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hw (eventually_gt_nhds hd))
  let e : NNReal := ε.toNNReal
  have he : 0 < e := Real.toNNReal_pos.mpr hε
  let t : NNReal := min e r / 2
  have ht : 0 < t := div_pos (lt_min he hr) (by norm_num)
  have hlt : t < min e r := div_lt_self (lt_min he hr) (by norm_num)
  refine ⟨t,ht,hlt.trans_le (min_le_right _ _),?_⟩
  have hdist : dist t 0 < ε := by
    rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)]
    have hh := hlt.trans_le (min_le_left _ _)
    have h' : (t:ℝ) < (e:ℝ) := by exact_mod_cast hh
    simpa [e,Real.coe_toNNReal _ hε.le] using h'
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  exact (div_pos_iff.mp (hsub ⟨hdist,ht⟩)).elim And.left
    (fun h => (not_lt_of_gt htR h.2).elim)

private theorem nnrealLebesgueOnUnitIntervalFiniteV1 :
    (Measure.map Real.toNNReal ((volume : Measure ℝ).restrict (Ici (0:ℝ)))) (Icc 0 1) ≠ ⊤ := by
  have hpre : Real.toNNReal ⁻¹' Icc (0 : NNReal) 1 ∩ Ici (0:ℝ) = Icc (0:ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨ht,hn⟩
      have hh : (t.toNNReal:ℝ) ≤ (1:ℝ) := by exact_mod_cast ht.2
      exact ⟨hn,by simpa [Real.coe_toNNReal _ hn] using hh⟩
    · rintro ⟨ht0,ht1⟩
      have hh : (t.toNNReal:ℝ) ≤ (1:ℝ) := by simpa [Real.coe_toNNReal _ ht0] using ht1
      exact ⟨⟨bot_le,by exact_mod_cast hh⟩,ht0⟩
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Icc,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Icc),hpre,Real.volume_Icc]
  simp

private theorem runningMaximumOccupationIntegralPositiveV1
    {Ω : Type} [MeasurableSpace Ω] (X : NNReal → Ω → ℝ) (w : Ω)
    (hp : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : ℝ, Tendsto (fun u => X u w) (𝓝[Iio t] t) (𝓝 x)))
    (hPos : 0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))
       ({t | X t w = runningMaximum X t w} ∩ Icc 0 1)) :
    0 < (∫ s in Icc (0:NNReal) 1, if X s w = runningMaximum X s w then (1:ℝ) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))) := by
  classical
  let μ : Measure NNReal := Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))
  let C := {t : NNReal | X t w = runningMaximum X t w}
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hXm : Measurable (fun t => X t w) := by
    have hm : Measurable (fun t : NNReal => E ((fun u => X u w),t)) :=
      hE.comp (measurable_const.prodMk measurable_id)
    have he : (fun t => E ((fun u => X u w),t)) = fun t => X t w := funext (hEval _ (fun t => (hp t).1))
    rw [← he]
    exact hm
  have hB (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hp u).1) (fun u => by
        rcases (hp u).2 with hu | hLim
        · subst u
          exact ⟨X 0 w, by simp⟩
        · exact hLim) t
    exact ⟨b,fun y ⟨u,hu,e⟩ => e ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
  have hMon : Monotone (fun t => runningMaximum X t w) := by
    intro s t hst
    change sSup ((fun u => X u w) '' Icc 0 s) ≤ sSup ((fun u => X u w) '' Icc 0 t)
    apply csSup_le
    · exact ⟨X 0 w,⟨0,⟨le_rfl,bot_le⟩,rfl⟩⟩
    · rintro y ⟨u,hu,rfl⟩
      exact le_csSup (hB t) ⟨u,⟨hu.1,hu.2.trans hst⟩,rfl⟩
  have hCm : MeasurableSet C := measurableSet_eq_fun hXm hMon.measurable
  have hFin : μ (C ∩ Icc 0 1) ≠ ⊤ := ne_top_of_le_ne_top nnrealLebesgueOnUnitIntervalFiniteV1
    (measure_mono inter_subset_right)
  have hind : (fun t => if X t w = runningMaximum X t w then (1:ℝ) else 0) =
      C.indicator (fun _ => (1:ℝ)) := by
    funext t
    simp [C,Set.indicator_apply]
  change 0 < (∫ s in Icc (0:NNReal) 1, _ ∂μ)
  rw [hind,integral_indicator hCm, setIntegral_const, smul_eq_mul,mul_one,
    measureReal_def,Measure.restrict_apply hCm]
  exact ENNReal.toReal_pos hPos.ne' hFin

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    let upCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) 1
    let downCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P (fun t omega => -X t omega)
          (fun _ => (⊤ : WithTop NNReal)) 1
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    ((sigma2 = 0 ∧ finiteVariationJumpMass) →
       (upCreeps ↔ 0 < canonicalDrift)) := by
  dsimp only
  intro hBV
  classical
  let δ := b - ∫ x : ℝ in {x | |x| < 1}, x ∂Pi
  let Q := P.completion
  let Ωc := NullMeasurableSpace Omega P
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi Q = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess Q Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
  have hSlope : ∀ᵐ w ∂Q, Tendsto (fun t : NNReal => Xc t w/(t:ℝ)) (𝓝[Ioi 0] 0) (𝓝 δ) :=
    realSourceBoundedVariationExactInitialSlopeV1 P X hX b sigma2 Pi hTriplet hBV
  change 0 < creepingProbability Q Xc (fun _ => ⊤) 1 ↔ 0 < δ
  have hOpenToClosed : {w | firstEntranceTime Xc 0 (Ioi 0) w = 0} ⊆
      {w | firstEntranceTime Xc 0 (Ici 0) w = 0} := by
    intro w hw
    change firstEntranceTime Xc 0 (Ioi 0) w = 0 at hw
    change firstEntranceTime Xc 0 (Ici 0) w = 0
    apply le_antisymm _ (show (0 : WithTop NNReal) ≤ _ from bot_le)
    rw [← hw]
    unfold firstEntranceTime
    apply sInf_le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht.1,Ioi_subset_Ici_self ht.2⟩,rfl⟩
  have hNoCreepAndDrift (h : IsIrregularFor Q Xc 0 (Ioi 0)) :
      (0 < creepingProbability Q Xc (fun _ => ⊤) 1 ↔ 0 < δ) := by
    rw [openUpperIrregularExcludesCreepingAnySpaceV1 Q Xc hXc h]
    constructor
    · exact fun h => (lt_irrefl _ h).elim
    · intro hd
      have hr := positiveInitialPathSlopeForcesUpperRegularityV1 Q Xc δ hd hSlope
      unfold IsIrregularFor at h
      unfold IsRegularFor at hr
      exact ((one_ne_zero : (1:ENNReal) ≠ 0) (hr.symm.trans h)).elim
  by_cases hCP : IsCompoundPoissonProcess Q Xc
  · exact hNoCreepAndDrift (compoundPoissonOpenUpperEntranceIsIrregularV1 Q Xc hXc hCP)
  rcases Kyprianou.Ch06.Bridges.closedPositiveEntranceRegularOrIrregularV2 Q Xc hXc with hReg|hIrr
  · obtain ⟨G,L,κ,hNat,hL,hCont,hK,_,_⟩ :=
      canonicalRegularInverseLadderBivariateExponentV1 Q Xc hXc hReg
    let F (t : NNReal) : MeasurableSpace Ωc := G t
    have hC (t : NNReal) (A : Set Ωc) (hA : Q A = 0) : MeasurableSet[F t] A := by
      change MeasurableSet[G t] A
      obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
      rw [hNat t]
      exact (le_sup_right : MeasurableSpace.generateFrom
        {B : Set Ωc | ∃ N : Set Ωc, MeasurableSet N ∧ Q N = 0 ∧ B ⊆ N} ≤ _) A
        (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hN,hAN⟩)
    have hA (t : NNReal) : Measurable[F t] (Xc t) := by
      have h := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 Q
        (fun t w => if t = 0 then 0 else Xc t w) G hNat t
      by_cases ht : t = 0
      · subst t
        intro A hA
        by_cases hz : (0 : Real) ∈ A
        · have hn : Q (Xc 0 ⁻¹' A)ᶜ = 0 := by
            rw [← measure_empty (μ := Q)]
            apply measure_congr
            filter_upwards [hXc.2.1] with w hw
            apply propext
            change (¬ Xc 0 w ∈ A) ↔ False
            simp [hw,hz]
          simpa only [compl_compl] using (hC 0 _ hn).compl
        · apply hC 0
          rw [← measure_empty (μ := Q)]
          apply measure_congr
          filter_upwards [hXc.2.1] with w hw
          apply propext
          change Xc 0 w ∈ A ↔ False
          simp [hw,hz]
      · simpa [F,ht] using h
    have hI := completedNaturalFiltrationFutureRectanglesV1 Q G Xc hXc hNat
    have hCL : IsContinuousLocalTimeAtMaximum Q F Xc L := by
      obtain ⟨hFil,hFR,hLa,hPath,hNonzero,hRegen,_,_⟩ := hL
      refine ⟨hFil,hLa,?_,hNonzero,hRegen⟩
      filter_upwards [hPath,hCont] with w hw hc
      exact ⟨hc.1,hw.2.1,hc.2,hw.2.2⟩
    obtain ⟨a,hOcc⟩ := Kyprianou.Ch06.WorkerC.maximumOccupationProportionality Q F Xc L hXc hReg hCL
    have hK' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (s : NNReal) :
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum Xc (tau.untopD 0) w) : ℂ)) ∂Q) =
        Complex.exp (-((s : ℝ) : ℂ) * κ a b) := by
      simpa only [neg_add,sub_eq_add_neg,neg_mul] using hK a b ha hb s
    rw [boundedVariationCreepingFromActualClockSlopeV1 Q Xc F L κ δ a hXc hCP hL hC hA hI
      hK' hSlope hOcc]
    constructor
    · intro h
      by_contra! hd
      rw [max_eq_right hd,zero_mul] at h
      exact (lt_irrefl _ h)
    · intro hd
      have hIrrNeg := positiveInitialPathSlopeForcesLowerIrregularityV1 Q Xc δ hd hSlope
      have hPos := Kyprianou.Ch06.WorkerC3.negativeIrregularPositiveOccupationEveryHorizon
        Q Xc hXc hIrrNeg
      have ha : 0 < a := by
        by_contra! hn
        have ha0 : a = 0 := le_antisymm hn bot_le
        have hFalse : ∀ᵐ w ∂Q, False := by
          filter_upwards [hPos,hOcc,hXc.2.2.2.2] with w hP hO hpath
          have hJ := runningMaximumOccupationIntegralPositiveV1 Xc w hpath (hP 1 zero_lt_one)
          rw [hO 1,ha0,NNReal.coe_zero,zero_mul] at hJ
          exact (lt_irrefl _ hJ)
        obtain ⟨w,hw⟩ := hFalse.exists
        exact hw
      rw [max_eq_left hd.le]
      exact mul_pos hd (by exact_mod_cast ha)
  · apply hNoCreepAndDrift
    unfold IsIrregularFor at *
    exact measure_mono_null hOpenToClosed hIrr
