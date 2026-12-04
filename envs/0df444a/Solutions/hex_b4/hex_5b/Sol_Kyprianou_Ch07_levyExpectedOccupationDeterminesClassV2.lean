-- Prove2me | solution 1 for Kyprianou.Ch07.levyExpectedOccupationDeterminesClassV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:17:43.26492+00:00
-- url     : https://prove2.me/submissions/fe0e4f13-2151-42c2-87bc-81a3fffe6820

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Filtration
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_37.hex_f9.Thm_Kyprianou_Ch07_lateVisitsProbabilityLeInfiniteOccupationV2
import Mathlib.Tactic.Positivity
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Theorems.hex_e6.hex_cc.Thm_Kyprianou_Ch07_completedLawsGiveDeterministicRestartV2
import Theorems.hex_10.hex_81.Thm_Kyprianou_Ch07_aemeasurableTotalOccupationTimeV2
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let finite : Prop := ∃ a : ℝ, 0 < a ∧ (∫⁻ w, occupationTime X a w ∂P) < ⊤
    (IsTransientLevyProcess P X ↔ finite) ∧
    (IsRecurrentLevyProcess P X ↔ ¬ finite) := by
  have lastExitTimeSetVolumeBoundV1 (f : ℝ → ℝ) (c r k : ℝ) (hk : 0 ≤ k)
      (A : Set ℝ) (hA : ∀ s ∈ A, |f s-c| < r)
      (hFar : ∀ s ∈ A, ∀ t, s+k ≤ t → r+r ≤ |f t-f s|) :
      volume A ≤ ENNReal.ofReal (k+k) := by
    rcases A.eq_empty_or_nonempty with he | ⟨z,hz⟩
    · simp [he]
    have hsep (s : ℝ) (hs : s ∈ A) (t : ℝ) (ht : t ∈ A) : t < s+k := by
      by_contra! h
      have hlt : |f t-f s| < r+r := by
        calc
          |f t-f s| = |(f t-c) + -(f s-c)| := by ring_nf
          _ ≤ |f t-c| + |-(f s-c)| := abs_add_le _ _
          _ < r+r := by rw [abs_neg]; exact add_lt_add (hA t ht) (hA s hs)
      exact (not_lt_of_ge (hFar s hs t h)) hlt
    have hi : A ⊆ Icc (z-k) (z+k) := by
      intro t ht
      exact ⟨by linarith [hsep t ht z hz],(hsep z hz t ht).le⟩
    calc
      _ ≤ volume (Icc (z-k) (z+k)) := measure_mono hi
      _ = _ := by rw [Real.volume_Icc]; congr 1; ring

  have uniformIntervalOccupationFromLastExitRestartV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω)) (X : NNReal → Ω → ℝ)
      (hX : ∀ t, @Measurable Ω ℝ (F t) _ (X t))
      (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
        Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
          P B • Measure.map (fun w u => X u w) P)
      (k : NNReal) (r : ℝ) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C)
      (havoid : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        f ∈ C → ∀ t ≥ k, r+r ≤ |f t|) :
      ∀ c : ℝ, P {w | (fun u => X u w) ∈ C} *
        (∫⁻ t : ℝ in Ici 0, P {w | |X t.toNNReal w-c| < r}) ≤ ENNReal.ofReal ((k:ℝ)+k) := by
    intro c
    let p := P {w | (fun u => X u w) ∈ C}
    let B := {y : ℝ | |y-c| < r}
    have hB : MeasurableSet B := measurableSet_lt
      (continuous_abs.measurable.comp (measurable_id.sub_const c)) measurable_const
    have hXm (t : NNReal) : Measurable (X t) := (hX t).mono (F.le t) le_rfl
    obtain ⟨E,hE,hEv⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let Z (s : NNReal) (w : Ω) := E ((fun t => X t w),s)
    have hz (a : ℝ × Ω → NNReal) (hm : Measurable a) : Measurable (fun z : ℝ × Ω => Z (a z) z.2) :=
      hE.comp (((measurable_pi_lambda _ hXm).comp measurable_snd).prodMk hm)
    let D : Set (ℝ × Ω) := {z | |Z z.1.toNNReal z.2-c| < r ∧
      (fun u => Z (z.1.toNNReal+u) z.2-Z z.1.toNNReal z.2) ∈ C}
    have hD : MeasurableSet D := by
      have hm : Measurable (fun z : ℝ × Ω => z.1.toNNReal) := measurable_real_toNNReal.comp measurable_fst
      exact ((hz _ hm) hB).inter ((measurable_pi_lambda _ fun u =>
        (hz (fun z => z.1.toNNReal+u) (hm.add_const u)).sub (hz _ hm)) hC)
    have hID (t : ℝ) : P {w | (t,w) ∈ D} = p * P {w | |X t.toNNReal w-c| < r} := by
      let s := t.toNNReal
      let A := (X s) ⁻¹' B
      let Y (w : Ω) (u : NNReal) := X (s+u) w-X s w
      let H := Y ⁻¹' C
      have hY : Measurable Y := measurable_pi_lambda _ fun u => (hXm _).sub (hXm _)
      have hH : MeasurableSet H := hY hC
      have hm : P {w | (t,w) ∈ D} = P (H ∩ A) := by
        apply measure_congr
        filter_upwards [hRC] with w hw
        have he (v : NNReal) : Z v w = X v w := hEv _ hw _
        change (|Z s w-c| < r ∧ (fun u => Z (s+u) w - Z s w) ∈ C) =
          ((fun u => X (s+u) w - X s w) ∈ C ∧ |X s w-c| < r)
        simp only [he,and_comm]
      have Har : MeasurableSet[F s] A := hX s hB
      have hh := congrArg (fun μ : Measure (NNReal → ℝ) => μ C) (hDet s A Har)
      rw [Measure.map_apply hY hC,Measure.restrict_apply hH,Measure.smul_apply,
        Measure.map_apply (measurable_pi_lambda _ hXm) hC] at hh
      change P (H ∩ A) = P A • p at hh
      rw [hm,hh,smul_eq_mul,mul_comm]
      rfl
    let μ : Measure ℝ := volume.restrict (Ici 0)
    let f (z : ℝ × Ω) := D.indicator (fun _ => (1:ENNReal)) z
    have hf : Measurable f := measurable_const.indicator hD
    have hid (t : ℝ) : (∫⁻ w, f (t,w) ∂P) = p * P {w | |X t.toNNReal w-c| < r} := by
      rw [← hID]
      have hc : MeasurableSet {w | (t,w) ∈ D} := (measurable_const.prodMk measurable_id) hD
      rw [← lintegral_indicator_one hc]
      apply lintegral_congr
      intro w
      by_cases h : (t,w) ∈ D <;> simp [f,h]
    have hl : (∫⁻ t, ∫⁻ w, f (t,w) ∂P ∂μ) = ∫⁻ w, ∫⁻ t, f (t,w) ∂μ ∂P :=
      lintegral_lintegral_swap hf.aemeasurable
    have hm : Measurable (fun t : ℝ => P {w | |X t.toNNReal w-c| < r}) := by
      let B' := {z : ℝ × Ω | Z z.1.toNNReal z.2 ∈ B}
      have hB' : MeasurableSet B' := hz _ (measurable_real_toNNReal.comp measurable_fst) hB
      let g := B'.indicator (fun _ => (1:ENNReal))
      have hg : Measurable g := measurable_const.indicator hB'
      have H : Measurable (fun t : ℝ => ∫⁻ w, g (t,w) ∂P) := Measurable.lintegral_prod_right (f := fun t w => g (t,w)) hg
      convert H using 1
      funext t
      change P (X t.toNNReal ⁻¹' B) = _
      rw [← lintegral_indicator_one ((hXm t.toNNReal) hB)]
      apply lintegral_congr_ae
      filter_upwards [hRC] with w hw
      have he : Z t.toNNReal w = X t.toNNReal w := hEv _ hw _
      by_cases h : X t.toNNReal w ∈ B
      · have h2 : (t,w) ∈ B' := by change Z t.toNNReal w ∈ B; rwa [he]
        simp [g,h2,h,Set.mem_preimage]
      · have h2 : (t,w) ∉ B' := by change Z t.toNNReal w ∉ B; rwa [he]
        simp [g,h2,h,Set.mem_preimage]
    change p * (∫⁻ t, P {w | |X t.toNNReal w-c| < r} ∂μ) ≤ _
    rw [← lintegral_const_mul p hm, ← lintegral_congr hid,hl]
    calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal ((k:ℝ)+k) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hRC] with w hw
        let A := {t : ℝ | 0 ≤ t ∧ (t,w) ∈ D}
        have hset : MeasurableSet {t : ℝ | (t,w) ∈ D} := (measurable_id.prodMk measurable_const) hD
        have he (v : NNReal) : Z v w = X v w := hEv _ hw _
        have heq : (∫⁻ t, f (t,w) ∂μ) = volume A := by
          have h : (f ∘ (fun t : ℝ => (t,w))) = {t : ℝ | (t,w) ∈ D}.indicator (fun _ => (1:ENNReal)) := by
            funext t; by_cases hz : (t,w) ∈ D <;> simp [f,hz]
          change (∫⁻ t, (f ∘ (fun t : ℝ => (t,w))) t ∂μ) = _
          rw [h]
          change (∫⁻ t, {t : ℝ | (t,w) ∈ D}.indicator 1 t ∂μ) = _
          rw [lintegral_indicator_one hset,show μ = volume.restrict (Ici 0) from rfl,
            Measure.restrict_apply hset,inter_comm]
          rfl
        rw [heq]
        apply lastExitTimeSetVolumeBoundV1 (fun t => X t.toNNReal w) c r (k:ℝ) k.coe_nonneg A
        · intro s hs
          have h := hs.2.1
          simpa only [he] using h
        · intro s hs t ht
          have hsn : 0 ≤ s := hs.1
          have htn : 0 ≤ t := le_trans hsn (le_trans (le_add_of_nonneg_right k.coe_nonneg) ht)
          let v := s.toNNReal
          let u := t.toNNReal-v
          have hst : v ≤ t.toNNReal := Real.toNNReal_mono ((le_add_of_nonneg_right k.coe_nonneg).trans ht)
          have hsu : v+u = t.toNNReal := add_tsub_cancel_of_le hst
          have hku : k ≤ u := by
            apply (le_tsub_iff_right hst).mpr
            exact_mod_cast (show (k:ℝ) + (v:ℝ) ≤ (t.toNNReal:ℝ) by
              simpa [v,Real.coe_toNNReal _ hsn,Real.coe_toNNReal _ htn,add_comm] using ht)
          have hc : (fun u => X (v+u) w-X v w) ∈ C := by
            have hh := hs.2.2
            simpa only [he] using hh
          have hrc (t : NNReal) : ContinuousWithinAt (fun u => X (v+u) w-X v w) (Ici t) t := by
            have hadd : ContinuousWithinAt (fun u : NNReal => v+u) (Ici t) t := (continuous_const.add continuous_id : Continuous (fun u : NNReal => v+u)).continuousWithinAt
            exact ((hw (v+t)).comp hadd (fun x hx => add_le_add_right (show t ≤ x from hx) v)).sub continuousWithinAt_const
          simpa only [hsu] using havoid _ hrc hc u hku
      _ = _ := by simp
  have finiteChanceOccupationImpliesPositiveNoReturnTestV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (a b : ℝ) (ha : 0 < a) (hab : a < b)
      (hfinite : P {w | occupationTime X b w = ⊤} < 1)
      (q : ℕ → NNReal) :
      ∃ k : ℕ, 0 < P {w | ∀ n : ℕ, (k:NNReal) ≤ q n → a ≤ |X (q n) w|} := by
    by_contra! hn
    have H (k : ℕ) : ∀ᵐ w ∂P, ∃ n : ℕ, (k:NNReal) ≤ q n ∧ |X (q n) w| < a := by
      apply ae_iff.mpr
      simpa only [not_exists,not_and,not_lt] using nonpos_iff_eq_zero.mp (hn k)
    have hlate : ∀ᵐ w ∂P, ∀ t : NNReal, ∃ s ≥ t, |X s w| < a := by
      filter_upwards [ae_all_iff.mpr H] with w hw t
      obtain ⟨k,hk⟩ := exists_nat_ge t
      obtain ⟨n,hkn,hh⟩ := hw k
      exact ⟨q n,hk.trans hkn,hh⟩
    have hset : (Set.univ : Set Ω) =ᵐ[P] {w | ∀ t : NNReal, ∃ s ≥ t, |X s w| < a} := by
      filter_upwards [hlate] with w hw
      exact propext (iff_of_true (Set.mem_univ w) hw)
    have hh := lateVisitsProbabilityLeInfiniteOccupationV2 P X hX a b ha hab
    rw [← measure_congr hset, measure_univ] at hh
    exact (not_lt_of_ge hh) hfinite
  have existsFullMarginalOccupationMeasureV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
      ∃ K : Measure ℝ,
        (∀ B : Set ℝ, MeasurableSet B → K B = ∫⁻ t : ℝ in Ici 0, P {w | X t.toNNReal w ∈ B}) ∧
        (∀ a : ℝ, (∫⁻ w, occupationTime X a w ∂P) = K {y | |y| < a}) := by
    let μ := (volume : Measure ℝ).restrict (Ici 0)
    obtain ⟨E,hE,hEa⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let Z (z : ℝ × Ω) := E ((fun t => X t z.2),z.1.toNNReal)
    have hZ : Measurable Z := hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_snd).prodMk
      (measurable_real_toNNReal.comp measurable_fst))
    let K := (μ.prod P).map Z
    have hZX : ∀ᵐ w ∂P, ∀ t : ℝ, Z (t,w) = X t.toNNReal w :=
      hX.2.2.2.2.mono (fun w hw t => hEa _ (fun v => (hw v).1) _)
    refine ⟨K,?_,?_⟩
    · intro B hB
      change (Measure.map Z (μ.prod P)) B = _
      rw [Measure.map_apply hZ hB, Measure.prod_apply (hZ hB)]
      apply lintegral_congr
      intro t
      apply measure_congr
      filter_upwards [hZX] with w hw
      change (Z (t,w) ∈ B) = (X t.toNNReal w ∈ B)
      rw [hw]
    · intro a
      let B := {y : ℝ | |y| < a}
      have hB : MeasurableSet B := measurableSet_lt continuous_abs.measurable measurable_const
      let F := (Z ⁻¹' B).indicator (fun _ => (1:ENNReal))
      have hF : Measurable F := measurable_const.indicator (hZ hB)
      change _ = (Measure.map Z (μ.prod P)) B
      rw [Measure.map_apply hZ hB,← lintegral_indicator_one (hZ hB)]
      change _ = ∫⁻ z, F z ∂(μ.prod P)
      rw [lintegral_prod_symm _ hF.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hZX] with w hw
      unfold occupationTime
      apply lintegral_congr
      intro t
      by_cases h : |X t.toNNReal w| < a
      · have hz : (t,w) ∈ Z ⁻¹' B := by change |Z (t,w)| < a; rwa [hw]
        simp [F,h,hz]
      · have hz : (t,w) ∉ Z ⁻¹' B := by change ¬ |Z (t,w)| < a; rwa [hw]
        simp [F,h,hz]
  have measurableUniversalLateAvoidanceV1
      (q : ℕ → NNReal) (hq : Dense (Set.range q)) (k : NNReal) (r : ℝ) :
      let C : Set (NNReal → ℝ) := {f | ∀ n : ℕ, k ≤ q n → r ≤ |f (q n)|}
      MeasurableSet C ∧ ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        f ∈ C → ∀ t ≥ k, r ≤ |f t| := by
    dsimp only
    constructor
    · have he : {f : NNReal → ℝ | ∀ n : ℕ, k ≤ q n → r ≤ |f (q n)|} =
          ⋂ i : {n : ℕ // k ≤ q n}, {f : NNReal → ℝ | r ≤ |f (q i.val)|} := by
        ext f; simp only [mem_iInter,mem_setOf_eq,Subtype.forall]
      rw [he]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
        (continuous_abs.measurable.comp (measurable_pi_apply (q i.val)))
    · intro f hf hC t ht
      by_contra! h
      obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hf t).abs
        (r - |f t|) (sub_pos.mpr h)
      obtain ⟨v,⟨i,rfl⟩,hv,hv'⟩ := hq.exists_between (lt_add_of_pos_right t (Real.toNNReal_pos.mpr hδ))
      have hd : dist (q i) t < δ := by
        rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hv.le))]
        have hh : (q i : ℝ) < (t:ℝ) + (δ.toNNReal : ℝ) := by exact_mod_cast hv'
        rw [Real.coe_toNNReal _ hδ.le] at hh
        linarith
      have hh := hnear (show q i ∈ Ici t from hv.le) hd
      rw [Real.dist_eq,abs_lt] at hh
      have hgi := hC i (ht.trans hv.le)
      linarith [hh.2]
  have centeredBallFiniteOfTranslatedBallFiniteV1 (K : Measure ℝ) {r : ℝ} (hr : 0 < r)
      (h : ∀ c : ℝ, K {y | |y-c| < r} < ⊤) (b : ℝ) :
      K {y | |y| < b} < ⊤ := by
    let B (c : ℝ) := Metric.ball c r
    obtain ⟨s,hs⟩ := isCompact_Icc (α := ℝ) (a := -b) (b := b) |>.elim_finite_subcover B
      (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self hr⟩)
    have hsub : {y : ℝ | |y| < b} ⊆ Icc (-b) b := by
      intro y hy
      exact ⟨(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩
    calc
      _ ≤ K (⋃ c ∈ s, B c) := measure_mono (hsub.trans hs)
      _ ≤ ∑ c ∈ s, K (B c) := measure_biUnion_finset_le s B
      _ < ⊤ := by
        apply (ENNReal.sum_lt_top).mpr
        intro c _
        have he : B c = {y : ℝ | |y-c| < r} := by ext y; simp only [B,Metric.mem_ball,Real.dist_eq,Set.mem_setOf_eq]
        rw [he]
        exact h c
  classical
  obtain ⟨K,hK,hJ⟩ := existsFullMarginalOccupationMeasureV1 P X hX
  have hmass (a : ℝ) :
      P {w | occupationTime X a w < ⊤} = 1 - P {w | occupationTime X a w = ⊤} := by
    have he : {w | occupationTime X a w < ⊤} = {w | occupationTime X a w = ⊤}ᶜ := by
      ext w
      change occupationTime X a w < ⊤ ↔ occupationTime X a w ≠ ⊤
      exact lt_top_iff_ne_top
    have hz : NullMeasurableSet {w | occupationTime X a w = ⊤} P := (aemeasurableTotalOccupationTimeV2 P X hX a).nullMeasurable (measurableSet_singleton ⊤)
    rw [he,measure_compl₀ hz (measure_ne_top _ _),measure_univ]
  have heq (b : ℝ) (hb : (∫⁻ w, occupationTime X b w ∂P) < ⊤) :
      P {w | occupationTime X b w = ⊤} = 0 := by
    have ha := ae_lt_top' (aemeasurableTotalOccupationTimeV2 P X hX b) hb.ne
    have ht : ∀ᵐ w ∂P, occupationTime X b w ≠ ⊤ := ha.mono (fun _ h => h.ne)
    simpa only [not_not] using ae_iff.mp ht
  have hmean (b : ℝ) (hb : 0 < b) (hf : P {w | occupationTime X b w = ⊤} < 1) :
      ∀ a : ℝ, (∫⁻ w, occupationTime X a w ∂P) < ⊤ := by
    let r := b/4
    have hr : 0 < r := by dsimp [r]; positivity
    let q : ℕ → NNReal := TopologicalSpace.denseSeq NNReal
    have hq : Dense (Set.range q) := TopologicalSpace.denseRange_denseSeq NNReal
    obtain ⟨k,hp⟩ := finiteChanceOccupationImpliesPositiveNoReturnTestV2 P X hX (r+r) b
      (add_pos hr hr) (by dsimp [r];linarith) hf q
    let C := {f : NNReal → ℝ | ∀ n : ℕ, (k:NNReal) ≤ q n → r+r ≤ |f (q n)|}
    obtain ⟨hC,hav⟩ := measurableUniversalLateAvoidanceV1 q hq k (r+r)
    let E := NullMeasurableSpace Omega P
    let Q : Measure E := P.completion
    letI : IsProbabilityMeasure Q := ⟨by change P univ = 1; exact measure_univ⟩
    obtain ⟨Y,F,hAdapt,hYX,hzero,hRC,hDet⟩ := completedLawsGiveDeterministicRestartV2 P X hX
    let p := Q {w | (fun u => Y u w) ∈ C}
    have hp' : 0 < p := by
      have he : p = P {w | (fun u => X u w) ∈ C} := by
        change Q {w | (fun u => Y u w) ∈ C} = Q {w | (fun u => X u w) ∈ C}
        apply measure_congr
        filter_upwards [hYX] with w hw
        change ((fun u => Y u w) ∈ C) = ((fun u => X u w) ∈ C)
        exact congrArg (fun g => g ∈ C) (funext fun u => hw u)
      rwa [he]
    have hball (c : ℝ) : K {y | |y-c| < r} < ⊤ := by
      have hB : MeasurableSet {y : ℝ | |y-c| < r} := measurableSet_lt
        (continuous_abs.measurable.comp (measurable_id.sub_const c)) measurable_const
      rw [hK _ hB]
      have hR := uniformIntervalOccupationFromLastExitRestartV2 Q F Y hAdapt hRC hDet k r C hC hav c
      have hm (s : ℝ) : Q {w | |Y s.toNNReal w-c| < r} = P {w | |X s.toNNReal w-c| < r} := by
        change Q {w | |Y s.toNNReal w-c| < r} = Q {w | |X s.toNNReal w-c| < r}
        apply measure_congr
        filter_upwards [hYX] with w hw
        change (|Y s.toNNReal w-c| < r) = (|X s.toNNReal w-c| < r)
        rw [hw _]
      simp_rw [hm] at hR
      change p * _ ≤ _ at hR
      by_contra! htop
      change ⊤ ≤ (∫⁻ t : ℝ in Ici 0, P {w | |X t.toNNReal w-c| < r}) at htop
      rw [top_unique htop,ENNReal.mul_top hp'.ne'] at hR
      exact ENNReal.ofReal_ne_top (top_unique hR)
    intro a
    rw [hJ]
    exact centeredBallFiniteOfTranslatedBallFiniteV1 K hr hball a
  dsimp only
  constructor
  · constructor
    · intro h
      have ht := h 1 zero_lt_one
      have hlt : P {w | occupationTime X 1 w = ⊤} < 1 := by
        by_contra! hge
        have hle : P {w | occupationTime X 1 w = ⊤} ≤ 1 := prob_le_one
        rw [hmass,le_antisymm hle hge,tsub_self] at ht
        exact zero_ne_one ht
      exact ⟨1,zero_lt_one,hmean 1 zero_lt_one hlt 1⟩
    · rintro ⟨b,hb,hf⟩ a ha
      have hlt : P {w | occupationTime X b w = ⊤} < 1 := by rw [heq b hf];exact zero_lt_one
      rw [hmass,heq a (hmean b hb hlt a),tsub_zero]
  · constructor
    · rintro h ⟨a,ha,hf⟩
      exact zero_ne_one ((heq a hf).symm.trans (h a ha))
    · intro h a ha
      apply le_antisymm prob_le_one
      by_contra! hlt
      exact h ⟨a,ha,hmean a ha hlt a⟩
