-- Prove2me | solution 1 for realSourceOriginAndNonzeroSamplesYieldArbitrarilySmallHighDiscountedHitsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:56:17.278739+00:00
-- url     : https://prove2.me/submissions/826940ac-af07-46e8-8b95-658268d8c3e3

import Theorems.hex_61.hex_55.Thm_expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
import Mathlib
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (s : ℕ → NNReal) (hs : ∀ n, 0 < s n) (hsL : Tendsto s atTop (𝓝 0))
    (hs0 : ∀ n, ∀ᵐ w ∂P, X (s n) w ≠ 0)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : NNReal),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t:NNReal):ℝ))) else 0 ∂P)
    (h0 : 0 < (H 0).toReal) :
    ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, x ≠ 0 ∧ |x| < ε ∧ 3*(H 0).toReal/4 ≤ (H x).toReal := by
  have delayedTranslatedOpenSetHasJointVersionV1
      {Ω : Type} [MeasurableSpace Ω] (X : NNReal → Ω → ℝ)
      (hm : ∀ t, Measurable (X t)) (d : NNReal) (O : Set ℝ) (hO : IsOpen O) :
      ∃ E : ℝ × Ω → WithTop NNReal, Measurable E ∧
        ∀ (x : ℝ) (w : Ω),
          (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) →
          E (x,w) = sInf {u : WithTop NNReal | ∃ t : NNReal,
            d ≤ t ∧ X t w - x ∈ O ∧ u = (t : WithTop NNReal)} := by
    classical
    let Q (q : ℚ) (z : ℝ × Ω) : WithTop NNReal :=
      if d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal z.2 - z.1 ∈ O then
        ((q:ℝ).toNNReal : WithTop NNReal) else ⊤
    have hQ (q : ℚ) : Measurable (Q q) := by
      by_cases hq : d ≤ (q:ℝ).toNNReal
      · simp only [Q,hq,true_and]
        have h : MeasurableSet {z : ℝ × Ω | X (q:ℝ).toNNReal z.2 - z.1 ∈ O} := by
          exact hO.measurableSet.preimage (((hm _).comp measurable_snd).sub measurable_fst)
        exact Measurable.ite h measurable_const measurable_const
      · simp only [Q,hq,false_and,if_false]
        exact measurable_const
    refine ⟨fun z => ⨅ q, Q q z,Measurable.iInf hQ,?_⟩
    intro x w hw
    let T : WithTop NNReal := ⨅ q, Q q (x,w)
    change T = sInf _
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      by_contra! hbad
      have hB : ∃ b : NNReal, t < b ∧ (b : WithTop NNReal) < T := by
        by_cases he : T = ⊤
        · exact ⟨t+1, by simp, by rw [he]; exact WithTop.coe_lt_top _⟩
        · lift T to NNReal using he with z hz
          obtain ⟨b,htb,hbz⟩ := exists_between (WithTop.coe_lt_coe.mp hbad)
          exact ⟨b,htb,WithTop.coe_lt_coe.mpr hbz⟩
      obtain ⟨b,htb,hbT⟩ := hB
      have hGood : ∀ᶠ u in nhdsWithin t (Ici t), X u w - x ∈ O :=
        ((hw t).sub continuousWithinAt_const).tendsto (hO.mem_nhds htx)
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hGood
      have htbr : (t : ℝ) < (b : ℝ) := by exact_mod_cast htb
      have hmid : (t : ℝ) < min ((t : ℝ) + δ) (b : ℝ) :=
        lt_min (by linarith) htbr
      obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn hmid
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hqt
      let u := Real.toNNReal (q : ℝ)
      have hu : (u : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos.le
      have hut : t < u := by exact_mod_cast (show (t : ℝ) < (u : ℝ) by rw [hu]; exact hqt)
      have hdist : dist u t < δ := by
        rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith [min_le_left ((t : ℝ)+δ) (b : ℝ)]
      have hux : X u w - x ∈ O := hBall ⟨hdist,hut.le⟩
      have hub : u < b := by
        exact_mod_cast (show (u : ℝ) < (b : ℝ) by rw [hu]; exact hqb.trans_le (min_le_right _ _))
      have hle : T ≤ (u : WithTop NNReal) := by
        calc
          T ≤ Q q (x,w) := iInf_le _ _
          _ = (u : WithTop NNReal) := by
            change (if d ≤ u ∧ X u w - x ∈ O then (u : WithTop NNReal) else ⊤) = _
            rw [if_pos ⟨ht.trans hut.le,hux⟩]
      exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hub).trans hbT)
    · apply le_iInf
      intro q
      by_cases hq : d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal w - x ∈ O
      · simp only [Q,hq,if_true]
        apply sInf_le
        exact ⟨_,hq.1,hq.2,rfl⟩
      · simp only [Q,hq,if_false]
        exact le_top

  have translatedThickeningMembershipV1 (K : Set ℝ) (x z d : ℝ) :
      z ∈ Metric.thickening d {y | y - x ∈ K} ↔ z - x ∈ Metric.thickening d K := by
    rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y-x,hy,by rwa [Real.dist_eq,show z-x-(y-x)=z-y by ring,← Real.dist_eq]⟩
    · rintro ⟨y,hy,hd⟩
      refine ⟨y+x,?_,?_⟩
      · change y+x-x ∈ K
        simpa using hy
      · rwa [Real.dist_eq,show z-(y+x)=z-x-y by ring,← Real.dist_eq]

  have universalRawPathPositivePointCandidateV1 :
      ∃ T : ℝ × (NNReal → ℝ) → WithTop NNReal, Measurable T ∧
        (∀ (x : ℝ) (f : NNReal → ℝ),
          (∀ t, ContinuousWithinAt f (Ici t) t) →
          ∀ t : NNReal, 0 < t → f t = x → T (x,f) ≤ (t : WithTop NNReal)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
          (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
          (X : NNReal → Ω → ℝ)
          (hX : IsLevyProcess X P)
          (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
          (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
          (x : ℝ), ∀ᵐ w ∂P, T (x,fun u => X u w) = Kyprianou.Ch03.firstHittingTime X {x} w := by
    let A := NNReal → ℝ
    let U (t : NNReal) (f : A) := f t
    have hU : ∀ t, Measurable (U t) := fun t => measurable_pi_apply t
    have hJE := fun m n : ℕ => delayedTranslatedOpenSetHasJointVersionV1 U hU
      (1/((m:NNReal)+1)) (Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ)) Metric.isOpen_thickening
    choose E hE hE' using hJE
    let T (xf : ℝ × A) : WithTop NNReal := ⨅ m, ⨆ n, E m n xf
    have hT : Measurable T := Measurable.iInf (fun m => Measurable.iSup (hE m))
    refine ⟨T,hT,?_,?_⟩
    · intro x f hf t ht hfx
      obtain ⟨n,hn⟩ := exists_nat_gt ((t:ℝ)⁻¹)
      have ht' : 0 < (t:ℝ) := ht
      have hDelay : 1 / ((n:NNReal)+1) ≤ t := by
        have hn' : (t:ℝ)⁻¹ < (n:ℝ)+1 := by linarith
        have hle : (((n:ℝ)+1))⁻¹ ≤ (t:ℝ) := (inv_lt_comm₀ (by positivity) ht').mpr hn' |>.le
        exact_mod_cast (by simpa only [one_div] using hle : (1:ℝ)/((n:ℝ)+1) ≤ (t:ℝ))
      unfold T
      refine (iInf_le _ n).trans (iSup_le ?_)
      intro k
      rw [hE' n k x f hf]
      apply sInf_le
      refine ⟨t,hDelay,?_,rfl⟩
      change f t-x ∈ Metric.thickening (1/((k:ℝ)+1)) ({0}:Set ℝ)
      rw [hfx,sub_self,Metric.thickening_singleton]
      exact Metric.mem_ball_self (by positivity)
    · intro Ω inst P instP instQ F X hX hF hFC hr x
      have ha := Kyprianou.Ch03.closedHitDelayedApproxAEEqV1 P F X hX hF {x}
        isClosed_singleton (fun j n => Kyprianou.Ch03.delayedOpenHitStoppingV1 P F X hX hF hFC
          (1 / ((j:NNReal)+1)) _ Metric.isOpen_thickening)
      filter_upwards [hr,ha] with w hw htime
      have heT : T (x,fun u => X u w) = Kyprianou.Ch03.firstHittingTime X {x} w := by
        rw [htime]
        unfold T
        congr with j
        congr with n
        rw [hE' j n x (fun u => X u w) hw]
        congr 1
        apply Set.ext
        intro s
        have he (z : ℝ) : z-x ∈ Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ) ↔
            z ∈ Metric.thickening (1/((n:ℝ)+1)) {x} := by
          rw [← translatedThickeningMembershipV1 _ x z _]
          have he' : {u : ℝ | u-x ∈ ({0}:Set ℝ)} = {x} := by
            apply Set.ext
            intro u
            change u-x = 0 ↔ u = x
            exact sub_eq_zero
          rw [he']
        constructor
        · rintro ⟨t,ht,hz',rfl⟩
          exact ⟨t,⟨ht,(he _).mp hz'⟩,rfl⟩
        · rintro ⟨t,⟨ht,hz'⟩,rfl⟩
          exact ⟨t,ht,(he _).mpr hz',rfl⟩
      exact heT

  have extendedFirstPointHittingDiscountEqualsSupremumOfPositiveContactDiscountsV1
      {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (z : ℝ) :
      let t := Kyprianou.Ch03.firstHittingTime X {z} w
      (if t = ⊤ then (0:ℝ≥0∞) else ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))) =
        ⨆ u : Ioi (0:NNReal), if X u w = z then
          ENNReal.ofReal (Real.exp (-((u:NNReal):ℝ))) else 0 := by
    classical
    let S := {t : NNReal | 0 < t ∧ X t w = z}
    let g (t : NNReal) := ENNReal.ofReal (Real.exp (-(t:ℝ)))
    let V := ⨆ u : Ioi (0:NNReal), if X u w = z then g u else 0
    let A := Kyprianou.Ch03.firstHittingTime X {z} w
    have hA : A = sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) := rfl
    change (if A = ⊤ then 0 else g (A.untopD 0)) = V
    by_cases hS : S.Nonempty
    · have hb : BddBelow S := ⟨0,fun _ _ => zero_le⟩
      rw [hA,← WithTop.coe_sInf' hS hb,if_neg WithTop.coe_ne_top,WithTop.untopD_coe]
      apply le_antisymm
      · have hG : Continuous g :=
          ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
        change g (sInf S) ∈ Iic V
        rw [← (isClosed_Iic : IsClosed (Iic V)).closure_eq]
        apply (hG.continuousWithinAt (s := S)).mem_closure (csInf_mem_closure hS hb)
        intro u hu
        change g u ≤ V
        have h' : (if X u w = z then g u else 0) ≤ V :=
          iSup_le_iff.mp (show V ≤ V from le_rfl) ⟨u,hu.1⟩
        simpa only [if_pos hu.2] using h'
      · apply iSup_le
        intro u
        by_cases hu : X u w = z
        · rw [if_pos hu]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          apply neg_le_neg
          exact_mod_cast (csInf_le hb (show (u:NNReal) ∈ S from ⟨u.property,hu⟩))
        · rw [if_neg hu]
          exact bot_le
    · have hE : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      rw [hA,hE,image_empty,sInf_empty,if_pos rfl]
      apply le_antisymm bot_le
      apply iSup_le
      intro u
      by_cases hu : X u w = z
      · exact (hS ⟨u,⟨u.property,hu⟩⟩).elim
      · rw [if_neg hu]
        exact le_rfl

  have extendedNonnegativeRateOneDiscountContinuousV1 :
      Continuous (fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal) : ℝ)))) := by
    classical
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    let g (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
    have hg : Continuous g := by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
    have hk (s : WithTop NNReal) (hs : s ≠ ⊤) : k s = g (s.untopD 0) := if_neg hs
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto k (𝓝 t) (𝓝 (k t))
    by_cases ht : t = ⊤
    · subst t
      rw [show k ⊤ = 0 from if_pos rfl]
      apply tendsto_order.mpr
      constructor
      · intro y hy
        exact (not_lt_zero hy).elim
      · intro y hy
        have hReal : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
          change Tendsto (ENNReal.ofReal ∘ fun x : ℝ => Real.exp (-x)) atTop (𝓝 0)
          simpa only [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
        obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp hReal).2 y hy)
        let c : NNReal := b.toNNReal
        filter_upwards [((WithTop.tendsto_nhds_top_iff (fun z : WithTop NNReal => z)).mp
          (tendsto_id (x := 𝓝 (⊤ : WithTop NNReal)))) c] with s hs
        by_cases htop : s = ⊤
        · simpa only [k,if_pos htop] using hy
        · rw [hk _ htop]
          obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
          have hc : c < u := WithTop.coe_lt_coe.mp (hu ▸ hs)
          have hcu : (c:ℝ) < (u:ℝ) := hc
          rw [← hu,WithTop.untopD_coe]
          exact hb _ ((Real.le_coe_toNNReal b).trans hcu.le)
    · rw [hk _ ht]
      have he : ∀ᶠ s in 𝓝 t, s ∈ ({⊤} : Set (WithTop NNReal))ᶜ :=
        isClosed_singleton.isOpen_compl.mem_nhds (by exact ht)
      have hl : Tendsto (g ∘ WithTop.untopD (0:NNReal)) (𝓝 t) (𝓝 (g (t.untopD 0))) :=
        (hg.tendsto (t.untopD 0)).comp (WithTop.tendsto_untopD (0:NNReal) ht)
      exact hl.congr' (he.mono (fun s hs => (hk _ hs).symm))

  have smallNonzeroSamplesWithHighLimInfMeanForceHighValuesNearZeroV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
      (h0 : ∀ n, ∀ᵐ w ∂P, X n w ≠ 0)
      (hL : ∀ᵐ w ∂P, Tendsto (fun n => X n w) atTop (𝓝 0))
      (H : ℝ → ℝ≥0∞) (hH1 : ∀ x, H x ≤ 1)
      (d : ℝ≥0∞) (hd : d < H 0)
      (hMean : H 0 ≤ Filter.liminf (fun n => ∫⁻ w, H (X n w) ∂P) atTop) :
      ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, x ≠ 0 ∧ |x| < ε ∧ d ≤ H x := by
    classical
    intro ε hε
    by_contra! hn
    let V := Ioo (-ε) ε
    let G (n : ℕ) (w : Ω) : ℝ≥0∞ := (X n ⁻¹' Vᶜ).indicator (fun _ => 1) w
    have hGm (n : ℕ) : Measurable (G n) :=
      measurable_const.indicator ((isOpen_Ioo : IsOpen V).measurableSet.compl.preimage (hX n))
    have hG1 (n : ℕ) (w : Ω) : G n w ≤ 1 := by
      change (X n ⁻¹' Vᶜ).indicator (fun _ => (1:ℝ≥0∞)) w ≤ 1
      by_cases hw : w ∈ X n ⁻¹' Vᶜ
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw]
        exact bot_le
    have hLim : Tendsto (fun n => ∫⁻ w, G n w ∂P) atTop (𝓝 0) := by
      rw [← lintegral_zero]
      apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1)
      · exact Eventually.of_forall hGm
      · exact Eventually.of_forall (fun n => Eventually.of_forall (hG1 n))
      · simp
      · filter_upwards [hL] with w hw
        have hv : ∀ᶠ n in atTop, X n w ∈ V :=
          hw (isOpen_Ioo.mem_nhds ⟨by linarith,hε⟩)
        refine tendsto_const_nhds.congr' (hv.mono (fun n hvn => ?_))
        have h' : w ∉ X n ⁻¹' Vᶜ := fun h => h hvn
        exact (indicator_of_notMem h' (fun _ => (1:ℝ≥0∞))).symm
    have hmean (n : ℕ) : (∫⁻ w, H (X n w) ∂P) ≤ d + ∫⁻ w, G n w ∂P := by
      calc
        _ ≤ ∫⁻ w, d + G n w ∂P := by
          apply lintegral_mono_ae
          filter_upwards [h0 n] with w hw
          by_cases hV : X n w ∈ V
          · have hvn : |X n w| < ε := abs_lt.mpr hV
            have hn' : H (X n w) < d := hn _ hw hvn
            exact hn'.le.trans le_self_add
          · have hv' : w ∈ X n ⁻¹' Vᶜ := hV
            rw [show G n w = 1 from indicator_of_mem hv' _]
            exact (hH1 _).trans le_add_self
        _ = _ := by rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    obtain ⟨e,hde,he⟩ := exists_between hd
    have ht : Tendsto (fun n => d + ∫⁻ w, G n w ∂P) atTop (𝓝 d) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := d)).add hLim
    have he' := (tendsto_order.mp ht).2 e hde
    have hbound : (Filter.liminf (fun n => ∫⁻ w, H (X n w) ∂P) atTop) ≤ e :=
      liminf_le_of_frequently_le' ((he'.mono (fun n h => (hmean n).trans h.le)).frequently)
    exact (not_le_of_gt he) (hMean.trans hbound)
  classical
  let Y (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨F,hF,hFC,_⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  have he := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  have hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2,he] with w hp hw t
    rw [show (fun u => Y u w) = (fun u => X u w) from funext hw]
    exact (hp t).1
  let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))
  let K (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
  have hk : Measurable k := extendedNonnegativeRateOneDiscountContinuousV1.measurable
  have hkCo (t : NNReal) : k (t:WithTop NNReal) = K t := by
    simp only [k,K,if_neg WithTop.coe_ne_top,WithTop.untopD_coe]
  have kAnti : Antitone k := by
    intro s t ht
    by_cases ht' : t=⊤
    · simp [k,ht']
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top ht' ht)
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ht'
      rw [← hu,← hv] at ht ⊢
      rw [hkCo,hkCo]
      have huv : u ≤ v := WithTop.coe_le_coe.mp ht
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (neg_le_neg (by exact_mod_cast huv)))
  have hK (t : NNReal) : K t ≤ 1 := by
    simpa only [K,ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))
  have hH1 (z : ℝ) : H z ≤ 1 := by
    rw [hH]
    refine (lintegral_mono (g := fun _ => 1) (fun w => ?_)).trans_eq (by simp)
    apply iSup_le
    intro t
    split
    · exact hK t
    · exact bot_le
  obtain ⟨T,hT,hDom,hEq⟩ := universalRawPathPositivePointCandidateV1
  let V (w : Ω) (t : NNReal) := X t w
  have hV : Measurable V := measurable_pi_lambda _ hX.1
  let ν := P.map V
  have hPay (z : ℝ) : (∫⁻ f, k (T (z,f)) ∂ν) = H z := by
    have hm : Measurable (fun f => k (T (z,f))) := hk.comp (hT.comp
      (measurable_const.prodMk measurable_id))
    rw [show ν = P.map V from rfl,lintegral_map hm hV,hH]
    apply lintegral_congr_ae
    filter_upwards [he,hEq P F Y hY hF hFC hr z] with w hw htw
    change k (T (z,V w)) = ⨆ t : Ioi (0:NNReal), if X t w=z then K t else 0
    rw [show V w = (fun u => Y u w) from (funext hw).symm,htw]
    have H := extendedFirstPointHittingDiscountEqualsSupremumOfPositiveContactDiscountsV1 Y w z
    change k (Kyprianou.Ch03.firstHittingTime Y {z} w) =
      ⨆ t : Ioi (0:NNReal), if Y t w=z then K t else 0 at H
    have he' : (fun t : Ioi (0:NNReal) => if Y t w=z then K t else 0) =
        (fun t : Ioi (0:NNReal) => if X t w=z then K t else 0) := by
      funext t
      have ee : Y (t:NNReal) w = X (t:NNReal) w := hw t
      rw [ee]
    rwa [show (⨆ t : Ioi (0:NNReal), if Y t w=z then K t else 0) =
      (⨆ t : Ioi (0:NNReal), if X t w=z then K t else 0) from congrArg iSup he'] at H
  let Z (s : NNReal) (w : Ω) (t : NNReal) := X (s+t) w-X s w
  have hZ (s : NNReal) : Measurable (Z s) :=
    measurable_pi_lambda _ (fun u => (hX.1 _).sub (hX.1 _))
  have hLaw (s : NNReal) : P.map (fun w => (X s w,Z s w)) = (P.map (X s)).prod ν := by
    apply Measure.ext_prod
    intro A B hA hB
    have hRaw : Measurable[PerfCorrMSQ.natFiltr X s] (X s) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le s le_rfl le_rfl)
    have h := Kyprianou.Ch06.Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX s
      (X s ⁻¹' A) (hRaw hA)
    change (P.restrict (X s ⁻¹' A)).map (Z s) = P (X s ⁻¹' A) • ν at h
    have h' := congrArg (fun ρ : Measure (NNReal → ℝ) => ρ B) h
    rw [Measure.map_apply (hZ s) hB,Measure.restrict_apply (hZ s hB),Measure.smul_apply,smul_eq_mul] at h'
    have he' : (fun w => (X s w,Z s w)) ⁻¹' A ×ˢ B = Z s ⁻¹' B ∩ X s ⁻¹' A := by
      apply Set.ext
      intro w
      exact and_comm
    rw [Measure.map_apply ((hX.1 s).prodMk (hZ s)) (hA.prod hB),he',h',Measure.prod_prod,
      Measure.map_apply (hX.1 s) hA]
  let G (n : ℕ) (w : Ω) := k (T (-X (s n) w,Z (s n) w))
  let J (p : ℝ × (NNReal → ℝ)) := k (T (-p.1,p.2))
  have hJ : Measurable J := hk.comp (hT.comp (measurable_fst.neg.prodMk measurable_snd))
  have hGm (n : ℕ) : Measurable (G n) :=
    hJ.comp ((hX.1 (s n)).prodMk (hZ (s n)))
  have hMeans (n : ℕ) : (∫⁻ w, G n w ∂P) = ∫⁻ w, H (-X (s n) w) ∂P := by
    let μ := P.map (X (s n))
    have hm : Measurable (fun z : ℝ => ∫⁻ f, J (z,f) ∂ν) := Measurable.lintegral_prod_right hJ
    change (∫⁻ w, J (X (s n) w,Z (s n) w) ∂P) = _
    rw [← lintegral_map hJ ((hX.1 (s n)).prodMk (hZ (s n))),hLaw (s n),
      lintegral_prod _ hJ.aemeasurable,lintegral_map hm (hX.1 (s n))]
    exact lintegral_congr (fun w => hPay (-X (s n) w))
  have hFat : H 0 ≤ liminf (fun n => ∫⁻ w, H (-X (s n) w) ∂P) atTop := by
    have hc : ∀ᵐ w ∂P, (⨆ t : Ioi (0:NNReal), if X t w = 0 then K t else 0) ≤
        liminf (fun n => G n w) atTop := by
      filter_upwards [hX.2.2.2.2] with w hw
      apply iSup_le
      intro t
      by_cases ht : X t w = 0
      · rw [if_pos ht]
        apply le_liminf_of_le (by isBoundedDefault)
        filter_upwards [(tendsto_order.mp hsL).2 t t.property] with n hn
        let d := (t:NNReal)-s n
        have hd : 0 < d := tsub_pos_of_lt hn
        have he : s n + d = (t:NNReal) := add_tsub_cancel_of_le hn.le
        have hdt : d ≤ (t:NNReal) := tsub_le_self
        have hrc : ∀ u, ContinuousWithinAt (Z (s n) w) (Ici u) u := by
          intro u
          have hmap : MapsTo (fun v : NNReal => s n+v) (Ici u) (Ici (s n+u)) := by
            intro v hv; change u ≤ v at hv
            change s n+u ≤ s n+v
            exact add_le_add_right hv _
          exact (((hw (s n+u)).1).comp ((continuous_const.add continuous_id).continuousWithinAt) hmap).sub
            continuousWithinAt_const
        have hcontact : Z (s n) w d = -X (s n) w := by dsimp [Z]; rw [he,ht,zero_sub]
        have htime := hDom (-X (s n) w) (Z (s n) w) hrc d hd hcontact
        change K t ≤ k (T (-X (s n) w,Z (s n) w))
        rw [← hkCo]
        exact kAnti (htime.trans (WithTop.coe_le_coe.mpr hdt))
      · rw [if_neg ht]; exact bot_le
    rw [hH]
    exact (lintegral_mono_ae hc).trans (by simpa only [hMeans] using lintegral_liminf_le (μ := P) (u := atTop) hGm)
  have hsX : ∀ᵐ w ∂P, Tendsto (fun n => -X (s n) w) atTop (𝓝 0) := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hw
    have hs' : Tendsto s atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hsL,Eventually.of_forall (fun _ => mem_Ici.mpr zero_le)⟩
    simpa only [hz,neg_zero,Function.comp_def] using (((hw 0).1.tendsto.comp hs').neg)
  let d := ENNReal.ofReal (3*(H 0).toReal/4)
  have hn : ∀ z, H z ≠ ⊤ := fun z => ((hH1 z).trans_lt ENNReal.one_lt_top).ne
  have hd : d < H 0 := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hn 0)]
    simp only [d,ENNReal.toReal_ofReal (by positivity : 0 ≤ 3*(H 0).toReal/4)]
    linarith
  intro ε hε
  obtain ⟨x,hx,hrx,hdx⟩ := smallNonzeroSamplesWithHighLimInfMeanForceHighValuesNearZeroV1 P
    (fun n w => -X (s n) w) (fun n => (hX.1 (s n)).neg)
    (fun n => (hs0 n).mono (fun w hw => neg_ne_zero.mpr hw))
    hsX H hH1 d hd hFat ε hε
  refine ⟨x,hx,hrx,?_⟩
  have hh := ENNReal.toReal_mono (hn x) hdx
  simpa only [d,ENNReal.toReal_ofReal (by positivity : 0 ≤ 3*(H 0).toReal/4)] using hh
