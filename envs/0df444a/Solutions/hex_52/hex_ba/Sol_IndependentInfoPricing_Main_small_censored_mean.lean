-- Prove2me | solution 1 for IndependentInfoPricing.Main.small_censored_mean
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:54.559965+00:00
-- url     : https://prove2.me/submissions/81c5641a-e003-4e7f-bc9d-18c0281a9fdf

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main

variable {ι : Type} [Fintype ι]

private def payoff (b : Bool) (v : Values ι) (e : Values ι × ℝ) : ℝ :=
  (if b then binaryValue v e.1 else dot v e.1) - e.2

private def prefers (b : Bool) (v : Values ι) (e d : Values ι × ℝ) : Prop :=
  payoff b v e ≤ payoff b v d ∧ (payoff b v e = payoff b v d → e.2 ≤ d.2)

private lemma prefers_trans {b : Bool} {v : Values ι} {e d w : Values ι × ℝ}
    (h : prefers b v e d) (k : prefers b v d w) : prefers b v e w := by
  refine ⟨h.1.trans k.1, fun he => ?_⟩
  exact (h.2 (by linarith [h.1, k.1])).trans (k.2 (by linarith [h.1, k.1]))

private lemma measurable_payoff (b : Bool) (f : Values ι → Values ι × ℝ) (hf : Measurable f) :
    Measurable (fun v => payoff b v (f v)) := by
  cases b <;> simp only [payoff, Bool.false_eq_true, ↓reduceIte, binaryValue, dot] <;> fun_prop

private lemma select_best (b : Bool) (M : Menu ι) (hm : M.Nonempty) :
    ∃ d : Values ι → Values ι × ℝ, Measurable d ∧
      ∀ v, d v ∈ M ∧ ∀ e ∈ M, prefers b v e (d v) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at hm
  | @insert x M hx ih =>
    by_cases hn : M.Nonempty
    · obtain ⟨d, hd, hmax⟩ := ih hn
      let c (v : Values ι) := if prefers b v (d v) x then x else d v
      have hc : Measurable c := by
        have ha := measurable_payoff b d hd
        have hb := measurable_payoff b (fun _ => x) measurable_const
        exact Measurable.ite ((measurableSet_le ha hb).inter
          ((measurableSet_eq_fun ha hb).imp (measurableSet_le hd.snd measurable_const)))
          measurable_const hd
      refine ⟨c, hc, fun v => ?_⟩
      have hxx (e : Values ι × ℝ) : prefers b v e e := ⟨le_rfl, fun _ => le_rfl⟩
      unfold c
      split_ifs with h
      · refine ⟨Finset.mem_insert_self _ _, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · exact hxx _
        exact prefers_trans ((hmax v).2 e h') h
      · refine ⟨Finset.mem_insert_of_mem (hmax v).1, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | h'
        · constructor
          · exact le_of_not_gt fun hlt => h ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
          · exact fun heq => le_of_not_gt fun hlt => h ⟨heq.ge, fun _ => hlt.le⟩
        exact (hmax v).2 e h'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => x, measurable_const, fun v => ⟨Finset.mem_singleton_self _,
        fun e he => by rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl, fun _ => le_rfl⟩⟩⟩

private lemma best_spec {M : Menu ι} {v : Values ι} {b : Bool} {d : Values ι × ℝ}
    (hd : d ∈ M) (h : ∀ e ∈ M, prefers b v e d) :
    menuValue b M v = payoff b v d ∧ menuPayment b M v = d.2 := by
  have hv : menuValue b M v = payoff b v d := by
    refine IsGreatest.csSup_eq ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (h e he).1
  refine ⟨hv, IsGreatest.csSup_eq ⟨⟨d, hd, rfl, hv.symm⟩, ?_⟩⟩
  rintro _ ⟨e, he, rfl, heq⟩
  exact (h e he).2 (heq.trans hv)

private lemma winner (b : Bool) {M : Menu ι} (hm : M.Nonempty) (v : Values ι) :
    ∃ e ∈ M, payoff b v e = menuValue b M v ∧ e.2 = menuPayment b M v ∧
      ∀ d ∈ M, prefers b v d e := by
  obtain ⟨d, _, h⟩ := select_best b M hm
  obtain ⟨he, hb⟩ := h v
  obtain ⟨hv, hp⟩ := best_spec he hb
  exact ⟨d v, he, hv.symm, hp.symm, hb⟩

private lemma valid_activation {p : Values ι} (hp : ∀ i, 0 ≤ p i) : ValidMenu (activation p) := by
  classical
  refine ⟨by simp [HasFree, activation], ?_⟩
  intro e he
  rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨T,_,rfl⟩ | rfl | rfl
  · exact ⟨Finset.sum_nonneg fun i _ => hp i, fun i => by by_cases hi : i ∈ T <;> simp [hi]⟩
  · simp
  · simp

private lemma deact_free (p : Values ι) : HasFree (deactivation p) := by
  classical
  simp [HasFree, deactivation]

private lemma rev_entry (p : Values ι) (e : Values ι × ℝ) :
    e ∈ activation p ↔ (1 - e.1, e.2) ∈ deactivation p := by
  classical
  have rev (T : Finset ι) : 1 - (fun i => if i ∈ T then (1:ℝ) else 0) =
      (fun i => if i ∈ (Finset.univ \ T) then (1:ℝ) else 0) := by
    funext i
    by_cases h : i ∈ T <;> simp [h]
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  constructor
  · intro he
    rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with ⟨T,_,rfl⟩ | rfl | rfl
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
        (Finset.subset_univ _), ?_⟩)
      simp only [rev, ← Finset.compl_eq_univ_sdiff, compl_compl]
    · simpa using (deact_free p).2
    · simpa using (deact_free p).1
  · have back (z : Values ι × ℝ) (hz : z ∈ deactivation p) : (1-z.1,z.2) ∈ activation p := by
      rw [deactivation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨T,_,rfl⟩ | rfl | rfl
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Finset.univ \ T, Finset.mem_powerset.mpr
          (Finset.subset_univ _), ?_⟩)
        simp only [rev]
      · simpa using hf.2
      · simpa using hf.1
    intro he
    simpa using back _ he

private lemma dot_rev (v x : Values ι) : dot v (1-x) = (∑ i, v i) + dot (-v) x := by
  rw [dot, dot, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

private lemma deact_payment (p v : Values ι) :
    menuPayment false (activation p) (-v) = menuPayment false (deactivation p) v := by
  classical
  have hf : HasFree (activation p) := by simp [HasFree, activation]
  obtain ⟨x,hx,_,px,hmax⟩ := winner false ⟨_, hf.1⟩ (-v)
  have hx' := (rev_entry p x).mp hx
  have hh (e : Values ι × ℝ) (he : e ∈ deactivation p) : prefers false v e (1-x.1,x.2) := by
    have he' : (1-e.1,e.2) ∈ activation p := (rev_entry p _).mpr (by simpa using he)
    have hy := hmax _ he'
    have h1 := dot_rev v (1-e.1)
    rw [sub_sub_cancel] at h1
    simp only [prefers, payoff, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    rw [dot_rev v x.1]
    exact ⟨by linarith [hy.1], fun eh => hy.2 (by linarith)⟩
  exact px.symm.trans (best_spec hx' hh).2.symm

private lemma menu_meas (b : Bool) {M : Menu ι} (hm : M.Nonempty) : Measurable (menuPayment b M) := by
  obtain ⟨d, hd, h⟩ := select_best b M hm
  have he : menuPayment b M = fun v => (d v).2 := funext fun v => (best_spec (h v).1 (h v).2).2
  rw [he]; exact hd.snd

private lemma branch_finite {D : Measure ℝ} [IsProbabilityMeasure D] (h : FiniteMonopolyPrice D) :
    scalarRevenue D ≠ ∞ := by
  obtain ⟨p,_,he⟩ := h
  rw [he]; finiteness

private lemma probability_cond {D : Measure ℝ} [IsProbabilityMeasure D] {L : Set ℝ} (hl : D L ≠ 0) :
    IsProbabilityMeasure (conditionalLaw D L) := by
  constructor
  rw [conditionalLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hl (measure_ne_top D L)]

private lemma cond_scale (D : Measure ℝ) [IsProbabilityMeasure D] (A : Set ℝ) :
    D A • conditionalLaw D A = D.restrict A := by
  rw [conditionalLaw, smul_smul]
  by_cases h : D A = 0
  · rw [h,zero_mul,zero_smul,Measure.restrict_eq_zero.mpr h]
  rw [ENNReal.mul_inv_cancel h (measure_ne_top D A), one_smul]

private def post (p : ℝ) (x : ℝ) := (Set.Ici p).indicator (fun _ => ENNReal.ofReal p) x

private lemma post_meas (p : ℝ) : Measurable (post p) := measurable_const.indicator measurableSet_Ici

private lemma single_finite (D : Measure ℝ) [IsProbabilityMeasure D]
    (h : D (Set.Ioi 0) ≠ 0 → FiniteMonopolyPrice (positiveBranch D)) : scalarRevenue D ≠ ∞ := by
  have hpos : scalarRevenue (positiveBranch D) ≠ ∞ := by
    by_cases h' : D (Set.Ioi 0) = 0
    · simp [positiveBranch,conditionalLaw,Measure.restrict_eq_zero.mpr h',scalarRevenue]
    have : IsProbabilityMeasure (positiveBranch D) := probability_cond h'
    exact branch_finite (h h')
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top D (Set.Ioi 0)) hpos) ?_
  refine iSup_le fun p => iSup_le fun hp => ?_
  rcases hp.eq_or_lt with he | hlt
  · subst p; simp
  have he : D (Set.Ici p) = D (Set.Ioi 0) * positiveBranch D (Set.Ici p) := by
    change _ = (D (Set.Ioi 0) • conditionalLaw D (Set.Ioi 0)) (Set.Ici p)
    rw [cond_scale, Measure.restrict_apply measurableSet_Ici, Set.inter_eq_self_of_subset_left
      (Set.Ici_subset_Ioi.mpr hlt)]
  rw [he, mul_left_comm]
  apply mul_le_mul_right
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

private lemma neg_pos_branch (D : Measure ℝ) :
    positiveBranch (Measure.map (fun x : ℝ => -x) D) = negativeBranch D := by
  have he : (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext; simp
  unfold positiveBranch negativeBranch conditionalLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, he, Measure.map_smul]
  congr 1
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi),
    Set.preimage_inter,he,Measure.map_apply (by fun_prop) hA, Measure.restrict_apply ((show Measurable (fun x : ℝ => -x) by fun_prop) hA)]

private lemma reflect_prob (F : Marginals ι) (hf : ProbabilityMarginals F) :
    ProbabilityMarginals (reflectedMarginals F) := by
  intro i
  have := hf i
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private lemma reflect_law (F : Marginals ι) (hf : ProbabilityMarginals F) :
    productLaw (reflectedMarginals F) = Measure.map (fun v => -v) (productLaw F) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  exact (Measure.pi_map_pi (μ := F) (f := fun _ (x:ℝ) => -x) (fun i => by fun_prop)).symm

private lemma act_post (p : Values ι) (hp : ∀ i, 0 ≤ p i) (v : Values ι) :
    ENNReal.ofReal (menuPayment false (activation p) v) ≤ ∑ i, post (p i) (v i) := by
  classical
  obtain ⟨e, he, _, heq, hmax⟩ := winner false ⟨_,(valid_activation hp).1.1⟩ v
  rw [← heq]
  rw [activation, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨T,_,rfl⟩ | rfl | rfl
  · let item (U : Finset ι) : Values ι × ℝ := ((fun i => if i ∈ U then 1 else 0),∑ i ∈ U,p i)
    have hu (U : Finset ι) : payoff false v (item U) = ∑ i ∈ U, (v i-p i) := by
      simp [item,payoff,dot,mul_ite,Finset.sum_ite_mem,Finset.sum_sub_distrib]
    change ENNReal.ofReal (∑ i ∈ T,p i) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
    refine Finset.sum_le_sum fun i hi => ?_
    have hm : item (T.erase i) ∈ activation p := Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_powerset.mpr (Finset.subset_univ (T.erase i)), rfl⟩)
    have he := (hmax _ hm).1
    change payoff false v (item (T.erase i)) ≤ payoff false v (item T) at he
    rw [hu,hu] at he
    have hx : p i ≤ v i := by linarith [Finset.sum_erase_add T (fun j => v j-p j) hi]
    rw [post,Set.indicator_of_mem (show v i ∈ Set.Ici (p i) from hx)]
  · simp
  · simp

private lemma plus_le (F : Marginals ι) (hf : ProbabilityMarginals F) :
    sRevPlus (productLaw F) ≤ ∑ i, scalarRevenue (F i) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  refine iSup_le fun p => iSup_le fun hp => ?_
  refine le_trans (lintegral_mono (μ := Measure.pi F) (act_post p hp)) ?_
  rw [lintegral_finsetSum _ (f := fun i (v : Values ι) => post (p i) (v i)) (fun i _ => (post_meas (p i)).comp (measurable_pi_apply i))]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (le_iSup_of_le (p i) (le_iSup_of_le (hp i) le_rfl) :
    ENNReal.ofReal (p i) * F i (Set.Ici (p i)) ≤ scalarRevenue (F i))
  exact le_of_eq (((measurePreserving_eval F i).lintegral_comp (post_meas (p i))).trans
    (lintegral_indicator_const measurableSet_Ici _))

private lemma full_le (F : Marginals ι) (hf : ProbabilityMarginals F) :
    fullRev (productLaw F) ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, scalarRevenue (F i) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hf
  refine iSup_le fun p => iSup_le fun hp => ?_
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  by_cases h : Nonempty ι
  case neg =>
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp [positiveTotal, hp'.not_ge]
  let q := p / (Fintype.card ι : ℝ)
  have hcard : 0 < (Fintype.card ι : ℝ) := by positivity
  have hq : 0 < q := div_pos hp' hcard
  have hmul : q * (Fintype.card ι : ℝ) = p := div_mul_cancel₀ p hcard.ne'
  have hsub : {v : Values ι | p ≤ positiveTotal v ∧ p ≤ negativeTotal v} ⊆
      ⋃ i, Function.eval i ⁻¹' Set.Ici q := by
    intro v hv
    have hsum : (∑ _ : ι, q) ≤ ∑ i, max (v i) 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, hmul]
      exact hv.1
    obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    exact Set.mem_iUnion.mpr ⟨i, (le_max_iff.mp hi).resolve_right hq.not_ge⟩
  have hm : productLaw F {v | p ≤ positiveTotal v ∧ p ≤ negativeTotal v} ≤ ∑ i, F i (Set.Ici q) := by
    apply le_trans (measure_mono hsub)
    apply le_trans (measure_iUnion_le _)
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun i _ => ((measurePreserving_eval F i).measure_preimage
      measurableSet_Ici.nullMeasurableSet).le
  refine le_trans (mul_le_mul_right hm (ENNReal.ofReal p)) ?_
  rw [← hmul, ENNReal.ofReal_mul hq.le, ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal q), mul_assoc]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_iSup_of_le q (le_iSup_of_le hq.le le_rfl)

private lemma finite_bench (F : Marginals ι) (hF : BranchScope F) : benchmark (productLaw F) ≠ ∞ := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF.1
  have hf : ∀ i, IsProbabilityMeasure (reflectedMarginals F i) := reflect_prob F hF.1
  have hneg : sRevMinus (productLaw F) = sRevPlus (productLaw (reflectedMarginals F)) := by
    rw [reflect_law F hF.1, sRevMinus, sRevPlus]
    refine iSup_congr fun p => iSup_congr fun hp => ?_
    rw [menuRevenue, menuRevenue, lintegral_map (menu_meas false ⟨_, (valid_activation hp).1.1⟩).ennreal_ofReal (by fun_prop)]
    simp_rw [deact_payment]
  have hp : ∑ i, scalarRevenue (F i) ≠ ∞ := ENNReal.sum_ne_top.mpr
    fun i _ => single_finite _ (hF.2.2 i).1
  have hn : ∑ i, scalarRevenue (reflectedMarginals F i) ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr fun i _ => single_finite _ ?_
    rw [reflectedMarginals, neg_pos_branch, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      show (fun x : ℝ => -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 by ext; simp]
    exact (hF.2.2 i).2
  rw [benchmark,sRevBoth,hneg]
  exact (max_lt (max_lt ((plus_le F hF.1).trans_lt (lt_top_iff_ne_top.mpr hp))
    ((plus_le _ hf).trans_lt (lt_top_iff_ne_top.mpr hn))) ((full_le F hF.1).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by finiteness) hp)))).ne

private def unitCost (b : Bool) (t : ℝ) (x : ℝ) : ℝ := min (max (if b then x else -x) 0) t / t

private lemma unit_mem (b : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    unitCost b t x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (le_min (le_max_right _ _) ht.le) ht.le, (div_le_one ht).mpr (min_le_right _ _)⟩

private lemma unit_int (D : Measure ℝ) [IsProbabilityMeasure D] (b : Bool) {t : ℝ} (ht : 0 < t) :
    Integrable (unitCost b t) D := by
  have hm : Measurable (unitCost b t) := by unfold unitCost; cases b <;> simp <;> fun_prop
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall
    fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (unit_mem b ht x).1]; exact (unit_mem b ht x).2)

private lemma censor_eq (F : Marginals ι) (hF : ProbabilityMarginals F) (b : Bool) {t : ℝ} (ht : 0 < t) :
    censoredExpectation F b t = ENNReal.ofReal (t * ∑ i, ∫ x, unitCost b t x ∂F i) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have hcost (v : Values ι) : censoredTotal b t v = ∑ i, t * unitCost b t (v i) := by
    exact Finset.sum_congr rfl fun i _ => by unfold unitCost; field_simp
  have hm : Measurable (unitCost b t) := by unfold unitCost; cases b <;> simp <;> fun_prop
  unfold censoredExpectation productLaw
  simp_rw [hcost]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le
      (integral_nonneg (fun x => (unit_mem b ht x).1)))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le (unit_mem b ht _).1)]
  rw [lintegral_finsetSum _ (f := fun i (v : Values ι) => ENNReal.ofReal (t * unitCost b t (v i)))
    (fun i _ => (measurable_const.mul
    (hm.comp (measurable_pi_apply i))).ennreal_ofReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((unit_int (F i) b ht).const_mul t)
    (Filter.Eventually.of_forall fun x => mul_nonneg ht.le (unit_mem b ht x).1)]
  exact (measurePreserving_eval F i).lintegral_comp (measurable_const.mul hm).ennreal_ofReal

private lemma prod_gap (f : ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (U : Finset ι) :
    1 - (∑ i ∈ U, f i) ≤ ∏ i ∈ U, (1-f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ i ∈ U, f i := Finset.sum_nonneg fun j _ => (hf j).1
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hf i).2), mul_nonneg hs (hf i).1]

private lemma censor_tail (F : Marginals ι) (hF : ProbabilityMarginals F) (b : Bool)
    {t : ℝ} (ht : 0 < t) (he : ENNReal.ofReal (5*t/3) ≤ censoredExpectation F b t) :
    (productLaw F).real {v | (if b then positiveTotal v else negativeTotal v) < t/10} ≤ 1/3 := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  let g := unitCost b t
  let A := {v : Values ι | (if b then positiveTotal v else negativeTotal v) < t/10}
  have hA : MeasurableSet A := by
    unfold A positiveTotal negativeTotal
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact measurableSet_lt (by fun_prop) measurable_const
  have hg : Measurable g := by unfold g unitCost; cases b <;> simp <;> fun_prop
  have hu (x : ℝ) : 1-g x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (unit_mem b ht x).2, sub_le_self _ (unit_mem b ht x).1⟩
  have hi : Integrable (fun v : Values ι => ∏ i, (1-g (v i))) (Measure.pi F) := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hu _).1)]
      exact Finset.prod_le_one (fun i _ => (hu _).1) (fun i _ => (hu _).2)
  have bound : (Measure.pi F).real A * (9/10) ≤ ∫ v, ∏ i, (1-g (v i)) ∂Measure.pi F := by
    rw [← smul_eq_mul, ← integral_indicator_const (9/10:ℝ) hA]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (Set.indicator_nonneg (fun _ _ => by norm_num))) hi
    refine Filter.Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv]
      apply le_trans _ (prod_gap (fun i => g (v i)) (fun _ => unit_mem b ht _) _)
      have hs : (∑ i, g (v i)) ≤ 1/10 := by
        unfold g unitCost
        rw [← Finset.sum_div,div_le_iff₀ ht]
        apply le_trans (Finset.sum_le_sum (fun i _ => min_le_left _ _))
        unfold A at hv
        change (if b then positiveTotal v else negativeTotal v) < _ at hv
        cases b <;> simp [positiveTotal,negativeTotal] at hv ⊢ <;> linarith
      linarith
    · rw [Set.indicator_of_notMem hv]
      exact Finset.prod_nonneg fun _ _ => (hu _).1
  have hu' (i : ι) : (∫ x, 1-g x ∂F i) = 1 - ∫ x, g x ∂F i := by
    rw [integral_sub (integrable_const _) (unit_int _ b ht)]; simp [g]
  rw [integral_fintype_prod_eq_prod (fun _ x => 1-g x)] at bound
  simp_rw [hu'] at bound
  have hprod : (∏ i, (1 - ∫ x, g x ∂F i)) ≤ Real.exp (-5/3) := by
    have hm : (5:ℝ)/3 ≤ ∑ i, ∫ x, g x ∂F i := by
      have hn : 0 ≤ t * ∑ i, ∫ x, g x ∂F i := mul_nonneg ht.le
        (Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => (unit_mem b ht _).1))
      rw [censor_eq F hF b ht, ENNReal.ofReal_le_ofReal_iff hn] at he
      exact le_of_mul_le_mul_left (by unfold g; linarith) ht
    refine le_trans ?_ (Real.exp_le_exp.mpr (show (∑ i, -(∫ x, g x ∂F i)) ≤ -5/3 by
      rw [Finset.sum_neg_distrib]; linarith))
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => by linarith [Real.add_one_le_exp (-(∫ x, g x ∂F i))])
    rw [← hu']; exact integral_nonneg fun x => (hu x).1
  have he3 : Real.exp (-5/3) ≤ 3/10 := by
    have hx := Real.add_one_le_exp (5/6)
    rw [show (-5:ℝ)/3 = -(5/6+5/6) by norm_num, Real.exp_neg, Real.exp_add,
      inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    nlinarith
  change (Measure.pi F).real A ≤ _
  linarith

private lemma censor_choice (F : Marginals ι) (hF : ProbabilityMarginals F) {t : ℝ} (ht : 0 < t)
    (hsmall : benchmark (productLaw F) < ENNReal.ofReal (t/40)) :
    ¬ (ENNReal.ofReal (5*t/3) ≤ censoredExpectation F true t ∧
       ENNReal.ofReal (5*t/3) ≤ censoredExpectation F false t) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have : IsProbabilityMeasure (productLaw F) := by unfold productLaw; infer_instance
  rintro ⟨ha,hb⟩
  let A := {v : Values ι | t/10 ≤ positiveTotal v ∧ t/10 ≤ negativeTotal v}
  have hm : MeasurableSet A := by unfold A positiveTotal negativeTotal; measurability
  have hp : (1:ℝ)/3 ≤ (productLaw F).real A := by
    have hu : Aᶜ = {v | positiveTotal v < t/10} ∪ {v | negativeTotal v < t/10} := by
      ext; simp [A]; grind
    have he := measureReal_compl (μ := productLaw F) hm
    rw [hu] at he
    have h1 : (productLaw F).real Set.univ = 1 := by simp [measureReal_def]
    have hm1 : (productLaw F).real {v | positiveTotal v < t/10} ≤ 1/3 := censor_tail F hF true ht ha
    have hm2 : (productLaw F).real {v | negativeTotal v < t/10} ≤ 1/3 := censor_tail F hF false ht hb
    linarith [measureReal_union_le (μ := productLaw F) {v | positiveTotal v < t/10} {v | negativeTotal v < t/10}]
  apply hsmall.not_ge
  refine le_max_of_le_right (le_iSup_of_le (t/10) (le_iSup_of_le (by positivity : 0 ≤ t/10) ?_))
  change ENNReal.ofReal _ ≤ _ * productLaw F A
  rw [← ENNReal.ofReal_toReal (measure_ne_top (productLaw F) A), ← measureReal_def,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ t/10)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hp ht.le])

variable [DecidableEq ι]

private def sideSet (S : Finset ι) (i : ι) : Set ℝ := if i ∈ S then Set.Ioi 0 else Set.Iio 0

private lemma sideMeas (S : Finset ι) (i : ι) : MeasurableSet (sideSet S i) := by
  unfold sideSet; split; exact measurableSet_Ioi; exact measurableSet_Iio

private lemma sign_eq (F : Marginals ι) (S : Finset ι) :
    signWeight F S = ∏ i, F i (sideSet S i) := by
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [sideSet,h]

private lemma sign_mem {v : Values ι} {S : Finset ι} (h : ∀ i, v i ∈ sideSet S i) (i : ι) :
    (i ∈ S → 0 < v i) ∧ (i ∉ S → v i < 0) := by
  constructor <;> intro hi <;> simpa [sideSet,hi] using h i

private lemma sign_sum_le (F : Marginals ι) (G : Values ι → ℝ≥0∞) :
    (∑ S : Finset ι, ∫⁻ v in Set.univ.pi (sideSet S), G v ∂Measure.pi F) ≤ ∫⁻ v, G v ∂Measure.pi F := by
  have hd : (↑(Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint
      (fun S => Set.univ.pi (sideSet S)) := by
    intro S _ T _ hne
    apply Set.disjoint_left.mpr
    intro v hs ht
    apply hne
    ext i
    have hx := sign_mem (v:=v) (S:=S) (fun i => hs i (Set.mem_univ _)) i
    have hy := sign_mem (v:=v) (S:=T) (fun i => ht i (Set.mem_univ _)) i
    exact ⟨fun hi => Classical.byContradiction fun he => (hx.1 hi).not_ge (hy.2 he).le,
      fun hi => Classical.byContradiction fun he => (hy.1 hi).not_ge (hx.2 he).le⟩
  rw [← lintegral_biUnion_finset hd (fun S _ => MeasurableSet.pi (Set.to_countable _)
    (fun i _ => sideMeas S i)) G]
  exact (lintegral_mono_set (Set.subset_univ _)).trans (by rw [Measure.restrict_univ])

private lemma positive_sum (F : Marginals ι) (hF : ProbabilityMarginals F) (g : ι → ℝ≥0∞) :
    signExpectation F (fun S => ∑ i ∈ S,g i) ≤ ∑ i, F i (Set.Ioi 0) * g i := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  unfold signExpectation
  rw [Finset.powerset_univ]
  have he (S : Finset ι) : (∑ i ∈ S,g i) = ∑ i, if i ∈ S then g i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  let G := (Set.Ioi (0:ℝ)).indicator (fun _ => g i)
  have hm : Measurable G := measurable_const.indicator measurableSet_Ioi
  have hfull : (∫⁻ v, G (v i) ∂Measure.pi F) = F i (Set.Ioi 0) * g i := by
    rw [(measurePreserving_eval F i).lintegral_comp hm, lintegral_indicator_const measurableSet_Ioi, mul_comm]
  refine le_trans ?_ ((sign_sum_le F (fun v => G (v i))).trans hfull.le)
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [if_pos hi, sign_eq, ← Measure.pi_pi, mul_comm, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun j _ => sideMeas S j))]
      with v hv
    have h0 : 0 < v i := (sign_mem (S := S) (v := v) (fun j => hv j (Set.mem_univ _)) i).1 hi
    exact (Set.indicator_of_mem (show v i ∈ Set.Ioi (0:ℝ) from h0) (fun _ => g i)).ge
  · rw [if_neg hi, mul_zero]; exact bot_le

private lemma core_tail_est (F : Marginals ι) (hF : ProbabilityMarginals F) {t : ℝ} (ht : 0 < t)
    (he : censoredExpectation F true t < ENNReal.ofReal (5*t/3)) :
    signExpectation F (uPlus F t) ≤ ENNReal.ofReal (5*t/3) ∧
    signExpectation F (tailsPlus F t) ≤ (5/3:ℝ≥0∞) := by
  have : ∀ i, IsProbabilityMeasure (F i) := hF
  have eq : censoredExpectation F true t =
      ∑ i, ∫⁻ x, ENNReal.ofReal (min (max x 0) t) ∂F i := by
    rw [censor_eq F hF true ht, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.le
        (integral_nonneg (fun x => (unit_mem true ht x).1)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((unit_int (F i) true ht).const_mul t)
      (Filter.Eventually.of_forall fun x => mul_nonneg ht.le (unit_mem true ht x).1)]
    exact lintegral_congr fun x => by simp only [unitCost, ↓reduceIte]; field_simp
  have hb := he.le
  rw [eq] at hb
  constructor
  · refine le_trans (positive_sum F hF (fun i => coreMean (positiveBranch (F i)) t)) (le_trans ?_ hb)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [coreMean, positiveBranch, ← smul_eq_mul, ← lintegral_smul_measure, cond_scale]
    refine le_trans ?_ (lintegral_mono_set (μ := F i) (f := fun x => ENNReal.ofReal (min (max x 0) t)) (Set.subset_univ (Set.Ioi (0:ℝ))) |>.trans (by rw [Measure.restrict_univ]))
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    split_ifs with h
    · exact le_min (le_max_left _ _) h
    · exact le_min (le_max_right _ _) ht.le
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
    have hscale : ENNReal.ofReal t * (5/3:ℝ≥0∞) = ENNReal.ofReal (5*t/3) := by
      rw [show 5*t/3 = t*(5/3) by ring, ENNReal.ofReal_mul ht.le,
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<3)]; norm_num
    rw [hscale]
    refine le_trans (mul_le_mul_right (positive_sum F hF (fun i => tailProbability (positiveBranch (F i)) t)) _)
      (le_trans ?_ hb)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tailProbability, positiveBranch, ← smul_eq_mul (F i (Set.Ioi 0)), ← Measure.smul_apply, cond_scale,
      Measure.restrict_apply measurableSet_Ioi, Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi ht.le),
      ← lintegral_indicator_const measurableSet_Ioi]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Set.Ioi t
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (le_min ((Set.mem_Ioi.mp hx).le.trans (le_max_left _ _)) le_rfl)
    · rw [Set.indicator_of_notMem hx]; exact bot_le

theorem solution {Q : ℕ} (F : Marginals (Fin Q)) (hF : BranchScope F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Θ : ℝ, 0 < Θ ∧ ENNReal.ofReal Θ = 40 * (benchmark (productLaw F) + ENNReal.ofReal ε) ∧
      ¬ (ENNReal.ofReal (5 * Θ / 3) ≤ censoredExpectation F true Θ ∧
         ENNReal.ofReal (5 * Θ / 3) ≤ censoredExpectation F false Θ) ∧
      ∃ flip : Bool, let G := if flip then reflectedMarginals F else F
        censoredExpectation G true Θ < ENNReal.ofReal (5 * Θ / 3) ∧
        signExpectation G (uPlus G Θ) ≤ ENNReal.ofReal (5 * Θ / 3) ∧
        signExpectation G (tailsPlus G Θ) ≤ (5 / 3 : ℝ≥0∞) := by
  have hb := finite_bench F hF
  let A := benchmark (productLaw F) + ENNReal.ofReal ε
  have ha : A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hb,ENNReal.ofReal_ne_top⟩
  have hp : 0 < A := (ENNReal.ofReal_pos.mpr hε).trans_le (le_add_left le_rfl)
  let t := 40 * A.toReal
  have ht : 0 < t := mul_pos (by norm_num) (ENNReal.toReal_pos hp.ne' ha)
  have he : ENNReal.ofReal t = 40*A := by
    unfold t
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤40), ENNReal.ofReal_toReal ha]; norm_num
  have hf : benchmark (productLaw F) < ENNReal.ofReal (t/40) := by
    rw [show t/40 = A.toReal by unfold t; ring, ENNReal.ofReal_toReal ha]
    exact ENNReal.lt_add_right hb (ENNReal.ofReal_pos.mpr hε).ne'
  have hc := censor_choice F hF.1 ht hf
  refine ⟨t,ht,he,hc,?_⟩
  by_cases h : censoredExpectation F true t < ENNReal.ofReal (5*t/3)
  · exact ⟨false, h, core_tail_est F hF.1 ht h⟩
  have hn : censoredExpectation F false t < ENNReal.ofReal (5*t/3) :=
    lt_of_not_ge fun h' => hc ⟨le_of_not_gt h,h'⟩
  have hm : Measurable (fun v : Values (Fin Q) => ENNReal.ofReal (censoredTotal true t v)) := by
    simp only [censoredTotal, ↓reduceIte]; fun_prop
  have heq : censoredExpectation (reflectedMarginals F) true t = censoredExpectation F false t := by
    rw [censoredExpectation, reflect_law F hF.1, lintegral_map hm (by fun_prop)]
    rfl
  rw [← heq] at hn
  exact ⟨true, hn, core_tail_est _ (reflect_prob F hF.1) ht hn⟩
