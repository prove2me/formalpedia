-- Prove2me | solution 1 for DynamicAssortment.Separation.regret_le_sum_prob_nonoptimal
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T06:14:30.178523+00:00
-- url     : https://prove2.me/submissions/3204a831-8eb3-4f23-ae9b-bdda2bdcb007

import Mathlib
import Definitions.hex_c0.hex_4e.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.hex_38.hex_b1.Def_DynamicAssortment_Separation_History
open DynamicAssortment.Separation MeasureTheory Filter Topology Set

lemma dasp_cdf_shift {f : ℝ → ℝ} (hf : IsNoiseDensity f) (m c y : ℝ) :
    noiseCDF f (y - m) = noiseCDF f (c - m) + ∫ t in c..y, f (t - m) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => f t) m,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrable.integrableOn hf.integrable.integrableOn]
  unfold noiseCDF; ring

lemma dasp_cdf_mono {f : ℝ → ℝ} (hf : IsNoiseDensity f) : Monotone (noiseCDF f) := by
  intro a b hab
  unfold noiseCDF
  exact setIntegral_mono_set hf.integrable.integrableOn
    (Filter.Eventually.of_forall fun x => (hf.pos x).le) (Filter.Eventually.of_forall (Iic_subset_Iic.2 hab))

lemma dasp_cdf_le_one {f : ℝ → ℝ} (hf : IsNoiseDensity f) (x : ℝ) : noiseCDF f x ≤ 1 := by
  unfold noiseCDF
  rw [← hf.integral_eq_one]
  exact setIntegral_le_integral hf.integrable (Filter.Eventually.of_forall fun x => (hf.pos x).le)

lemma dasp_cdf_pos {f : ℝ → ℝ} (hf : IsNoiseDensity f) (x : ℝ) : 0 < noiseCDF f x := by
  unfold noiseCDF
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hf.pos x).le)
    hf.integrable.integrableOn]
  have : Function.support f ∩ Iic x = Iic x := by
    ext y; simp [(hf.pos y).ne']
  rw [this]; simp

lemma dasp_cdf_atBot {f : ℝ → ℝ} (hf : IsNoiseDensity f) :
    Tendsto (noiseCDF f) atBot (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Iic (l := atBot) (a := fun x : ℝ => x) (f := f) (μ := volume) 0
    hf.integrable.integrableOn tendsto_id
  have h2 := (tendsto_const_nhds (x := noiseCDF f 0)).sub h
  have : noiseCDF f 0 - ∫ x in Iic (0:ℝ), f x = 0 := by unfold noiseCDF; ring
  rw [this] at h2
  refine h2.congr fun a => ?_
  rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrable.integrableOn hf.integrable.integrableOn]
  unfold noiseCDF; ring

lemma dasp_cdf_atTop {f : ℝ → ℝ} (hf : IsNoiseDensity f) :
    Tendsto (noiseCDF f) atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi (l := atTop) (b := fun x : ℝ => x) (f := f) (μ := volume) 0
    hf.integrable.integrableOn tendsto_id
  have h2 := (tendsto_const_nhds (x := noiseCDF f 0)).add h
  have : noiseCDF f 0 + ∫ x in Ioi (0:ℝ), f x = 1 := by
    unfold noiseCDF
    rw [intervalIntegral.integral_Iic_add_Ioi hf.integrable.integrableOn hf.integrable.integrableOn,
      hf.integral_eq_one]
  rw [this] at h2
  refine h2.congr fun b => ?_
  rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrable.integrableOn hf.integrable.integrableOn]
  unfold noiseCDF; ring

lemma dasp_cdf_shift_meas {f : ℝ → ℝ} (hf : IsNoiseDensity f) (m : ℝ) :
    Measurable (fun x => noiseCDF f (x - m)) :=
  ((dasp_cdf_mono hf).measurable).comp (measurable_id.sub_const m)

lemma dasp_ac_const (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  (contDiffOn_const (c := c)).absolutelyContinuousOnInterval

lemma dasp_cdf_shift_ac {f : ℝ → ℝ} (hf : IsNoiseDensity f) (m a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => noiseCDF f (x - m)) a b := by
  have h : IntervalIntegrable (fun t => f (t - m)) volume a b :=
    (hf.integrable.comp_sub_right m).intervalIntegrable
  have h2 := (dasp_ac_const (noiseCDF f (a - m)) a b).add
    (h.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  have e : (fun x => noiseCDF f (x - m)) = (fun _ : ℝ => noiseCDF f (a - m)) + fun x => ∫ v in a..x, f (v - m) := by
    funext x; exact dasp_cdf_shift hf m a x
  rw [e]; exact h2

lemma dasp_cdf_ae_deriv {f : ℝ → ℝ} (hf : IsNoiseDensity f) (m : ℝ) :
    ∀ᵐ x, HasDerivAt (fun y => noiseCDF f (y - m)) (f (x - m)) x := by
  have hl : LocallyIntegrable (fun t => f (t - m)) volume :=
    (hf.integrable.comp_sub_right m).locallyIntegrable
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hl] with x hx
  have := (hx 0).const_add (noiseCDF f (0 - m))
  refine this.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun y => dasp_cdf_shift hf m 0 y

lemma dasp_ac_prod {N : ℕ} (g : Fin N → ℝ → ℝ) (a b : ℝ) (s : Finset (Fin N))
    (hg : ∀ j, AbsolutelyContinuousOnInterval (g j) a b) :
    AbsolutelyContinuousOnInterval (fun x => ∏ j ∈ s, g j x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dasp_ac_const 1 a b
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hg j).fun_mul ih

lemma dasp_int_mul {g h : ℝ → ℝ} (hg : Measurable g) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh : Integrable h) : Integrable (fun x => g x * h x) := by
  refine hh.norm.mono' (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_mul]
  calc ‖g x‖ * ‖h x‖ ≤ 1 * ‖h x‖ := by
        gcongr; rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2
    _ = ‖h x‖ := one_mul _

lemma dasp_prod_bounds {f : ℝ → ℝ} (hf : IsNoiseDensity f) {N : ℕ} (μ : Fin N → ℝ)
    (s : Finset (Fin N)) (x : ℝ) :
    0 ≤ ∏ j ∈ s, noiseCDF f (x - μ j) ∧ ∏ j ∈ s, noiseCDF f (x - μ j) ≤ 1 :=
  ⟨Finset.prod_nonneg fun j _ => (dasp_cdf_pos hf _).le,
   Finset.prod_le_one (fun j _ => (dasp_cdf_pos hf _).le) fun j _ => dasp_cdf_le_one hf _⟩

lemma dasp_prod_meas {f : ℝ → ℝ} (hf : IsNoiseDensity f) {N : ℕ} (μ : Fin N → ℝ)
    (s : Finset (Fin N)) : Measurable fun x => ∏ j ∈ s, noiseCDF f (x - μ j) :=
  Finset.measurable_prod _ fun j _ => dasp_cdf_shift_meas hf (μ j)

lemma dasp_sum_one {N : ℕ} {f : ℝ → ℝ} (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
    (S : Finset (Fin N)) :
    noPurchaseProb f μ S + ∑ i ∈ S, choiceProb f μ S i = 1 := by
  classical
  set P : ℝ → ℝ := fun x => (∏ j ∈ S, noiseCDF f (x - μ j)) * noiseCDF f x with hP
  set D : ℝ → ℝ := fun x => (∑ j ∈ S, (∏ k ∈ S.erase j, noiseCDF f (x - μ k)) * noiseCDF f x
      * f (x - μ j)) + (∏ j ∈ S, noiseCDF f (x - μ j)) * f x with hD
  have hint1 : ∀ j ∈ S, Integrable (fun x => (∏ k ∈ S.erase j, noiseCDF f (x - μ k)) * noiseCDF f x
      * f (x - μ j)) := by
    intro j _
    have := dasp_int_mul (g := fun x => (∏ k ∈ S.erase j, noiseCDF f (x - μ k)) * noiseCDF f x)
      (h := fun x => f (x - μ j))
      ((dasp_prod_meas hf μ _).mul (by simpa using dasp_cdf_shift_meas hf 0))
      (fun x => ⟨mul_nonneg (dasp_prod_bounds hf μ _ x).1 (dasp_cdf_pos hf x).le,
        mul_le_one₀ (dasp_prod_bounds hf μ _ x).2 (dasp_cdf_pos hf x).le (dasp_cdf_le_one hf x)⟩)
      (hf.integrable.comp_sub_right (μ j))
    exact this
  have hint2 : Integrable (fun x => (∏ j ∈ S, noiseCDF f (x - μ j)) * f x) :=
    dasp_int_mul (dasp_prod_meas hf μ S) (dasp_prod_bounds hf μ S) hf.integrable
  have hDint : Integrable D := (integrable_finset_sum _ hint1).add hint2
  have hInt : ∫ x, D x = noPurchaseProb f μ S + ∑ i ∈ S, choiceProb f μ S i := by
    rw [hD, integral_add (integrable_finset_sum _ hint1) hint2, integral_finset_sum _ hint1, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [choiceProb, hi]
  rw [← hInt]
  have hlim := intervalIntegral_tendsto_integral hDint (l := atTop) (a := fun x : ℝ => -x) (b := fun x : ℝ => x)
    tendsto_neg_atTop_atBot tendsto_id
  have hPlim : Tendsto (fun x : ℝ => P x - P (-x)) atTop (𝓝 (1 - 0)) := by
    have h1 : Tendsto (fun x : ℝ => ∏ j ∈ S, noiseCDF f (x - μ j)) atTop (𝓝 1) := by
      have : Tendsto (fun x : ℝ => ∏ j ∈ S, noiseCDF f (x - μ j)) atTop (𝓝 (∏ j ∈ S, (1:ℝ))) :=
        tendsto_finset_prod _ fun j _ => (dasp_cdf_atTop hf).comp
          (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-μ j) tendsto_id)
      simpa using this
    have h2 : Tendsto (fun x : ℝ => noiseCDF f x) atTop (𝓝 1) := dasp_cdf_atTop hf
    have h3 : Tendsto (fun x : ℝ => P (-x)) atTop (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => ∏ j ∈ S, noiseCDF f (-x - μ j)) atTop (𝓝 (∏ j ∈ S, (0:ℝ))) :=
        tendsto_finset_prod _ fun j _ => (dasp_cdf_atBot hf).comp
          (by simpa [sub_eq_add_neg] using
            tendsto_atBot_add_const_right atTop (-μ j) tendsto_neg_atTop_atBot)
      have hc : Tendsto (fun x : ℝ => noiseCDF f (-x)) atTop (𝓝 0) :=
        (dasp_cdf_atBot hf).comp tendsto_neg_atTop_atBot
      have := hb.mul hc
      rw [mul_zero] at this
      exact this
    have := (h1.mul h2).sub h3
    rw [mul_one] at this
    exact this
  have heq : ∀ x : ℝ, ∫ t in (-x)..x, D t = P x - P (-x) := by
    intro x
    have hac : AbsolutelyContinuousOnInterval P (-x) x := by
      refine (dasp_ac_prod (fun j y => noiseCDF f (y - μ j)) (-x) x S
        fun j => dasp_cdf_shift_ac hf (μ j) _ _).fun_mul ?_
      simpa using dasp_cdf_shift_ac hf 0 (-x) x
    have hae : ∀ᵐ t, HasDerivAt P (D t) t := by
      have hall : ∀ᵐ t, ∀ j : Fin N, HasDerivAt (fun y => noiseCDF f (y - μ j)) (f (t - μ j)) t :=
        ae_all_iff.2 fun j => dasp_cdf_ae_deriv hf (μ j)
      filter_upwards [hall, dasp_cdf_ae_deriv hf 0] with t ht h0
      have hp := HasDerivAt.fun_finsetProd (u := S) (f := fun j y => noiseCDF f (y - μ j))
        (f' := fun j => f (t - μ j)) (x := t) (fun j _ => ht j)
      have h0' : HasDerivAt (fun y => noiseCDF f y) (f t) t := by simpa using h0
      have := hp.mul h0'
      refine HasDerivAt.congr_deriv this ?_
      simp only [hD, smul_eq_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with t ht _
    exact ht.deriv.symm
  simp only [heq] at hlim
  exact (tendsto_nhds_unique hPlim hlim).symm.trans (by norm_num)

lemma dasp_sum_snoc {N T : ℕ} (F : History N (T+1) → ℝ) :
    ∑ h : History N (T+1), F h
      = ∑ h' : History N T, ∑ a : Option (Fin N), F (Fin.snoc (α := fun _ => Option (Fin N)) h' a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Option (Fin N))) F, Fintype.sum_prod_type_right]
  rfl

/-- Restriction of a policy to the first `T` customers. -/
def daspRestrict {N T : ℕ} (π : Policy N (T+1)) : Policy N T := fun t pre => π (Fin.castSucc t) pre

lemma dasp_offered_castSucc {N T : ℕ} (π : Policy N (T+1)) (h' : History N T)
    (a : Option (Fin N)) (t : Fin T) :
    offeredAt π (Fin.snoc (α := fun _ => Option (Fin N)) h' a) (Fin.castSucc t)
      = offeredAt (daspRestrict π) h' t := by
  unfold offeredAt histPrefix daspRestrict
  congr 1
  funext u
  have hu : u.val < T := lt_trans u.isLt t.isLt
  simp [Fin.snoc, hu]
  rfl

lemma dasp_offered_last {N T : ℕ} (π : Policy N (T+1)) (h' : History N T)
    (a : Option (Fin N)) :
    offeredAt π (Fin.snoc (α := fun _ => Option (Fin N)) h' a) (Fin.last T)
      = π (Fin.last T) h' := by
  unfold offeredAt histPrefix
  congr 1
  funext u
  simp [Fin.snoc]
  rfl

lemma dasp_histProb_snoc {N T : ℕ} (f : ℝ → ℝ) (μ : Fin N → ℝ) (π : Policy N (T+1))
    (h' : History N T) (a : Option (Fin N)) :
    histProb f μ π (Fin.snoc (α := fun _ => Option (Fin N)) h' a)
      = histProb f μ (daspRestrict π) h' * outcomeProb f μ (π (Fin.last T) h') a := by
  unfold histProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [dasp_offered_castSucc]; simp
  · rw [dasp_offered_last]; simp

lemma dasp_sum_choice {N : ℕ} (f : ℝ → ℝ) (μ : Fin N → ℝ) (S : Finset (Fin N)) (g : Fin N → ℝ) :
    ∑ i : Fin N, choiceProb f μ S i * g i = ∑ i ∈ S, choiceProb f μ S i * g i := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [choiceProb, hi]

lemma dasp_sum_outcome {N : ℕ} {f : ℝ → ℝ} (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
    (S : Finset (Fin N)) : ∑ o : Option (Fin N), outcomeProb f μ S o = 1 := by
  rw [Fintype.sum_option]
  have := dasp_sum_choice f μ S (fun _ => 1)
  simp only [mul_one] at this
  simp only [outcomeProb]
  rw [this]
  exact dasp_sum_one hf μ S

lemma dasp_sum_outcome_profit {N : ℕ} (f : ℝ → ℝ) (w μ : Fin N → ℝ)
    (S : Finset (Fin N)) :
    ∑ o : Option (Fin N), outcomeProb f μ S o * outcomeProfit w o = profit f w μ S := by
  rw [Fintype.sum_option]
  simp only [outcomeProb, outcomeProfit, mul_zero, zero_add]
  rw [dasp_sum_choice f μ S w]
  unfold profit
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dasp_histProb_sum_one {N T : ℕ} (f : ℝ → ℝ) (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
    (π : Policy N T) : ∑ h : History N T, histProb f μ π h = 1 := by
  induction T with
  | zero => simp [histProb]
  | succ T ih =>
    rw [dasp_sum_snoc]
    simp only [dasp_histProb_snoc, ← Finset.mul_sum, dasp_sum_outcome hf, mul_one]
    exact ih _

lemma dasp_expected_factor {N T : ℕ} (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ)
    (μ : Fin N → ℝ) (π : Policy N T) (t : Fin T) :
    ∑ h : History N T, histProb f μ π h * outcomeProfit w (h t)
      = ∑ h : History N T, histProb f μ π h * profit f w μ (offeredAt π h t) := by
  induction T with
  | zero => exact t.elim0
  | succ T ih =>
    rw [dasp_sum_snoc, dasp_sum_snoc]
    refine Fin.lastCases ?_ (fun s => ?_) t
    · refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [dasp_histProb_snoc, dasp_offered_last, Fin.snoc_last]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, dasp_sum_outcome hf,
        dasp_sum_outcome_profit, one_mul]
    · have h1 : ∀ h' : History N T,
          ∑ a : Option (Fin N), histProb f μ π (Fin.snoc (α := fun _ => Option (Fin N)) h' a)
            * outcomeProfit w (Fin.snoc (α := fun _ => Option (Fin N)) h' a (Fin.castSucc s))
          = histProb f μ (daspRestrict π) h' * outcomeProfit w (h' s) := by
        intro h'
        simp only [dasp_histProb_snoc, Fin.snoc_castSucc, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.sum_mul, dasp_sum_outcome hf]
        ring
      have h2 : ∀ h' : History N T,
          ∑ a : Option (Fin N), histProb f μ π (Fin.snoc (α := fun _ => Option (Fin N)) h' a)
            * profit f w μ (offeredAt π (Fin.snoc (α := fun _ => Option (Fin N)) h' a) (Fin.castSucc s))
          = histProb f μ (daspRestrict π) h' * profit f w μ (offeredAt (daspRestrict π) h' s) := by
        intro h'
        simp only [dasp_histProb_snoc, dasp_offered_castSucc, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.sum_mul, dasp_sum_outcome hf]
        ring
      simp only [h1, h2]
      exact ih _ s

/-- The distribution function is nonnegative. -/
lemma dasp_noiseCDF_nonneg {f : ℝ → ℝ} (hf : IsNoiseDensity f) (x : ℝ) : 0 ≤ noiseCDF f x :=
  MeasureTheory.setIntegral_nonneg measurableSet_Iic fun y _ => (hf.pos y).le

/-- Choice probabilities are nonnegative. -/
lemma dasp_choiceProb_nonneg {N : ℕ} {f : ℝ → ℝ} (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
    (S : Finset (Fin N)) (i : Fin N) : 0 ≤ choiceProb f μ S i := by
  unfold choiceProb
  split_ifs
  · exact MeasureTheory.integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => dasp_noiseCDF_nonneg hf _)
        (dasp_noiseCDF_nonneg hf x)) (hf.pos _).le
  · exact le_refl 0

/-- No-purchase probability is nonnegative. -/
lemma dasp_noPurchaseProb_nonneg {N : ℕ} {f : ℝ → ℝ} (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
    (S : Finset (Fin N)) : 0 ≤ noPurchaseProb f μ S := by
  unfold noPurchaseProb
  exact MeasureTheory.integral_nonneg fun x =>
    mul_nonneg (Finset.prod_nonneg fun j _ => dasp_noiseCDF_nonneg hf _) (hf.pos x).le

/-- Probability weights are nonnegative. -/
lemma dasp_histProb_nonneg {N T : ℕ} (f : ℝ → ℝ) (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
    (π : Policy N T) (h : History N T) : 0 ≤ histProb f μ π h := by
  unfold histProb
  exact Finset.prod_nonneg fun t _ => by
    unfold outcomeProb
    cases h t with
    | none => exact dasp_noPurchaseProb_nonneg hf μ _
    | some i => exact dasp_choiceProb_nonneg hf μ _ i

/-- Expected single-sale profit is nonnegative. -/
lemma dasp_profit_nonneg {N : ℕ} (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (μ : Fin N → ℝ) (S : Finset (Fin N)) : 0 ≤ profit f w μ S := by
  unfold profit
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (dasp_choiceProb_nonneg hf μ S i)

/-- The optimal profit is positive (singleton assortments are feasible since C ≥ 1). -/
lemma dasp_profit_opt_pos {N C : ℕ} (hC : 1 ≤ C) (hCN : C ≤ N) (f : ℝ → ℝ)
    (hf : IsNoiseDensity f) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (μ : Fin N → ℝ)
    (opt : (Fin N → ℝ) → Finset (Fin N)) (hopt : IsOptimalSelection f w C opt) :
    0 < profit f w μ (opt μ) := by
  classical
  have hN : 0 < N := lt_of_lt_of_le hC hCN
  let i0 : Fin N := ⟨0, hN⟩
  have hmem : ({i0} : Finset (Fin N)) ∈ assortments N C := by
    simp [assortments, hC]
  refine lt_of_lt_of_le ?_ (hopt.le_opt μ _ hmem)
  unfold profit
  rw [Finset.sum_singleton]
  refine mul_pos (hw i0) ?_
  unfold choiceProb
  rw [if_pos (Finset.mem_singleton_self i0)]
  simp only [Finset.erase_singleton, Finset.prod_empty, one_mul]
  have hint : Integrable (fun x => noiseCDF f x * f (x - μ i0)) :=
    dasp_int_mul (g := noiseCDF f) (h := fun x => f (x - μ i0))
      (by simpa using dasp_cdf_shift_meas hf 0)
      (fun x => ⟨(dasp_cdf_pos hf x).le, dasp_cdf_le_one hf x⟩)
      (hf.integrable.comp_sub_right (μ i0))
  rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (dasp_cdf_pos hf x).le (hf.pos _).le) hint]
  have : Function.support (fun x => noiseCDF f x * f (x - μ i0)) = Set.univ := by
    ext x; simp [(dasp_cdf_pos hf x).ne', (hf.pos _).ne']
  rw [this]; simp

/-- App. A, proof of Theorem 2, final display, first inequality (p. 403):
`ℛ^π(T, μ) ≤ ∑_{t=1}^T ℙ{NO(t)}`, `NO(t) = {S_t ≠ S*(μ)}`, for every admissible policy. -/
theorem solution {N C T : ℕ} (hC : 1 ≤ C) (hCN : C ≤ N)
    (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin N → ℝ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (hopt : IsOptimalSelection f w C opt)
    (π : Policy N T) (hπ : IsAdmissible C π) :
    regret f w μ (opt μ) π ≤ ∑ t : Fin T, prob f μ π (fun h => offeredAt π h t ≠ opt μ) := by
  classical
  have hr : 0 < profit f w μ (opt μ) := dasp_profit_opt_pos hC hCN f hf w hw μ opt hopt
  have hJ : expectedRevenue f w μ π
      = ∑ t : Fin T, ∑ h : History N T, histProb f μ π h * profit f w μ (offeredAt π h t) := by
    unfold expectedRevenue
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => dasp_expected_factor f hf w μ π t
  have hone := dasp_histProb_sum_one f hf μ π
  have per : ∀ t : Fin T,
      profit f w μ (opt μ) * (1 - prob f μ π (fun h => offeredAt π h t ≠ opt μ))
        ≤ ∑ h : History N T, histProb f μ π h * profit f w μ (offeredAt π h t) := by
    intro t
    have hpt : ∀ h : History N T, profit f w μ (opt μ) *
        (if offeredAt π h t = opt μ then 1 else 0) ≤ profit f w μ (offeredAt π h t) := by
      intro h
      split_ifs with heq
      · rw [heq, mul_one]
      · rw [mul_zero]; exact dasp_profit_nonneg f hf w hw μ _
    have hsplit : prob f μ π (fun h => offeredAt π h t ≠ opt μ)
        = ∑ h : History N T, histProb f μ π h
          - ∑ h : History N T, histProb f μ π h * (if offeredAt π h t = opt μ then 1 else 0) := by
      unfold prob
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h _
      by_cases heq : offeredAt π h t = opt μ <;> simp [heq]
    have hE : ∑ h : History N T, histProb f μ π h * (profit f w μ (opt μ) *
        (if offeredAt π h t = opt μ then 1 else 0))
        = profit f w μ (opt μ) * ∑ h : History N T, histProb f μ π h *
          (if offeredAt π h t = opt μ then 1 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    have hA : ∑ h : History N T, histProb f μ π h * (profit f w μ (opt μ) *
        (if offeredAt π h t = opt μ then 1 else 0))
        ≤ ∑ h : History N T, histProb f μ π h * profit f w μ (offeredAt π h t) :=
      Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (hpt h) (dasp_histProb_nonneg f hf μ π h)
    rw [hsplit, hone]
    rw [hE] at hA
    have : (1 - (1 - ∑ h : History N T, histProb f μ π h * (if offeredAt π h t = opt μ then 1 else 0)))
        = ∑ h : History N T, histProb f μ π h * (if offeredAt π h t = opt μ then 1 else 0) := by
      ring
    rw [this]
    exact hA
  unfold regret
  rw [hJ]
  have h2 : ∑ t : Fin T, (1 - prob f μ π (fun h => offeredAt π h t ≠ opt μ))
      ≤ (∑ t : Fin T, ∑ h : History N T, histProb f μ π h * profit f w μ (offeredAt π h t))
          / profit f w μ (opt μ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro t _
    rw [le_div_iff₀ hr, mul_comm]
    exact per t
  have hT : ∑ t : Fin T, (1 - prob f μ π (fun h => offeredAt π h t ≠ opt μ))
      = (T : ℝ) - ∑ t : Fin T, prob f μ π (fun h => offeredAt π h t ≠ opt μ) := by
    rw [Finset.sum_sub_distrib]
    simp
  linarith
