-- Prove2me | solution 1 for MultiUnitProphet.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:43:09.834493+00:00
-- url     : https://prove2.me/submissions/07067c91-b230-477b-bc2a-7ac64a3cd3a1

import Mathlib
import Definitions.hex_7f.hex_f9.Def_MultiUnitProphet_Model

open MeasureTheory Filter Topology ProbabilityTheory Finset
open scoped ENNReal NNReal

theorem mup_eq_4_3 (k n : ℕ) (hk : 1 ≤ k) (F : Fin n → Measure ℝ)
    (hF : MultiUnitProphet.IsInstance F) (p : ℝ) :
    ENNReal.ofReal (MultiUnitProphet.delta k F p) * MultiUnitProphet.surplus F p ≤
      MultiUnitProphet.utility k F p := by
  classical
  have : ∀ t, IsProbabilityMeasure (F t) := fun t => (hF t).1
  set μ := Measure.pi F with hμ
  set S : Set (Fin n → ℝ) := {v | MultiUnitProphet.Xp p v < k} with hS
  have hind : iIndepFun (fun t (v : Fin n → ℝ) => v t) μ :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have key : ∀ t : Fin n, μ S * ∫⁻ v, ENNReal.ofReal (v t - p) ∂μ ≤
      ∫⁻ v, (if MultiUnitProphet.buys k p v t then ENNReal.ofReal (v t - p) else 0) ∂μ := by
    intro t
    let T : Finset (Fin n) := (univ : Finset (Fin n)).erase t
    let f : (({t} : Finset (Fin n)) → ℝ) → ℝ≥0∞ :=
      fun x => ENNReal.ofReal (x ⟨t, mem_singleton_self t⟩ - p)
    let c : (T → ℝ) → ℕ := fun y => ∑ s : T, if p ≤ y s then 1 else 0
    let g : (T → ℝ) → ℝ≥0∞ := fun y => if c y < k then 1 else 0
    let a : (Fin n → ℝ) → (({t} : Finset (Fin n)) → ℝ) := fun v i => v i
    let b : (Fin n → ℝ) → (T → ℝ) := fun v i => v i
    have ham : Measurable a := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hbm : Measurable b := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hfm : Measurable f :=
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).sub measurable_const)
    have hcm : Measurable c :=
      Finset.measurable_sum _ (fun s _ => Measurable.ite
        (measurableSet_le measurable_const (measurable_pi_apply s)) measurable_const
        measurable_const)
    have hAm : MeasurableSet {v : Fin n → ℝ | c (b v) < k} :=
      (hcm.comp hbm) measurableSet_Iio
    have hgm : Measurable g := Measurable.ite (hcm measurableSet_Iio) measurable_const
      measurable_const
    have hI : IndepFun (f ∘ a) (g ∘ b) μ :=
      (hind.indepFun_finset {t} T (by simp [T]) (fun _ => measurable_pi_apply _)).comp hfm hgm
    have hcount : ∀ v : Fin n → ℝ, c (b v) = (T.filter (fun s => p ≤ v s)).card := by
      intro v
      simp only [c, b]
      rw [Finset.sum_coe_sort T (fun s => if p ≤ v s then 1 else 0), Finset.card_filter]
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hfm.comp ham)
      (hgm.comp hbm) hI
    have hgA : ∫⁻ v, (g ∘ b) v ∂μ = μ {v | c (b v) < k} := by
      rw [← lintegral_indicator_one hAm]
      congr 1; ext v
      simp only [Function.comp, g, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    have hSA : μ S ≤ μ {v | c (b v) < k} := by
      apply measure_mono
      intro v hv
      simp only [hS, Set.mem_ofPred_eq, MultiUnitProphet.Xp] at hv ⊢
      rw [hcount]
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hv
      intro s; simp [T]
    calc μ S * ∫⁻ v, ENNReal.ofReal (v t - p) ∂μ
        = (∫⁻ v, (f ∘ a) v ∂μ) * μ S := by rw [mul_comm]; rfl
      _ ≤ (∫⁻ v, (f ∘ a) v ∂μ) * ∫⁻ v, (g ∘ b) v ∂μ := by rw [hgA]; gcongr
      _ = ∫⁻ v, ((f ∘ a) * (g ∘ b)) v ∂μ := hmul.symm
      _ ≤ _ := by
        apply lintegral_mono
        intro v
        simp only [Pi.mul_apply, Function.comp, f, g, a]
        by_cases hbuy : MultiUnitProphet.buys k p v t
        · rw [if_pos hbuy]
          split_ifs <;> simp
        · rw [if_neg hbuy]
          split_ifs with hc
          · rw [mul_one, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
            by_contra hlt
            apply hbuy
            refine ⟨by linarith [not_le.mp hlt], ?_⟩
            refine lt_of_le_of_lt ?_ hc
            rw [hcount]
            apply Finset.card_le_card
            intro s hs
            simp only [mem_filter, mem_univ, true_and] at hs
            simp [T, hs.2, ne_of_lt hs.1]
          · simp
  have hsup : ∀ (s : Finset (Fin n)) (h : Fin n → (Fin n → ℝ) → ℝ≥0∞),
      ∑ t ∈ s, ∫⁻ v, h t v ∂μ ≤ ∫⁻ v, ∑ t ∈ s, h t v ∂μ := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha]
      simp_rw [sum_insert ha]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  have hdelta : ENNReal.ofReal (MultiUnitProphet.delta k F p) = μ S := ofReal_measureReal
  rw [hdelta, MultiUnitProphet.surplus, MultiUnitProphet.utility, Finset.mul_sum]
  exact (Finset.sum_le_sum fun t _ => key t).trans (hsup _ _)

open Classical in
theorem mup_buyers_card {n : ℕ} (k : ℕ) (p : ℝ) (v : Fin n → ℝ) (m : ℕ) :
    ((univ : Finset (Fin n)).filter
        (fun t : Fin n => (t : ℕ) < m ∧ MultiUnitProphet.buys k p v t)).card =
      min ((univ : Finset (Fin n)).filter (fun t : Fin n => (t : ℕ) < m ∧ p ≤ v t)).card k := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    set c := ((univ : Finset (Fin n)).filter (fun t : Fin n => (t : ℕ) < m ∧ p ≤ v t)).card
    set e := ((univ : Finset (Fin n)).filter (fun t : Fin n => (t : ℕ) = m ∧ p ≤ v t)).card
    have hsplit : ∀ Q : Fin n → Prop, [DecidablePred Q] →
        ((univ : Finset (Fin n)).filter (fun t : Fin n => (t : ℕ) < m + 1 ∧ Q t)).card =
          ((univ : Finset (Fin n)).filter (fun t : Fin n => (t : ℕ) < m ∧ Q t)).card +
          ((univ : Finset (Fin n)).filter (fun t : Fin n => (t : ℕ) = m ∧ Q t)).card := by
      intro Q _
      rw [← Finset.card_union_of_disjoint]
      · congr 1; refine Finset.ext fun t => ?_
        simp only [mem_filter, mem_univ, true_and, mem_union]
        have : (t : ℕ) < m + 1 ↔ (t : ℕ) < m ∨ (t : ℕ) = m := by omega
        rw [this, or_and_right]
      · rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
    have he : e ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (ha.1.trans hb.1.symm)
    have hbuy : ((univ : Finset (Fin n)).filter
        (fun t : Fin n => (t : ℕ) = m ∧ MultiUnitProphet.buys k p v t)) =
        if c < k then (univ : Finset (Fin n)).filter (fun t : Fin n => (t : ℕ) = m ∧ p ≤ v t)
        else ∅ := by
      have hr : ∀ t : Fin n, (t : ℕ) = m →
          ((univ : Finset (Fin n)).filter (fun s => s < t ∧ p ≤ v s)).card = c := by
        intro t ht
        simp only [c]
        congr 1; ext s; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, ht]
      split_ifs with hc
      · refine Finset.ext fun t => ?_
        simp only [mem_filter, mem_univ, true_and]
        unfold MultiUnitProphet.buys
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by rw [hr t h1]; exact hc⟩
      · refine Finset.ext fun t => ?_
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        unfold MultiUnitProphet.buys
        intro h1 h3
        rw [hr t h1] at h3; exact hc h3.2
    rw [hsplit, hsplit, ih, hbuy]
    split_ifs with hc
    · omega
    · simp only [Finset.card_empty]; omega

theorem solution (k n : ℕ) (hk : 1 ≤ k) (F : Fin n → Measure ℝ)
    (hF : MultiUnitProphet.IsInstance F) (p : ℝ) :
    ENNReal.ofReal (min (MultiUnitProphet.delta k F p) (MultiUnitProphet.mu k F p)) *
      MultiUnitProphet.opt k F ≤ MultiUnitProphet.welfare k F p := by
  classical
  have : ∀ t, IsProbabilityMeasure (F t) := fun t => (hF t).1
  have hδ0 : 0 ≤ MultiUnitProphet.delta k F p := measureReal_nonneg
  have hδ1 : MultiUnitProphet.delta k F p ≤ 1 := measureReal_le_one
  have hμ0 : 0 ≤ MultiUnitProphet.mu k F p :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  rcases le_or_gt 0 p with hp | hp
  · set μ := Measure.pi F with hμ
    have hXm : Measurable (fun v : Fin n → ℝ => MultiUnitProphet.Xp p v) := by
      have : (fun v : Fin n → ℝ => MultiUnitProphet.Xp p v) =
          fun v => ∑ t, if p ≤ v t then 1 else 0 := by
        ext v; rw [MultiUnitProphet.Xp, Finset.card_filter]
      rw [this]
      exact Finset.measurable_sum _ (fun s _ => Measurable.ite
        (measurableSet_le measurable_const (measurable_pi_apply s)) measurable_const
        measurable_const)
    -- opt ≤ k p + surplus
    have hopt : MultiUnitProphet.opt k F ≤ ENNReal.ofReal ((k : ℝ) * p) +
        MultiUnitProphet.surplus F p := by
      have hm : ∀ t : Fin n, Measurable fun v : Fin n → ℝ => ENNReal.ofReal (v t - p) :=
        fun t => ENNReal.measurable_ofReal.comp ((measurable_pi_apply t).sub measurable_const)
      have hc : ENNReal.ofReal ((k : ℝ) * p) = ∫⁻ _, ENNReal.ofReal ((k : ℝ) * p) ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]
      rw [MultiUnitProphet.surplus, ← lintegral_finsetSum _ (fun t _ => hm t), hc,
        ← lintegral_add_left measurable_const]
      apply lintegral_mono
      intro v
      refine Finset.sup_le fun S hS => ?_
      have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2
      calc ∑ t ∈ S, ENNReal.ofReal (v t)
          ≤ ∑ t ∈ S, (ENNReal.ofReal p + ENNReal.ofReal (v t - p)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            calc ENNReal.ofReal (v t) = ENNReal.ofReal (p + (v t - p)) := by ring_nf
              _ ≤ _ := ENNReal.ofReal_add_le
        _ = S.card * ENNReal.ofReal p + ∑ t ∈ S, ENNReal.ofReal (v t - p) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ k * ENNReal.ofReal p + ∑ t, ENNReal.ofReal (v t - p) := by
            gcongr
            exact Finset.subset_univ S
        _ = _ := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    -- welfare ≥ p E[min(X_p,k)] + utility
    have hw : ENNReal.ofReal p *
          ∫⁻ v, ((min (MultiUnitProphet.Xp p v) k : ℕ) : ℝ≥0∞) ∂μ +
        MultiUnitProphet.utility k F p ≤ MultiUnitProphet.welfare k F p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, MultiUnitProphet.utility,
        MultiUnitProphet.welfare]
      refine (le_lintegral_add _ _).trans (le_of_eq ?_)
      congr 1; ext v
      have hc := mup_buyers_card k p v n
      simp only [Fin.is_lt, true_and] at hc
      have hc' : ((univ : Finset (Fin n)).filter (fun t => MultiUnitProphet.buys k p v t)).card
          = min (MultiUnitProphet.Xp p v) k := by
        rw [MultiUnitProphet.Xp]; convert hc
      rw [← hc']
      have : ∀ t, (if MultiUnitProphet.buys k p v t then ENNReal.ofReal (v t) else 0) =
          (if MultiUnitProphet.buys k p v t then ENNReal.ofReal p else 0) +
          (if MultiUnitProphet.buys k p v t then ENNReal.ofReal (v t - p) else 0) := by
        intro t
        split_ifs with hb
        · rw [← ENNReal.ofReal_add hp (by linarith [hb.1])]; ring_nf
        · simp
      simp_rw [this, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    -- μ_k · k = E[min(X_p,k)]
    have hmu : ENNReal.ofReal (MultiUnitProphet.mu k F p) * ENNReal.ofReal ((k : ℝ) * p) ≤
        ENNReal.ofReal p * ∫⁻ v, ((min (MultiUnitProphet.Xp p v) k : ℕ) : ℝ≥0∞) ∂μ := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have h1 : MultiUnitProphet.mu k F p * ((k : ℝ) * p) =
          p * ∫ v, ((min (MultiUnitProphet.Xp p v) k : ℕ) : ℝ) ∂μ := by
        rw [MultiUnitProphet.mu, hμ]; field_simp
      rw [← ENNReal.ofReal_mul hμ0, h1, ENNReal.ofReal_mul hp]
      gcongr
      have hfm : Measurable fun v : Fin n → ℝ => ((min (MultiUnitProphet.Xp p v) k : ℕ) : ℝ) :=
        (measurable_from_nat (f := fun m : ℕ => ((min m k : ℕ) : ℝ))).comp hXm
      have hint : Integrable (fun v : Fin n → ℝ => ((min (MultiUnitProphet.Xp p v) k : ℕ) : ℝ)) μ :=
        (integrable_const (k : ℝ)).mono' hfm.aestronglyMeasurable (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact_mod_cast min_le_right _ _)
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => by positivity)]
      apply le_of_eq
      congr 1; ext v
      exact ENNReal.ofReal_natCast _
    have h43 := mup_eq_4_3 k n hk F hF p
    calc _ ≤ ENNReal.ofReal (min (MultiUnitProphet.delta k F p) (MultiUnitProphet.mu k F p)) *
          (ENNReal.ofReal ((k : ℝ) * p) + MultiUnitProphet.surplus F p) := by gcongr
      _ = ENNReal.ofReal (min (MultiUnitProphet.delta k F p) (MultiUnitProphet.mu k F p)) *
            ENNReal.ofReal ((k : ℝ) * p) +
          ENNReal.ofReal (min (MultiUnitProphet.delta k F p) (MultiUnitProphet.mu k F p)) *
            MultiUnitProphet.surplus F p := mul_add _ _ _
      _ ≤ ENNReal.ofReal (MultiUnitProphet.mu k F p) * ENNReal.ofReal ((k : ℝ) * p) +
          ENNReal.ofReal (MultiUnitProphet.delta k F p) * MultiUnitProphet.surplus F p := by
            gcongr
            · exact min_le_right _ _
            · exact min_le_left _ _
      _ ≤ _ := (add_le_add hmu h43).trans hw
  · rcases le_or_gt n k with hn | hn
    · have hw : MultiUnitProphet.welfare k F p = ∫⁻ v, ∑ t, ENNReal.ofReal (v t) ∂(Measure.pi F) := by
        unfold MultiUnitProphet.welfare
        congr 1; ext v
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hv : p ≤ v t
        · have hb : MultiUnitProphet.buys k p v t := by
            refine ⟨hv, lt_of_lt_of_le ?_ hn⟩
            calc _ < (univ : Finset (Fin n)).card := by
                  apply Finset.card_lt_card
                  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
                  have := h (mem_univ t)
                  simp at this
              _ = n := by simp
          rw [if_pos hb]
        · rw [if_neg (fun h => hv h.1), ENNReal.ofReal_of_nonpos (by linarith [not_le.mp hv])]
      have ho : MultiUnitProphet.opt k F ≤ ∫⁻ v, ∑ t, ENNReal.ofReal (v t) ∂(Measure.pi F) := by
        apply lintegral_mono
        intro v
        exact Finset.sup_le fun S _ => Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      rw [hw]
      calc _ ≤ 1 * MultiUnitProphet.opt k F := by
            gcongr
            exact ENNReal.ofReal_le_one.mpr (min_le_left _ _ |>.trans hδ1)
        _ ≤ _ := by rw [one_mul]; exact ho
    · have hS : Measure.pi F {v | MultiUnitProphet.Xp p v < k} = 0 := by
        apply measure_mono_null (t := ⋃ t, (Function.eval t) ⁻¹' Set.Iio (0 : ℝ))
        · intro v hv
          simp only [Set.mem_ofPred_eq, MultiUnitProphet.Xp] at hv
          by_contra hc
          simp only [Set.mem_iUnion, Set.mem_preimage, Function.eval, Set.mem_Iio,
            not_exists, not_lt] at hc
          have : (univ : Finset (Fin n)).filter (fun t => p ≤ v t) = univ :=
            Finset.filter_true_of_mem fun t _ => by linarith [hc t]
          rw [this] at hv
          simp at hv
          omega
        · exact measure_iUnion_null fun t => Measure.pi_eval_preimage_null _ (hF t).2
      have hδ : MultiUnitProphet.delta k F p = 0 := by
        simp [MultiUnitProphet.delta, measureReal_def, hS]
      rw [hδ, min_eq_left hμ0]
      simp
