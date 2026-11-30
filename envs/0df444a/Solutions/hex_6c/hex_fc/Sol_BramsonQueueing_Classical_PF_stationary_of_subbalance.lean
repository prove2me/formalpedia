-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.stationary_of_subbalance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:15:05.799996+00:00
-- url     : https://prove2.me/submissions/9cb5d49f-82e7-4ef2-ada4-2eddae8948f1

import Definitions.hex_e6.hex_f9.Def_BramsonQueueing_Classical_CountableProcess

open scoped NNReal ENNReal
open MeasureTheory Set

namespace BramsonQueueing.Classical

lemma PFsub_meas_jump {S : Type*} [Countable S] (q : S → S → ℝ≥0∞) :
    ∀ n x y, Measurable (fun t => jumpTerm q n t x y) := by
  intro n
  induction n with
  | zero =>
    intro x y
    by_cases h : x = y
    · simp only [jumpTerm, h, if_true]; fun_prop
    · simp only [jumpTerm, h, if_false]; exact measurable_const
  | succ n ih =>
    intro x y
    simp only [jumpTerm]
    have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have hF : Measurable (fun p : ℝ × ℝ => if 0 ≤ p.2 ∧ p.2 ≤ p.1 then
        ENNReal.ofReal (Real.exp (-(exitRate q x).toReal * p.2)) *
          ∑' z, offRate q x z * jumpTerm q n (p.1 - p.2) z y else 0) := by
      refine Measurable.ite hset ?_ measurable_const
      refine Measurable.mul (by fun_prop) ?_
      refine Measurable.ennreal_tsum fun z => ?_
      exact (ih z y).comp (measurable_fst.sub measurable_snd) |>.const_mul _
    have := hF.lintegral_prod_right' (ν := volume)
    convert this using 1
    funext t
    simp only
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    funext s
    simp only [Set.indicator, Set.mem_Icc]

lemma PFsub_tri (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    ∫⁻ r in Icc 0 t, ∫⁻ s in Icc 0 r, f s (r - s) =
      ∫⁻ s in Icc 0 t, ∫⁻ u in Icc 0 (t - s), f s u := by
  classical
  have e1 : ∀ (a b : ℝ) (g : ℝ → ℝ≥0∞), ∫⁻ s in Icc a b, g s =
      ∫⁻ s, if a ≤ s ∧ s ≤ b then g s else 0 := by
    intro a b g
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; funext s; simp only [Set.indicator, Set.mem_Icc]
  simp_rw [e1]
  have hL : ∀ r : ℝ, (if 0 ≤ r ∧ r ≤ t then ∫⁻ s, (if 0 ≤ s ∧ s ≤ r then f s (r - s) else 0) else 0)
      = ∫⁻ s, if (0 ≤ r ∧ r ≤ t) ∧ (0 ≤ s ∧ s ≤ r) then f s (r - s) else 0 := by
    intro r
    by_cases h : 0 ≤ r ∧ r ≤ t
    · simp [h]
    · simp [h]
  simp_rw [hL]
  have hmeas : Measurable (Function.uncurry fun (r s : ℝ) =>
      if (0 ≤ r ∧ r ≤ t) ∧ (0 ≤ s ∧ s ≤ r) then f s (r - s) else 0) := by
    have hset : MeasurableSet {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ t) ∧ (0 ≤ p.2 ∧ p.2 ≤ p.1)} :=
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
    refine Measurable.ite hset ?_ measurable_const
    exact hf.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  congr 1; funext s
  rw [← lintegral_add_right_eq_self _ s]
  by_cases hs : 0 ≤ s ∧ s ≤ t
  · rw [if_pos hs]
    congr 1; funext u
    simp only [add_sub_cancel_right]
    by_cases hu : 0 ≤ u ∧ u ≤ t - s
    · rw [if_pos hu, if_pos ⟨⟨by linarith [hs.1, hu.1], by linarith [hu.2]⟩, hs.1, by linarith [hu.1]⟩]
    · rw [if_neg hu, if_neg]
      rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact hu ⟨by linarith, by linarith⟩
  · rw [if_neg hs]
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    rw [if_neg]
    rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact hs ⟨h3, by linarith⟩

lemma PFsub_fwd {S : Type*} [Countable S] (q : S → S → ℝ≥0∞) :
    ∀ n t x y, jumpTerm q (n+1) t x y = ∫⁻ s in Icc 0 t,
      (∑' z, jumpTerm q n s x z * offRate q z y) *
        ENNReal.ofReal (Real.exp (-(exitRate q y).toReal * (t - s))) := by
  have hJ := PFsub_meas_jump q
  intro n
  induction n with
  | zero =>
    intro t x y
    simp only [jumpTerm]
    refine lintegral_congr fun s => ?_
    rw [tsum_eq_single y (by intro z hz; simp [hz]),
      tsum_eq_single x (by intro z hz; simp [Ne.symm hz])]
    simp only [if_true]
    ring
  | succ n ih =>
    intro t x y
    let G : ℝ → ℝ → ℝ≥0∞ := fun s u =>
      ENNReal.ofReal (Real.exp (-(exitRate q x).toReal * s)) *
        ∑' z, offRate q x z * ((∑' w, jumpTerm q n u z w * offRate q w y) *
          ENNReal.ofReal (Real.exp (-(exitRate q y).toReal * (t - s - u))))
    have hG : Measurable (Function.uncurry G) := by
      show Measurable (fun p : ℝ × ℝ => G p.1 p.2)
      refine Measurable.mul (by fun_prop) ?_
      refine Measurable.ennreal_tsum fun z => Measurable.const_mul ?_ _
      refine Measurable.mul ?_ (by fun_prop)
      exact Measurable.ennreal_tsum fun w => ((hJ n z w).comp measurable_snd).mul_const _
    have hstep : jumpTerm q (n+1+1) t x y =
        ∫⁻ s in Icc 0 t, ∫⁻ u in Icc 0 (t - s), G s u := by
      rw [jumpTerm]
      simp_rw [ih]
      refine lintegral_congr fun s => ?_
      have hH : ∀ z, Measurable (fun u => (∑' w, jumpTerm q n u z w * offRate q w y) *
          ENNReal.ofReal (Real.exp (-(exitRate q y).toReal * (t - s - u)))) := fun z =>
        (Measurable.ennreal_tsum fun w => (hJ n z w).mul_const _).mul (by fun_prop)
      rw [tsum_congr (fun z => (lintegral_const_mul (offRate q x z) (hH z)).symm)]
      rw [← lintegral_tsum (fun z => ((hH z).const_mul _).aemeasurable)]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hstep, ← PFsub_tri G hG t]
    refine lintegral_congr fun r => ?_
    simp only [jumpTerm]
    have hAm : ∀ w, Measurable (fun s => ENNReal.ofReal (Real.exp (-(exitRate q x).toReal * s)) *
        ∑' z, offRate q x z * jumpTerm q n (r - s) z w) := fun w =>
      Measurable.mul (by fun_prop) (Measurable.ennreal_tsum fun z =>
        ((hJ n z w).comp (measurable_const.sub measurable_id)).const_mul _)
    rw [tsum_congr (fun w => (lintegral_mul_const (offRate q w y) (hAm w)).symm)]
    rw [← lintegral_tsum (fun w => ((hAm w).mul_const _).aemeasurable)]
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    simp only [G]
    rw [sub_sub_sub_cancel_right]
    simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    conv_rhs => rw [ENNReal.tsum_comm]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    ring

lemma PFsub_exp_int (c : ℝ) (hc : 0 ≤ c) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-c * t)) +
      ENNReal.ofReal c * ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-c * (t - s))) = 1 := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∀ s, ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-c * (t - s))) =
      ENNReal.ofReal (c * Real.exp (-c * (t - s))) := fun s => (ENNReal.ofReal_mul hc).symm
  simp_rw [h1]
  have hcont : Continuous (fun s => c * Real.exp (-c * (t - s))) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
    (ae_of_all _ fun s => by positivity)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.exp (-c * (t - s))) (fun s _ => by
      have := (((hasDerivAt_id' s).const_sub t).const_mul (-c)).exp
      exact this.congr_deriv (by ring)) (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  have hle : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (sub_nonneg.2 hle)]
  simp

lemma PFsub_partial {S : Type*} [Countable S] (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞)
    (hfin : ∀ y, exitRate q y ≠ ⊤)
    (hbal : ∀ y, ∑' x, π x * offRate q x y ≤ π y * exitRate q y) :
    ∀ N t y, 0 ≤ t → ∑' x, π x * ∑ n ∈ Finset.range N, jumpTerm q n t x y ≤ π y := by
  have hJ := PFsub_meas_jump q
  intro N
  induction N with
  | zero => intro t y _; simp
  | succ N ih =>
    intro t y ht
    simp_rw [Finset.sum_range_succ', mul_add]
    rw [ENNReal.tsum_add]
    have h0 : ∑' x, π x * jumpTerm q 0 t x y =
        π y * ENNReal.ofReal (Real.exp (-(exitRate q y).toReal * t)) := by
      rw [tsum_eq_single y (by intro x hx; simp [jumpTerm, hx])]
      simp [jumpTerm]
    rw [h0]
    simp_rw [PFsub_fwd q]
    set e : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(exitRate q y).toReal * (t - s)))
      with he
    have hem : Measurable e := by rw [he]; fun_prop
    have hF : ∀ n x, Measurable (fun s => (∑' z, jumpTerm q n s x z * offRate q z y) * e s) :=
      fun n x => (Measurable.ennreal_tsum fun z => (hJ n x z).mul_const _).mul hem
    have hex : ∑' x, π x * ∑ n ∈ Finset.range N, ∫⁻ s in Icc 0 t,
        (∑' z, jumpTerm q n s x z * offRate q z y) * e s =
        ∫⁻ s in Icc 0 t, (∑' z, (∑' x, π x * ∑ n ∈ Finset.range N, jumpTerm q n s x z) *
          offRate q z y) * e s := by
      rw [tsum_congr (fun x => by
        rw [← lintegral_finsetSum _ (fun n _ => hF n x)])]
      rw [tsum_congr (fun x => (lintegral_const_mul (π x)
        (Finset.measurable_sum _ (fun n _ => hF n x))).symm)]
      rw [← lintegral_tsum (fun x => ((Finset.measurable_sum _ (fun n _ => hF n x)).const_mul
        _).aemeasurable)]
      refine lintegral_congr fun s => ?_
      calc ∑' x, π x * ∑ n ∈ Finset.range N, (∑' z, jumpTerm q n s x z * offRate q z y) * e s
          = ∑' x, ∑' z, π x * (∑ n ∈ Finset.range N, jumpTerm q n s x z) * offRate q z y * e s :=
            tsum_congr fun x => by
              rw [← Finset.sum_mul, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
                ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun z => ?_
              rw [← Finset.sum_mul]; ring
        _ = _ := by
          rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun z => ?_
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    rw [hex]
    have hle : ∫⁻ s in Icc 0 t, (∑' z, (∑' x, π x * ∑ n ∈ Finset.range N, jumpTerm q n s x z) *
          offRate q z y) * e s ≤ ∫⁻ s in Icc 0 t, (π y * exitRate q y) * e s := by
      refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
      refine mul_le_mul_left ?_ _
      refine le_trans (ENNReal.tsum_le_tsum fun z => mul_le_mul_left (ih s z hs.1) _) (hbal y)
    refine le_trans (add_le_add_left hle _) ?_
    rw [lintegral_const_mul _ hem, mul_assoc, add_comm, ← mul_add]
    have key := PFsub_exp_int (exitRate q y).toReal ENNReal.toReal_nonneg t ht
    rw [ENNReal.ofReal_toReal (hfin y)] at key
    simp only [he]
    rw [key, mul_one]

end BramsonQueueing.Classical

open BramsonQueueing.Classical in
theorem solution {S : Type*} [Countable S]
    (q : S → S → ℝ≥0∞) (π : S → ℝ≥0∞)
    (hreg : Regular q) (hnorm : ∑' x, π x = 1)
    (hbal : ∀ y, ∑' x, π x * offRate q x y ≤ π y * exitRate q y) :
    Stationary q π := by
  refine ⟨hnorm, fun t ht y => ?_⟩
  have hle : ∀ y, ∑' x, π x * transition q t x y ≤ π y := by
    intro y
    simp only [transition]
    rw [show (∑' x, π x * ∑' n, jumpTerm q n t x y) = ∑' n, ∑' x, π x * jumpTerm q n t x y by
      simp_rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm]
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    calc ∑ n ∈ Finset.range N, ∑' x, π x * jumpTerm q n t x y
        = ∑' x, π x * ∑ n ∈ Finset.range N, jumpTerm q n t x y := by
          rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          simp_rw [Finset.mul_sum]
      _ ≤ π y := PFsub_partial q π hreg.1 hbal N t y ht
  have htot : ∑' y, ∑' x, π x * transition q t x y = ∑' y, π y := by
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, hreg.2 _ t ht, mul_one]
  by_contra hne
  have hlt := ENNReal.tsum_lt_tsum (by rw [htot, hnorm]; simp) hle (lt_of_le_of_ne (hle y) hne)
  rw [htot] at hlt
  exact lt_irrefl _ hlt
