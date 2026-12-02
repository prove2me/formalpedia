-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:41:33.331828+00:00
-- url     : https://prove2.me/submissions/bf8be51b-9225-4061-85ff-69d3ac516c94

import Mathlib

open Real MeasureTheory ProbabilityTheory

namespace MZAux


lemma pow_le_exp (u lam r : ℝ) (hu : 0 ≤ u) (hl : 0 < lam) (hr : 0 < r) :
    u ^ r ≤ (r / (exp 1 * lam)) ^ r * exp (lam * u) := by
  rcases hu.eq_or_lt with h | h
  · subst h; rw [zero_rpow hr.ne']; positivity
  · have hc : 0 < r / (exp 1 * lam) := by positivity
    rw [rpow_def_of_pos h, rpow_def_of_pos hc, ← exp_add]
    apply exp_le_exp.mpr
    have hw : 0 < lam * u / r := by positivity
    have := log_le_sub_one_of_pos hw
    rw [log_div (by positivity) hr.ne', log_mul hl.ne' h.ne'] at this
    rw [log_div hr.ne' (by positivity), log_mul (exp_pos 1).ne' hl.ne', log_exp]
    have h2 : (log lam + log u - log r) * r ≤ (lam * u / r - 1) * r :=
      mul_le_mul_of_nonneg_right this hr.le
    rw [sub_mul (lam * u / r), div_mul_cancel₀ _ hr.ne'] at h2
    nlinarith [h2]

lemma abs_pow_le (y lam r : ℝ) (hl : 0 < lam) (hr : 0 < r) :
    |y| ^ r ≤ (r / (exp 1 * lam)) ^ r * (exp (lam * y) + exp (-(lam * y))) := by
  have h1 := pow_le_exp |y| lam r (abs_nonneg y) hl hr
  have h2 : exp (lam * |y|) ≤ exp (lam * y) + exp (-(lam * y)) := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; linarith [exp_pos (-(lam * y))]
    · rw [abs_of_nonpos h, show lam * -y = -(lam * y) by ring]; linarith [exp_pos (lam * y)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

lemma sum_exp_signs {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) (c : ℝ) :
    ∑ ε : ι → Bool, exp (c * ∑ i, (if ε i then z i else -z i)) =
      ∏ i, (exp (c * z i) + exp (-(c * z i))) := by
  have := Finset.prod_univ_sum (t := fun _ : ι => (Finset.univ : Finset Bool))
    (f := fun i b => exp (c * if b then z i else -z i))
  simp only [Fintype.piFinset_univ, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this
  rw [show (fun i => exp (c * z i) + exp (-(c * z i))) = fun i => exp (c * z i) + exp (c * -z i) by
    funext i; ring_nf]
  rw [this]
  apply Finset.sum_congr rfl; intro ε _
  rw [Finset.mul_sum, exp_sum]

lemma prod_cosh_le {ι : Type*} [Fintype ι] (z : ι → ℝ) (c : ℝ) :
    ∏ i, (exp (c * z i) + exp (-(c * z i))) ≤
      2 ^ Fintype.card ι * exp (c ^ 2 * (∑ i, z i ^ 2) / 2) := by
  calc ∏ i, (exp (c * z i) + exp (-(c * z i))) ≤ ∏ i, (2 * exp ((c * z i) ^ 2 / 2)) := by
        apply Finset.prod_le_prod
        · intro i _; positivity
        · intro i _
          have := cosh_le_exp_half_sq (c * z i)
          rw [cosh_eq] at this; linarith
    _ = 2 ^ Fintype.card ι * exp (c ^ 2 * (∑ i, z i ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_sum, Finset.card_univ]
        congr 2
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring

/-- Khintchine inequality, averaged over all sign vectors (subgaussian form). -/
lemma khintchine_avg {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) (r : ℝ) (hr : 0 < r) :
    ∑ ε : ι → Bool, |∑ i, (if ε i then z i else -z i)| ^ r ≤
      2 ^ Fintype.card ι * (2 * (r / exp 1) ^ (r / 2) * (∑ i, z i ^ 2) ^ (r / 2)) := by
  set σ2 := ∑ i, z i ^ 2 with hσ2
  have hσ0 : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hσ0.eq_or_lt with h0 | hpos
  · have hz : ∀ i, z i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp h0.symm i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have : ∀ ε : ι → Bool, |∑ i, (if ε i then z i else -z i)| ^ r = 0 := by
      intro ε; simp [hz, zero_rpow hr.ne']
    simp only [this, Finset.sum_const_zero]
    positivity
  · set lam := sqrt r / sqrt σ2 with hlam
    have hl : 0 < lam := by positivity
    have hpt := fun ε : ι → Bool => abs_pow_le (∑ i, (if ε i then z i else -z i)) lam r hl hr
    have hneg : ∀ ε : ι → Bool, -(lam * ∑ i, (if ε i then z i else -z i)) =
        (-lam) * ∑ i, (if ε i then z i else -z i) := fun ε => by ring
    calc ∑ ε : ι → Bool, |∑ i, (if ε i then z i else -z i)| ^ r
        ≤ ∑ ε : ι → Bool, (r / (exp 1 * lam)) ^ r *
            (exp (lam * ∑ i, (if ε i then z i else -z i)) +
              exp (-(lam * ∑ i, (if ε i then z i else -z i)))) := Finset.sum_le_sum fun ε _ => hpt ε
      _ = (r / (exp 1 * lam)) ^ r * (∏ i, (exp (lam * z i) + exp (-(lam * z i))) +
            ∏ i, (exp ((-lam) * z i) + exp (-((-lam) * z i)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [hneg]
          rw [sum_exp_signs, sum_exp_signs]
      _ ≤ (r / (exp 1 * lam)) ^ r * (2 ^ Fintype.card ι * exp (lam ^ 2 * σ2 / 2) +
            2 ^ Fintype.card ι * exp ((-lam) ^ 2 * σ2 / 2)) := by
          gcongr
          · exact prod_cosh_le z lam
          · exact prod_cosh_le z (-lam)
      _ = 2 ^ Fintype.card ι * (2 * (r / exp 1) ^ (r / 2) * σ2 ^ (r / 2)) := by
          have hl2 : lam ^ 2 * σ2 = r := by
            rw [hlam, div_pow, sq_sqrt hr.le, sq_sqrt hpos.le]; field_simp
          rw [neg_sq, hl2]
          have e1 : r / (exp 1 * lam) = sqrt r * sqrt σ2 / exp 1 := by
            rw [hlam]; field_simp
            rw [sq_sqrt hr.le]
          rw [e1, div_rpow (by positivity) (exp_pos 1).le, mul_rpow (sqrt_nonneg _) (sqrt_nonneg _),
            sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hr.le, ← rpow_mul hpos.le,
            div_rpow hr.le (exp_pos 1).le]
          rw [show (1:ℝ) / 2 * r = r / 2 by ring]
          have e2 : exp 1 ^ r = exp 1 ^ (r / 2) * exp (r / 2) := by
            rw [exp_one_rpow, exp_one_rpow, ← exp_add]; congr 1; ring
          rw [e2]
          field_simp
          ring



lemma bernoulli_abs (u r : ℝ) (hr : 1 ≤ r) : 1 + r * (u - 1) ≤ |u| ^ r := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have := one_add_mul_self_le_rpow_one_add (s := u - 1) (by linarith) hr
    simpa using this
  · have : 1 + r * (u - 1) ≤ 0 := by nlinarith
    exact this.trans (by positivity)

lemma tangent (r : ℝ) (hr : 1 ≤ r) (s : ℝ) : ∃ c : ℝ, ∀ t : ℝ, |s| ^ r - c * t ≤ |s - t| ^ r := by
  have key : ∀ s : ℝ, 0 < s → ∃ c : ℝ, ∀ t : ℝ, |s| ^ r - c * t ≤ |s - t| ^ r := by
    intro s hs
    refine ⟨r * s ^ (r - 1), fun t => ?_⟩
    have hb := bernoulli_abs ((s - t) / s) r hr
    have e1 : |s - t| ^ r = s ^ r * |(s - t) / s| ^ r := by
      rw [abs_div, abs_of_pos hs, div_rpow (abs_nonneg _) hs.le]
      field_simp
    have e2 : s ^ r * (1 + r * ((s - t) / s - 1)) = |s| ^ r - r * s ^ (r - 1) * t := by
      rw [abs_of_pos hs, rpow_sub_one hs.ne']
      field_simp
      ring
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  rcases lt_trichotomy s 0 with h | h | h
  · obtain ⟨c, hc⟩ := key (-s) (by linarith)
    refine ⟨-c, fun t => ?_⟩
    have := hc (-t)
    rw [abs_neg, show -s - -t = -(s - t) by ring, abs_neg] at this
    linarith
  · subst h; refine ⟨0, fun t => ?_⟩
    rw [abs_zero, zero_rpow (by linarith), zero_mul, sub_zero]; positivity
  · exact key s h

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : Integrable f ν) : ENNReal.ofReal (∫ a, f a ∂ν) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
  linarith [ENNReal.toReal_nonneg (a := ∫⁻ a, ENNReal.ofReal (-f a) ∂ν)]

section canon
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sym_step (hint : Integrable (fun x : ℝ => x) μ) (hmean : ∫ x, x ∂μ = 0) (r : ℝ) (hr : 1 ≤ r)
    (s : ℝ) :
    ENNReal.ofReal (|s| ^ r) ≤
      ∫⁻ y, ENNReal.ofReal (|s - ∑ i, y i| ^ r) ∂(Measure.pi fun _ : ι => μ) := by
  obtain ⟨c, hc⟩ := tangent r hr s
  have hcoord : ∀ i : ι, Integrable (fun y : ι → ℝ => y i) (Measure.pi fun _ : ι => μ) := by
    intro i
    exact (measurePreserving_eval (μ := fun _ : ι => μ) i).integrable_comp_of_integrable hint
  have hcoord0 : ∀ i : ι, ∫ y, y i ∂(Measure.pi fun _ : ι => μ) = 0 := by
    intro i
    have hm : (Measure.pi fun _ : ι => μ).map (fun y : ι → ℝ => y i) = μ :=
      (measurePreserving_eval (fun _ : ι => μ) i).map_eq
    calc ∫ y, y i ∂(Measure.pi fun _ : ι => μ)
        = ∫ x, x ∂((Measure.pi fun _ : ι => μ).map (fun y : ι → ℝ => y i)) :=
          (integral_map (f := fun x : ℝ => x)
            (by fun_prop : Measurable (fun y : ι → ℝ => y i)).aemeasurable
            measurable_id'.aestronglyMeasurable).symm
      _ = 0 := by rw [hm]; exact hmean
  have hint2 : Integrable (fun y : ι → ℝ => |s| ^ r - c * ∑ i, y i) (Measure.pi fun _ : ι => μ) :=
    (integrable_const _).sub ((integrable_finsetSum _ fun i _ => hcoord i).const_mul c)
  have hval : ∫ y, (|s| ^ r - c * ∑ i, y i) ∂(Measure.pi fun _ : ι => μ) = |s| ^ r := by
    rw [integral_sub (integrable_const _) ((integrable_finsetSum _ fun i _ => hcoord i).const_mul c),
      integral_const_mul, integral_finsetSum _ fun i _ => hcoord i]
    simp [hcoord0]
  calc ENNReal.ofReal (|s| ^ r) = ENNReal.ofReal (∫ y, (|s| ^ r - c * ∑ i, y i) ∂(Measure.pi fun _ : ι => μ)) := by
        rw [hval]
    _ ≤ ∫⁻ y, ENNReal.ofReal (|s| ^ r - c * ∑ i, y i) ∂(Measure.pi fun _ : ι => μ) :=
        ofReal_integral_le hint2
    _ ≤ _ := lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hc _)

end canon

section canon2
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]

def swapSel (ε : ι → Bool) (w : ι → ℝ × ℝ) : ι → ℝ × ℝ := fun i => if ε i then w i else (w i).swap

lemma measurable_swapSel (ε : ι → Bool) : Measurable (swapSel ε) := by
  rw [measurable_pi_iff]; intro i
  by_cases h : ε i
  · simp only [swapSel, h, if_true]; exact measurable_pi_apply i
  · simp only [swapSel, h]; exact measurable_swap.comp (measurable_pi_apply i)

lemma map_swapSel (ε : ι → Bool) :
    (Measure.pi fun _ : ι => μ.prod μ).map (swapSel ε) = Measure.pi fun _ : ι => μ.prod μ := by
  set f : ι → ℝ × ℝ → ℝ × ℝ := fun i => if ε i then id else Prod.swap with hf
  have hfm : ∀ i, Measurable (f i) := by
    intro i; simp only [hf]; split_ifs
    · exact measurable_id
    · exact measurable_swap
  have h : swapSel ε = fun w i => f i (w i) := by
    funext w i; simp only [swapSel, hf]; split_ifs <;> rfl
  have : ∀ i, IsProbabilityMeasure ((μ.prod μ).map (f i)) :=
    fun i => Measure.isProbabilityMeasure_map (hfm i).aemeasurable
  rw [h, Measure.pi_map_pi (fun i => (hfm i).aemeasurable)]
  congr 1; funext i
  simp only [hf]; split_ifs
  · exact Measure.map_id
  · exact Measure.prod_swap

lemma power_mean (z : ι → ℝ) (p : ℝ) (hp : 1 ≤ p) (hk : 0 < Fintype.card ι) :
    (∑ i, z i ^ 2) ^ p ≤ (Fintype.card ι : ℝ) ^ (p - 1) * ∑ i, (z i ^ 2) ^ p := by
  set k : ℝ := (Fintype.card ι : ℝ) with hkdef
  have hk0 : 0 < k := by simp only [hkdef]; exact_mod_cast hk
  have := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ) (fun _ => 1 / k)
    (fun i => z i ^ 2) (fun i _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hkdef]; field_simp)
    (fun i _ => sq_nonneg _) hp
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_rpow (by positivity)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)] at this
  rw [rpow_sub_one hk0.ne']
  have hkp : 0 < k ^ p := by positivity
  rw [div_rpow zero_le_one hk0.le, one_rpow] at this
  have h2 : (∑ i, z i ^ 2) ^ p ≤ k ^ p * (1 / k * ∑ i, (z i ^ 2) ^ p) := by
    have := mul_le_mul_of_nonneg_left this hkp.le
    rwa [← mul_assoc, mul_one_div_cancel hkp.ne', one_mul] at this
  calc (∑ i, z i ^ 2) ^ p ≤ k ^ p * (1 / k * ∑ i, (z i ^ 2) ^ p) := h2
    _ = k ^ p / k * ∑ i, (z i ^ 2) ^ p := by ring

lemma sq_rpow_half (x r : ℝ) : (x ^ 2) ^ (r / 2) = |x| ^ r := by
  rw [← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg x)]; congr 1; push_cast; ring

lemma two_point (a b r : ℝ) (hr : 1 ≤ r) : |a - b| ^ r ≤ 2 ^ (r - 1) * (|a| ^ r + |b| ^ r) := by
  have h1 : |a - b| ^ r ≤ (|a| + |b|) ^ r :=
    rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by linarith)
  have h2 := (convexOn_rpow hr).2 (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b))
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h2
  have e : |a| + |b| = 2 * (1 / 2 * |a| + 1 / 2 * |b|) := by ring
  rw [e, mul_rpow (by norm_num) (by positivity)] at h1
  rw [rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  have h3 : (2:ℝ) ^ r * (1 / 2 * |a| + 1 / 2 * |b|) ^ r ≤ 2 ^ r * (1 / 2 * |a| ^ r + 1 / 2 * |b| ^ r) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc |a - b| ^ r ≤ _ := h1
    _ ≤ _ := h3
    _ = 2 ^ r / 2 * (|a| ^ r + |b| ^ r) := by ring

end canon2

section canon3
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lintegral_pair_bound (r : ℝ) (hr : 1 ≤ r) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (|p.1 - p.2| ^ r) ∂(μ.prod μ) ≤
      ENNReal.ofReal (2 ^ r) * ∫⁻ x, ENNReal.ofReal (|x| ^ r) ∂μ := by
  have hm1 : Measurable fun x : ℝ => ENNReal.ofReal (|x| ^ r) := by fun_prop
  calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (|p.1 - p.2| ^ r) ∂(μ.prod μ)
      ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 ^ (r - 1)) *
          (ENNReal.ofReal (|p.1| ^ r) + ENNReal.ofReal (|p.2| ^ r)) ∂(μ.prod μ) := by
        refine lintegral_mono fun p => ?_
        dsimp only
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (two_point _ _ r hr)
    _ = ENNReal.ofReal (2 ^ (r - 1)) * (∫⁻ x, ENNReal.ofReal (|x| ^ r) ∂μ +
          ∫⁻ x, ENNReal.ofReal (|x| ^ r) ∂μ) := by
        rw [lintegral_const_mul (f := fun p : ℝ × ℝ => ENNReal.ofReal (|p.1| ^ r) +
            ENNReal.ofReal (|p.2| ^ r)) _ (by fun_prop),
          lintegral_add_left (f := fun p : ℝ × ℝ => ENNReal.ofReal (|p.1| ^ r)) (by fun_prop)]
        congr 2
        · rw [lintegral_prod (f := fun p : ℝ × ℝ => ENNReal.ofReal (|p.1| ^ r))
            (hm1.comp measurable_fst).aemeasurable]; simp
        · rw [lintegral_prod (f := fun p : ℝ × ℝ => ENNReal.ofReal (|p.2| ^ r))
            (hm1.comp measurable_snd).aemeasurable]; simp
    _ = ENNReal.ofReal (2 ^ r) * ∫⁻ x, ENNReal.ofReal (|x| ^ r) ∂μ := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]; field_simp

theorem mz_canon (hint : Integrable (fun x : ℝ => x) μ) (hmean : ∫ x, x ∂μ = 0) (r : ℝ)
    (hr : 2 ≤ r) :
    ∫⁻ x, ENNReal.ofReal (|∑ i, x i| ^ r) ∂(Measure.pi fun _ : ι => μ) ≤
      ENNReal.ofReal (2 * (r / exp 1) ^ (r / 2) * 2 ^ r * (Fintype.card ι : ℝ) ^ (r / 2)) *
        ∫⁻ x, ENNReal.ofReal (|x| ^ r) ∂μ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hk | hk
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
    simp [zero_rpow (by linarith : r ≠ 0)]
  set M := ∫⁻ x, ENNReal.ofReal (|x| ^ r) ∂μ with hM
  set k : ℝ := (Fintype.card ι : ℝ) with hkdef
  have hk0 : 0 < k := by simp only [hkdef]; exact_mod_cast hk
  set c : ℝ := 2 * (r / exp 1) ^ (r / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set G : (ι → ℝ × ℝ) → ENNReal := fun w => ENNReal.ofReal (|∑ i, ((w i).1 - (w i).2)| ^ r) with hG
  have hGm : Measurable G := by simp only [hG]; fun_prop
  have hstep1 : ∫⁻ x, ENNReal.ofReal (|∑ i, x i| ^ r) ∂(Measure.pi fun _ : ι => μ) ≤
      ∫⁻ w, G w ∂(Measure.pi fun _ : ι => μ.prod μ) := by
    have hFm : Measurable fun p : (ι → ℝ) × (ι → ℝ) =>
        ENNReal.ofReal (|∑ i, p.1 i - ∑ i, p.2 i| ^ r) := by fun_prop
    calc ∫⁻ x, ENNReal.ofReal (|∑ i, x i| ^ r) ∂(Measure.pi fun _ : ι => μ)
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|∑ i, x i - ∑ i, y i| ^ r) ∂(Measure.pi fun _ : ι => μ)
            ∂(Measure.pi fun _ : ι => μ) :=
          lintegral_mono fun x => sym_step hint hmean r (by linarith) _
      _ = ∫⁻ p : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal (|∑ i, p.1 i - ∑ i, p.2 i| ^ r)
            ∂((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ)) := by
          rw [lintegral_prod _ hFm.aemeasurable]
      _ = ∫⁻ w, G w ∂(Measure.pi fun _ : ι => μ.prod μ) := by
          rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => μ) (fun _ => μ)).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          congr 1; funext w
          simp only [hG, Finset.sum_sub_distrib]
          rfl
  have hswap : ∀ ε : ι → Bool, ∫⁻ w, G (swapSel ε w) ∂(Measure.pi fun _ : ι => μ.prod μ) =
      ∫⁻ w, G w ∂(Measure.pi fun _ : ι => μ.prod μ) := fun ε => by
    rw [← lintegral_map hGm (measurable_swapSel ε), map_swapSel]
  have hGswap : ∀ ε w, G (swapSel ε w) = ENNReal.ofReal
      (|∑ i, (if ε i then ((w i).1 - (w i).2) else -((w i).1 - (w i).2))| ^ r) := by
    intro ε w; simp only [hG, swapSel]
    congr 3; apply Finset.sum_congr rfl; intro i _
    split_ifs
    · rfl
    · simp [Prod.swap]
  have hpt : ∀ w, ∑ ε : ι → Bool, G (swapSel ε w) ≤
      ENNReal.ofReal (2 ^ Fintype.card ι * (c * k ^ (r / 2 - 1))) *
        ENNReal.ofReal (∑ i, |(w i).1 - (w i).2| ^ r) := by
    intro w
    simp only [hGswap]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ε _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (khintchine_avg (fun i => (w i).1 - (w i).2) r (by linarith)).trans ?_
    have := power_mean (fun i => (w i).1 - (w i).2) (r / 2) (by linarith) hk
    simp only [sq_rpow_half] at this
    calc 2 ^ Fintype.card ι * (2 * (r / exp 1) ^ (r / 2) * (∑ i, ((w i).1 - (w i).2) ^ 2) ^ (r / 2))
        ≤ 2 ^ Fintype.card ι * (2 * (r / exp 1) ^ (r / 2) *
            (k ^ (r / 2 - 1) * ∑ i, |(w i).1 - (w i).2| ^ r)) := by gcongr
      _ = _ := by rw [hc]; ring
  have hsumz : ∫⁻ w, ENNReal.ofReal (∑ i, |(w i).1 - (w i).2| ^ r) ∂(Measure.pi fun _ : ι => μ.prod μ)
      ≤ ENNReal.ofReal (k * 2 ^ r) * M := by
    have hfi : ∀ i : ι, Measurable fun w : ι → ℝ × ℝ => ENNReal.ofReal (|(w i).1 - (w i).2| ^ r) :=
      fun i => by fun_prop
    rw [show (fun w : ι → ℝ × ℝ => ENNReal.ofReal (∑ i, |(w i).1 - (w i).2| ^ r)) =
        fun w => ∑ i, ENNReal.ofReal (|(w i).1 - (w i).2| ^ r) by
      funext w; exact ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    rw [lintegral_finsetSum _ fun i _ => hfi i]
    have hone : ∀ i : ι, ∫⁻ w, ENNReal.ofReal (|(w i).1 - (w i).2| ^ r)
        ∂(Measure.pi fun _ : ι => μ.prod μ) ≤ ENNReal.ofReal (2 ^ r) * M := by
      intro i
      rw [(measurePreserving_eval (fun _ : ι => μ.prod μ) i).lintegral_comp
        (f := fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 - p.2| ^ r)) (by fun_prop)]
      exact lintegral_pair_bound r (by linarith)
    calc ∑ i, ∫⁻ w, ENNReal.ofReal (|(w i).1 - (w i).2| ^ r) ∂(Measure.pi fun _ : ι => μ.prod μ)
        ≤ ∑ _i : ι, ENNReal.ofReal (2 ^ r) * M := Finset.sum_le_sum fun i _ => hone i
      _ = ENNReal.ofReal (k * 2 ^ r) * M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_mul hk0.le, hkdef, ENNReal.ofReal_natCast]
  have h2k : (2:ENNReal) ^ Fintype.card ι * ∫⁻ w, G w ∂(Measure.pi fun _ : ι => μ.prod μ) =
      ∫⁻ w, ∑ ε : ι → Bool, G (swapSel ε w) ∂(Measure.pi fun _ : ι => μ.prod μ) := by
    rw [lintegral_finsetSum (f := fun ε w => G (swapSel ε w)) _
      (fun ε _ => hGm.comp (measurable_swapSel ε))]
    simp only [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast; ring
  have hmain : (2:ENNReal) ^ Fintype.card ι * ∫⁻ w, G w ∂(Measure.pi fun _ : ι => μ.prod μ) ≤
      (2:ENNReal) ^ Fintype.card ι * (ENNReal.ofReal (c * 2 ^ r * k ^ (r / 2)) * M) := by
    rw [h2k]
    calc ∫⁻ w, ∑ ε : ι → Bool, G (swapSel ε w) ∂(Measure.pi fun _ : ι => μ.prod μ)
        ≤ ∫⁻ w, ENNReal.ofReal (2 ^ Fintype.card ι * (c * k ^ (r / 2 - 1))) *
            ENNReal.ofReal (∑ i, |(w i).1 - (w i).2| ^ r) ∂(Measure.pi fun _ : ι => μ.prod μ) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ Fintype.card ι * (c * k ^ (r / 2 - 1))) *
            ∫⁻ w, ENNReal.ofReal (∑ i, |(w i).1 - (w i).2| ^ r) ∂(Measure.pi fun _ : ι => μ.prod μ) := by
          rw [lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal (2 ^ Fintype.card ι * (c * k ^ (r / 2 - 1))) *
            (ENNReal.ofReal (k * 2 ^ r) * M) := by gcongr
      _ = (2:ENNReal) ^ Fintype.card ι * (ENNReal.ofReal (c * 2 ^ r * k ^ (r / 2)) * M) := by
          have hkk : k ^ (r / 2) = k ^ (r / 2 - 1) * k := by
            rw [← rpow_add_one hk0.ne']; ring_nf
          have hreal : 2 ^ Fintype.card ι * (c * k ^ (r / 2 - 1)) * (k * 2 ^ r) =
              2 ^ Fintype.card ι * (c * 2 ^ r * k ^ (r / 2)) := by rw [hkk]; ring
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hreal,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat, mul_assoc]
  have hcancel := (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp hmain
  calc _ ≤ ∫⁻ w, G w ∂(Measure.pi fun _ : ι => μ.prod μ) := hstep1
    _ ≤ _ := hcancel
    _ = _ := by rw [hc]

end canon3

lemma const_le (r : ℝ) (hr : 2 ≤ r) :
    2 * (r / exp 1) ^ (r / 2) * 2 ^ r ≤ (43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r := by
  have hr0 : 0 ≤ r := by linarith
  have h1 : (r / exp 1) ^ (r / 2) ≤ (r ^ ((1 : ℝ) / 2)) ^ r := by
    rw [← rpow_mul hr0]
    calc (r / exp 1) ^ (r / 2) ≤ r ^ (r / 2) :=
          rpow_le_rpow (by positivity) (div_le_self hr0 (one_le_exp zero_le_one)) (by positivity)
      _ = r ^ (1 / 2 * r) := by ring_nf
  have h2 : (2 : ℝ) ≤ 2 ^ r := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ r := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc 2 * (r / exp 1) ^ (r / 2) * 2 ^ r ≤ 2 ^ r * (r ^ ((1 : ℝ) / 2)) ^ r * 2 ^ r := by
        gcongr
    _ = (2 * 2 * r ^ ((1 : ℝ) / 2)) ^ r := by
        rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ (43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r := by
        gcongr; norm_num

end MZAux

open MZAux in
theorem solution {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (i₀ : ι) (hid : ∀ i, P.map (X i) = P.map (X i₀)) (hint : Integrable (X i₀) P)
    (hmean : ∫ ω, X i₀ ω ∂P = 0) (r : ℝ) (hr : 2 ≤ r)
    (hmom : ∫⁻ ω, ENNReal.ofReal (|X i₀ ω| ^ r) ∂P < ⊤) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ r) ∂P ≤
      ENNReal.ofReal ((43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (Fintype.card ι : ℝ) ^ (r / 2)) *
        ∫⁻ ω, ENNReal.ofReal (|X i₀ ω| ^ r) ∂P := by
  classical
  set μ := P.map (X i₀) with hμ
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hXm i₀).aemeasurable
  have hlaw : P.map (fun ω i => X i ω) = Measure.pi (fun _ : ι => μ) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hXm i).aemeasurable)).mp hind]
    congr 1; funext i; exact hid i
  have hjm : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ hXm
  have hintμ : Integrable (fun x : ℝ => x) μ :=
    (integrable_map_measure aestronglyMeasurable_id (hXm i₀).aemeasurable).mpr hint
  have hmeanμ : ∫ x, x ∂μ = 0 := by
    rw [hμ, integral_map (f := fun x : ℝ => x) (hXm i₀).aemeasurable
      measurable_id'.aestronglyMeasurable]; exact hmean
  have hL : ∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω| ^ r) ∂P =
      ∫⁻ x, ENNReal.ofReal (|∑ i, x i| ^ r) ∂(Measure.pi fun _ : ι => μ) := by
    rw [← hlaw, lintegral_map (by fun_prop) hjm]
  have hR : ∫⁻ ω, ENNReal.ofReal (|X i₀ ω| ^ r) ∂P = ∫⁻ x, ENNReal.ofReal (|x| ^ r) ∂μ := by
    rw [hμ, lintegral_map (by fun_prop) (hXm i₀)]
  rw [hL, hR]
  refine (mz_canon hintμ hmeanμ r hr).trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact mul_le_mul_of_nonneg_right (const_le r hr) (by positivity)
