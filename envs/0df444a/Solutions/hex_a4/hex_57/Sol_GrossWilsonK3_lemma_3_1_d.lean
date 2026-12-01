-- Prove2me | solution 1 for GrossWilsonK3.lemma_3_1_d
-- status  : ACCEPTED   (prove)
-- author  : @sideart314
-- created : 2026-11-30T20:58:41.765082+00:00
-- url     : https://prove2.me/submissions/9b633e84-68c5-49a6-9751-901edfa0c26f

import Mathlib
import Definitions.hex_01.hex_54.Def_GrossWilsonK3_OoguriVafa
import Theorems.hex_4b.hex_f7.Thm_GrossWilsonK3_lemma_3_1_a
import Theorems.hex_b4.hex_58.Thm_GrossWilsonK3_lemma_3_1_b

open Filter Real MeasureTheory Set Metric

namespace GrossWilsonK3.L31d


lemma self_le_cosh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.cosh t :=
  (Real.self_le_sinh_iff.2 ht).trans (Real.sinh_lt_cosh t).le

lemma integrableOn_K0 {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * Real.cosh t)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hx).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  nlinarith [self_le_cosh ht.le]

lemma besselK0_le {x0 x : ℝ} (h0 : 0 < x0) (h : x0 ≤ x) :
    besselK0 x ≤ Real.exp (-(x - x0)) * besselK0 x0 := by
  unfold besselK0
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_K0 (by linarith))
    ((integrableOn_K0 h0).const_mul _) measurableSet_Ioi fun t _ => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.one_le_cosh t))]

lemma besselK0_nonneg (x : ℝ) : 0 ≤ besselK0 x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma summable_exp_abs {α : ℝ} (hα : 0 < α) (C : ℝ) :
    Summable (fun m : ℤ => C * Real.exp (-(α * |(m : ℝ)|))) := by
  apply Summable.mul_left
  have hg : Summable (fun n : ℕ => Real.exp (-α) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.2 (show -α < 0 by linarith))
  apply Summable.of_nat_of_neg
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    ring


lemma norm_cexp_phase {ε : ℝ} (u : ℝ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * m * u / ε)‖ = 1 := by
  have : (2 * π * Complex.I * m * u / ε : ℂ) = ((2 * π * m * u / ε : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- For `x ≥ 1` and `m ≠ 0`: `K₀(x|m|) ≤ K₀(1) e² e^{-|m|} e^{-x}`. -/
lemma K0_tail {x : ℝ} (hx : 1 ≤ x) {m : ℤ} (hm : m ≠ 0) :
    besselK0 (x * |(m : ℝ)|) ≤
      besselK0 1 * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) * Real.exp (-x) := by
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h := besselK0_le one_pos (by nlinarith : (1 : ℝ) ≤ x * |(m : ℝ)|)
  have he : Real.exp (-(x * |(m : ℝ)| - 1)) ≤
      Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hm1)]
  calc besselK0 (x * |(m : ℝ)|) ≤ Real.exp (-(x * |(m : ℝ)| - 1)) * besselK0 1 := h
    _ ≤ (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)) * Real.exp (-x)) * besselK0 1 :=
        mul_le_mul_of_nonneg_right he (besselK0_nonneg 1)
    _ = _ := by ring


/-- The Bessel-series estimate behind Lemma 3.1(c), valid whenever `2π|y|/ε ≥ 1`. -/
lemma decay (ε : ℝ) (hε : 0 < ε) (p : E3) (hp : p ∈ ovDomain ε) (hx : 1 ≤ 2 * π * yNorm p / ε) :
    |ovV0 ε p + 1 / (4 * π * ε) * Real.log (yNorm p ^ 2)| ≤
      besselK0 1 * (∑' m : ℤ, Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) / (2 * π) / ε *
        Real.exp (-2 * π * yNorm p / ε) := by
  have hρ : 0 < yNorm p := by
    rcases (Real.sqrt_nonneg (p 1 ^ 2 + p 2 ^ 2)).eq_or_lt with h | h
    · exfalso
      have h0 : yNorm p = 0 := h.symm
      rw [h0, mul_zero, zero_div] at hx
      linarith
    · exact h
  have hb := lemma_3_1_b ε hε p hp hρ.ne'
  set f : ℤ → ℂ := fun m => if m = 0 then 0 else
    ((1 / (2 * π * ε) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * p 0 / ε) *
      ((besselK0 (2 * π * |(m : ℝ)| * yNorm p / ε) : ℝ) : ℂ) with hf
  have hS : ((ovV0 ε p + 1 / (4 * π * ε) * Real.log (yNorm p ^ 2) : ℝ) : ℂ) = ∑' m, f m := by
    rw [Complex.ofReal_add, hb]
    push_cast
    ring
  set B : ℝ := 1 / (2 * π * ε) * besselK0 1 * Real.exp (-(2 * π * yNorm p / ε)) with hB
  have hfn : ∀ m, ‖f m‖ ≤ B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) := by
    intro m
    by_cases hm : m = 0
    · simp only [hf, hm, if_true, norm_zero]
      have := besselK0_nonneg 1
      positivity
    · simp only [hf, hm, if_false]
      rw [norm_mul, norm_mul, norm_cexp_phase, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
        abs_of_nonneg (besselK0_nonneg _), mul_one]
      have hxm : 2 * π * |(m : ℝ)| * yNorm p / ε = (2 * π * yNorm p / ε) * |(m : ℝ)| := by ring
      rw [hxm]
      calc 1 / (2 * π * ε) * besselK0 ((2 * π * yNorm p / ε) * |(m : ℝ)|)
          ≤ 1 / (2 * π * ε) * (besselK0 1 * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) *
              Real.exp (-(2 * π * yNorm p / ε))) :=
            mul_le_mul_of_nonneg_left (K0_tail hx hm) (by positivity)
        _ = B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) := by rw [hB]; ring
  have hsum : Summable (fun m : ℤ => B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)))) :=
    (summable_exp_abs one_pos (Real.exp 2)).mul_left B
  have hnorm : Summable (fun m => ‖f m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hfn hsum
  calc |ovV0 ε p + 1 / (4 * π * ε) * Real.log (yNorm p ^ 2)| = ‖∑' m, f m‖ := by
        rw [← hS, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑' m, ‖f m‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℤ, B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) :=
        Summable.tsum_le_tsum hfn hnorm hsum
    _ = B * ∑' m : ℤ, Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)) := tsum_mul_left
    _ = _ := by
        rw [hB, show -2 * π * yNorm p / ε = -(2 * π * yNorm p / ε) by ring]
        field_simp

lemma sqrt_arg_pos {ε : ℝ} {p : E3} (hp : p ∈ ovDomain ε) (n : ℤ) :
    0 < (p 0 + n * ε) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rcases (by positivity : 0 ≤ (p 0 + n * ε) ^ 2 + p 1 ^ 2 + p 2 ^ 2).eq_or_lt with h | h
  · exfalso
    have h0 : p 0 + n * ε = 0 := by nlinarith [sq_nonneg (p 0 + n * ε), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0 + n * ε), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 0 + n * ε), sq_nonneg (p 1), sq_nonneg (p 2)]
    exact hp.2 ⟨h1, h2, -n, by push_cast; linarith⟩
  · exact h

/-- `V₀` decreases as `|y|` grows with `u` fixed: every term of `T_j` does. -/
lemma V0_mono {ε : ℝ}
    (H : TendstoLocallyUniformlyOn (fun j : ℕ => ovPartialSum ε j) (ovV0 ε) atTop (ovDomain ε))
    {p q : E3} (hp : p ∈ ovDomain ε) (hq : q ∈ ovDomain ε) (h0 : p 0 = q 0)
    (hle : p 1 ^ 2 + p 2 ^ 2 ≤ q 1 ^ 2 + q 2 ^ 2) : ovV0 ε q ≤ ovV0 ε p := by
  refine le_of_tendsto_of_tendsto' (H.tendsto_at hq) (H.tendsto_at hp) fun j => ?_
  unfold ovPartialSum
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
  refine sub_le_sub_right (one_div_le_one_div_of_le (Real.sqrt_pos.2 (sqrt_arg_pos hp n))
    (Real.sqrt_le_sqrt ?_)) _
  rw [h0]
  linarith

end GrossWilsonK3.L31d

set_option maxHeartbeats 1000000 in
open GrossWilsonK3 GrossWilsonK3.L31d in
/-- Gross–Wilson, Lemma 3.1(d). -/
theorem solution (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1) (f : ℂ → ℝ)
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball 0 r))
    (hfc : ContinuousOn f (Metric.closedBall 0 r))
    (hpos : ∀ y : ℂ, 0 < ‖y‖ → ‖y‖ ≤ r → 0 < f y - 1 / (4 * π) * Real.log (‖y‖ ^ 2)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ p ∈ ovDomain ε, yNorm p < r → 0 < ovV0 ε p + f ⟨p 1, p 2⟩ / ε := by
  have hpi : 0 < π := Real.pi_pos
  -- a bound for `f` on the closed disc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hfc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hr0.le))
  have hfM : ∀ y ∈ closedBall (0 : ℂ) r, -M ≤ f y := fun y hy => by
    have := hM y hy
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (f y)]
  -- the constant of the Bessel estimate
  set C : ℝ := besselK0 1 * (∑' m : ℤ, Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) / (2 * π) with hC
  have hC0 : 0 ≤ C := by
    have h1 := besselK0_nonneg 1
    have h2 : 0 ≤ ∑' m : ℤ, Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)) :=
      tsum_nonneg fun m => by positivity
    positivity
  -- the radius `r₀` where `g ≥ C + 1` inside
  set r₀ : ℝ := min (r / 2) (Real.exp (-(2 * π * (C + M + 1)))) with hr₀
  have hr₀pos : 0 < r₀ := lt_min (by linarith) (Real.exp_pos _)
  have hr₀r : r₀ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlogr₀ : Real.log (r₀ ^ 2) ≤ -(4 * π * (C + M + 1)) := by
    rw [Real.log_pow]
    have := Real.log_le_log hr₀pos (min_le_right (r / 2) (Real.exp (-(2 * π * (C + M + 1)))))
    rw [Real.log_exp] at this
    push_cast
    linarith
  -- the minimum `m` of `g` on the annulus `r₀ ≤ |y| ≤ r`
  set g : ℂ → ℝ := fun y => f y - 1 / (4 * π) * Real.log (‖y‖ ^ 2) with hg
  set A : Set ℂ := {y | r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ r} with hA
  have hAsub : A ⊆ closedBall (0 : ℂ) r := fun y hy => mem_closedBall_zero_iff.2 hy.2
  have hAc : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) hAsub
  have hAne : A.Nonempty := ⟨(r₀ : ℂ), by
    simp only [hA, Set.mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀pos]
    exact ⟨le_rfl, hr₀r.le⟩⟩
  have hgc : ContinuousOn g A := by
    refine (hfc.mono hAsub).sub (continuousOn_const.mul ?_)
    refine Real.continuousOn_log.comp (continuous_norm.pow 2).continuousOn fun y hy => ?_
    have : 0 < ‖y‖ := lt_of_lt_of_le hr₀pos hy.1
    exact (pow_pos this 2).ne'
  obtain ⟨y₀, hy₀A, hy₀min⟩ := hAc.exists_isMinOn hAne hgc
  set m : ℝ := g y₀ with hm_def
  have hm : 0 < m := hpos y₀ (lt_of_lt_of_le hr₀pos hy₀A.1) hy₀A.2
  have hgm : ∀ y ∈ A, m ≤ g y := fun y hy => hy₀min hy
  -- the threshold
  set δ : ℝ := Real.exp (-(2 * π * (C + M + 1))) with hδ
  have hδpos : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine ⟨min (2 * π * δ) (2 * π * r₀ * m / (C + 1)), lt_min (by positivity) (by positivity),
    fun ε hε hεlt p hp hyr => ?_⟩
  have hε1 : ε < 2 * π * δ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε2 : ε < 2 * π * r₀ * m / (C + 1) := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hεδ : ε / (2 * π) < δ := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hε2π : ε / (2 * π) < 1 := lt_of_lt_of_le hεδ hδ1
  set y : ℂ := ⟨p 1, p 2⟩ with hy
  have hny : ‖y‖ = yNorm p := by
    rw [Complex.norm_def, Complex.normSq_mk, yNorm]
    congr 1
    ring
  have hyball : y ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hny]; exact hyr.le
  have hfy := hfM y hyball
  have hy2 : yNorm p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
  suffices hmain : 0 < ε * ovV0 ε p + f y by
    have : ε * (ovV0 ε p + f y / ε) = ε * ovV0 ε p + f y := by field_simp
    have h2 : 0 < ε * (ovV0 ε p + f y / ε) := by rw [this]; exact hmain
    exact pos_of_mul_pos_right h2 hε.le
  rcases le_or_gt (yNorm p) (ε / (2 * π)) with hsmall | hbig
  · -- `|y| ≤ ε/2π`: compare with the point at distance `ε/2π`
    set q : E3 := WithLp.toLp 2 ![p 0, ε / (2 * π), 0] with hq_def
    have hq0 : q 0 = p 0 := rfl
    have hq1 : q 1 = ε / (2 * π) := rfl
    have hq2 : q 2 = 0 := rfl
    have hεpos : 0 < ε / (2 * π) := by positivity
    have hq : q ∈ ovDomain ε := by
      refine ⟨?_, ?_⟩
      · show q 1 ^ 2 + q 2 ^ 2 < 1
        rw [hq1, hq2]; nlinarith
      · rintro ⟨h1, -, -⟩
        rw [hq1] at h1
        linarith
    have hyq : yNorm q = ε / (2 * π) := by
      rw [yNorm, hq1, hq2]
      rw [show (ε / (2 * π)) ^ 2 + (0 : ℝ) ^ 2 = (ε / (2 * π)) ^ 2 by ring]
      exact Real.sqrt_sq hεpos.le
    have hmono : ovV0 ε q ≤ ovV0 ε p := by
      refine V0_mono (lemma_3_1_a ε hε).1 hp hq hq0.symm ?_
      rw [hq1, hq2, ← hy2]
      have h' : yNorm p ^ 2 ≤ (ε / (2 * π)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsmall 2
      linarith [h', sq_nonneg (0 : ℝ)]
    have hx : 1 ≤ 2 * π * yNorm q / ε := by
      rw [hyq]; field_simp; rfl
    have hdq := decay ε hε q hq hx
    rw [hyq] at hdq
    have he1 : Real.exp (-2 * π * (ε / (2 * π)) / ε) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : -2 * π * (ε / (2 * π)) / ε = -1 := by field_simp
      rw [this]; norm_num)
    have hlog : Real.log ((ε / (2 * π)) ^ 2) < -(4 * π * (C + M + 1)) := by
      rw [Real.log_pow]
      have := Real.log_lt_log hεpos hεδ
      rw [hδ, Real.log_exp] at this
      push_cast
      linarith
    set L := Real.log ((ε / (2 * π)) ^ 2)
    have hq_lower : -(C / ε) - 1 / (4 * π * ε) * L ≤ ovV0 ε q := by
      have h1 := neg_abs_le (ovV0 ε q + 1 / (4 * π * ε) * L)
      have h2 : C / ε * Real.exp (-2 * π * (ε / (2 * π)) / ε) ≤ C / ε :=
        mul_le_of_le_one_right (by positivity) he1
      linarith
    have hL : C + M + 1 < -L / (4 * π) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hεq : ε * (-(C / ε) - 1 / (4 * π * ε) * L) = -C + -L / (4 * π) := by
      field_simp; ring
    have := mul_le_mul_of_nonneg_left (hq_lower.trans hmono) hε.le
    rw [hεq] at this
    linarith
  · -- `|y| > ε/2π`: the Bessel estimate applies at `p`
    have hρ : 0 < yNorm p := lt_trans (by positivity) hbig
    have hx : 1 ≤ 2 * π * yNorm p / ε := by
      rw [le_div_iff₀ hε]
      rw [div_lt_iff₀ (by positivity)] at hbig
      linarith
    have hd := decay ε hε p hp hx
    set X := 2 * π * yNorm p / ε with hX
    have hexpX : Real.exp (-2 * π * yNorm p / ε) = Real.exp (-X) := by
      rw [hX]; congr 1; ring
    rw [hexpX] at hd
    set ℓ := Real.log (yNorm p ^ 2)
    have hlow : -(1 / (4 * π)) * ℓ - C * Real.exp (-X) ≤ ε * ovV0 ε p := by
      have h1 := neg_abs_le (ovV0 ε p + 1 / (4 * π * ε) * ℓ)
      have h2 : -(C / ε * Real.exp (-X)) ≤ ovV0 ε p + 1 / (4 * π * ε) * ℓ := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      have e1 : ε * -(C / ε * Real.exp (-X)) = -(C * Real.exp (-X)) := by field_simp
      have e2 : ε * (ovV0 ε p + 1 / (4 * π * ε) * ℓ) = ε * ovV0 ε p + 1 / (4 * π) * ℓ := by
        field_simp
      rw [e1, e2] at h3
      linarith
    have hgy : g y = f y - 1 / (4 * π) * ℓ := by simp only [hg, hny]; rfl
    have hexp_le : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rcases lt_or_ge (yNorm p) r₀ with hin | hout
    · -- `ε/2π < |y| < r₀`
      have hℓ : ℓ ≤ Real.log (r₀ ^ 2) :=
        Real.log_le_log (by positivity) (pow_le_pow_left₀ hρ.le hin.le 2)
      have h4 : C + M + 1 ≤ -(1 / (4 * π)) * ℓ := by
        have : C + M + 1 ≤ -ℓ / (4 * π) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        calc C + M + 1 ≤ -ℓ / (4 * π) := this
          _ = -(1 / (4 * π)) * ℓ := by ring
      have h5 : C * Real.exp (-X) ≤ C := mul_le_of_le_one_right hC0 hexp_le
      linarith
    · -- `r₀ ≤ |y| < r`
      have hyA : y ∈ A := ⟨by rw [hny]; exact hout, by rw [hny]; exact hyr.le⟩
      have hgy' := hgm y hyA
      rw [hgy] at hgy'
      -- `C e^{-X} < m`
      have hXpos : 0 < X := by positivity
      have hXε : X * ε = 2 * π * yNorm p := by rw [hX]; field_simp
      have h1 : Real.exp (-X) * (1 + X) ≤ 1 := by
        have := Real.add_one_le_exp X
        rw [Real.exp_neg]
        rw [inv_mul_le_iff₀ (Real.exp_pos X)]
        linarith
      have h2 : (C + 1) * ε < 2 * π * r₀ * m := by
        rw [lt_div_iff₀ (by positivity)] at hε2; linarith
      have h3 : 2 * π * r₀ * m ≤ m * (X * ε) := by
        rw [hXε]
        have h2π : 2 * π * r₀ ≤ 2 * π * yNorm p :=
          mul_le_mul_of_nonneg_left hout (by positivity)
        calc 2 * π * r₀ * m = m * (2 * π * r₀) := by ring
          _ ≤ m * (2 * π * yNorm p) := mul_le_mul_of_nonneg_left h2π hm.le
      have h4 : (C + 1) * Real.exp (-X) * (X * ε) ≤ (C + 1) * ε := by
        have : Real.exp (-X) * X ≤ 1 := by
          have he := Real.exp_pos (-X)
          linarith [h1, show Real.exp (-X) * (1 + X) = Real.exp (-X) + Real.exp (-X) * X by ring]
        have hC1 : 0 ≤ C + 1 := by linarith
        calc (C + 1) * Real.exp (-X) * (X * ε) = (C + 1) * ε * (Real.exp (-X) * X) := by ring
          _ ≤ (C + 1) * ε * 1 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = (C + 1) * ε := by ring
      have h5 : (C + 1) * Real.exp (-X) < m := by
        have hXε0 : 0 < X * ε := by positivity
        by_contra hcon
        push_neg at hcon
        have := mul_le_mul_of_nonneg_right hcon hXε0.le
        exact lt_irrefl _ (lt_of_le_of_lt (this.trans h4) (h2.trans_le h3))
      have h6 : C * Real.exp (-X) ≤ (C + 1) * Real.exp (-X) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      linarith [hlow, hgy', h5, h6]
