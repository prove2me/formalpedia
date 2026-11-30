-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Aux.cosZeta_one_eq_neg_log
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:10:23.541477+00:00
-- url     : https://prove2.me/submissions/2565ecfe-8287-4d5a-99d8-c3398d21d22b

import Mathlib

set_option autoImplicit false

open Complex Filter Topology Finset

namespace CKKSAux_cz

lemma sbp (c : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, c n * (w n : ℂ) =
      (∑ i ∈ range N, c i) * (w N : ℂ) +
        ∑ n ∈ range N, (∑ i ∈ range (n + 1), c i) * ((w n - w (n + 1) : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun n => (∑ i ∈ range (n + 1), c i) * _),
      sum_range_succ c N]
    push_cast; ring

/-- weights `(n+1)^(-σ)` -/
noncomputable def w (σ : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-σ)

lemma w_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ w σ n := by
  unfold w; positivity

lemma w_anti (σ : ℝ) (hσ : 0 ≤ σ) (n : ℕ) : w σ (n + 1) ≤ w σ n := by
  unfold w
  push_cast
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

lemma w_le (σ : ℝ) (hσ : 1 ≤ σ) (n : ℕ) : w σ n ≤ 1 / ((n : ℝ) + 1) := by
  unfold w
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  calc ((n : ℝ) + 1) ^ (-σ) ≤ ((n : ℝ) + 1) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = 1 / ((n : ℝ) + 1) := by rw [Real.rpow_neg_one, one_div]

lemma w_diff_le (σ : ℝ) (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) :
    w σ n - w σ (n + 1) ≤ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  unfold w
  set a : ℝ := (n : ℝ) + 1 with ha
  have hb : ((n + 1 : ℕ) : ℝ) + 1 = a + 1 := by push_cast; ring
  rw [hb]
  have ha0 : 0 < a := by positivity
  have ha1 : 1 ≤ a := by have := n.cast_nonneg (α := ℝ); linarith
  set t : ℝ := a / (a + 1) with ht
  have hbern : 1 + σ * (t - 1) ≤ t ^ σ := by
    have h := one_add_mul_self_le_rpow_one_add (s := t - 1) (p := σ) ?_ hσ1
    · simpa using h
    · rw [ht]; have : 0 ≤ a / (a + 1) := by positivity
      linarith
  have htσ : t ^ σ = a ^ σ / (a + 1) ^ σ := Real.div_rpow ha0.le (by linarith) σ
  have hapos : 0 < a ^ σ := Real.rpow_pos_of_pos ha0 σ
  have hbpos : 0 < (a + 1) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
  have haσ : a ≤ a ^ σ := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ a ^ σ := Real.rpow_le_rpow_of_exponent_le ha1 hσ1
  rw [Real.rpow_neg ha0.le, Real.rpow_neg (by linarith)]
  -- (a^σ)⁻¹ - (b^σ)⁻¹ = (a^σ)⁻¹ (1 - t^σ)
  have key : (a ^ σ)⁻¹ - ((a + 1) ^ σ)⁻¹ = (a ^ σ)⁻¹ * (1 - t ^ σ) := by
    rw [htσ]; field_simp
  rw [key]
  have h1t : 1 - t ^ σ ≤ σ * (1 - t) := by linarith
  have h1t' : 1 - t = 1 / (a + 1) := by rw [ht]; field_simp; ring
  have hinv : (a ^ σ)⁻¹ ≤ a⁻¹ := inv_anti₀ ha0 haσ
  have hnn : 0 ≤ σ * (1 - t) := by rw [h1t']; positivity
  calc (a ^ σ)⁻¹ * (1 - t ^ σ) ≤ (a ^ σ)⁻¹ * (σ * (1 - t)) :=
        mul_le_mul_of_nonneg_left h1t (by positivity)
    _ ≤ a⁻¹ * (σ * (1 - t)) := mul_le_mul_of_nonneg_right hinv hnn
    _ ≤ a⁻¹ * (2 * (1 - t)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right hσ2; rw [h1t']; positivity
    _ = 2 / (a * ((n : ℝ) + 2)) := by
        rw [h1t', show (n : ℝ) + 2 = a + 1 by rw [ha]; ring]; field_simp


lemma summable_bound : Summable (fun n : ℕ => 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  refine (h.mul_left 2).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

section
variable (z : ℂ)

/-- partial sums `A k = ∑_{i<k} z^(i+1)` -/
noncomputable def A (k : ℕ) : ℂ := ∑ i ∈ range k, z ^ (i + 1)

lemma A_bound (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (k : ℕ) : ‖A z k‖ ≤ 2 / ‖z - 1‖ := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have : A z k = z * ((z ^ k - 1) / (z - 1)) := by
    unfold A; rw [← geom_sum_eq hz1, mul_sum]; congr 1 with i; ring
  rw [this, norm_mul, hz, one_mul, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc ‖z ^ k - 1‖ ≤ ‖z ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz]; norm_num

/-- the summed-by-parts series -/
noncomputable def G (σ : ℝ) : ℂ := ∑' n : ℕ, A z (n + 1) * ((w σ n - w σ (n + 1) : ℝ) : ℂ)

lemma term_bound (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (σ : ℝ) (hσ : σ ∈ Set.Icc (1 : ℝ) 2) (n : ℕ) :
    ‖A z (n + 1) * ((w σ n - w σ (n + 1) : ℝ) : ℂ)‖ ≤
      2 / ‖z - 1‖ * (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (w_anti σ (by linarith [hσ.1]) n))]
  exact mul_le_mul (A_bound z hz hz1 _) (w_diff_le σ hσ.1 hσ.2 n)
    (sub_nonneg.2 (w_anti σ (by linarith [hσ.1]) n)) (by positivity)

lemma G_tendsto (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (σ : ℝ) (hσ : σ ∈ Set.Icc (1 : ℝ) 2) :
    Tendsto (fun N => ∑ n ∈ range N, z ^ (n + 1) * (w σ n : ℂ)) atTop (𝓝 (G z σ)) := by
  have hs : Summable (fun n : ℕ => A z (n + 1) * ((w σ n - w σ (n + 1) : ℝ) : ℂ)) :=
    Summable.of_norm_bounded (summable_bound.mul_left (2 / ‖z - 1‖)) (term_bound z hz hz1 σ hσ)
  have h2 := hs.hasSum.tendsto_sum_nat
  have h1 : Tendsto (fun N : ℕ => A z N * (w σ N : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hw : Tendsto (fun N : ℕ => 2 / ‖z - 1‖ * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 / ‖z - 1‖)
      simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w_nonneg σ N)]
    exact mul_le_mul (A_bound z hz hz1 N) (w_le σ hσ.1 N) (w_nonneg σ N) (by positivity)
  have := h1.add h2
  rw [zero_add] at this
  refine this.congr (fun N => ?_)
  rw [sbp (fun n => z ^ (n + 1)) (w σ) N]
  rfl

lemma G_continuousOn (hz : ‖z‖ = 1) (hz1 : z ≠ 1) : ContinuousOn (G z) (Set.Icc (1 : ℝ) 2) := by
  refine continuousOn_tsum (fun n => ?_) (summable_bound.mul_left (2 / ‖z - 1‖))
    (fun n σ hσ => term_bound z hz hz1 σ hσ n)
  apply Continuous.continuousOn
  have hc : ∀ m : ℕ, Continuous (fun σ : ℝ => w σ m) := fun m =>
    continuous_const.rpow continuous_neg (fun _ => Or.inl (by positivity))
  exact (continuous_const (y := A z (n + 1))).mul
    (Complex.continuous_ofReal.comp ((hc n).sub (hc (n + 1))))

end

lemma zpow_re (x : ℝ) (n : ℕ) :
    ((Complex.exp (2 * Real.pi * Complex.I * x)) ^ (n + 1)).re =
      Real.cos (2 * Real.pi * x * ((n + 1 : ℕ) : ℝ)) := by
  rw [← Complex.exp_nat_mul]
  have : ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * x) =
      ((2 * Real.pi * x * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma term_eq (x σ : ℝ) (n : ℕ) :
    (Real.cos (2 * Real.pi * x * ((n + 1 : ℕ) : ℝ)) : ℂ) / (((n + 1 : ℕ) : ℂ) ^ (σ : ℂ)) =
      ((((Complex.exp (2 * Real.pi * Complex.I * x)) ^ (n + 1)).re * w σ n : ℝ) : ℂ) := by
  rw [zpow_re]
  unfold w
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hn]
  have : ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) = ((((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hn]; push_cast; ring_nf
  rw [this]
  push_cast
  rw [div_eq_mul_inv]

end CKKSAux_cz

open CKKSAux_cz in
theorem solution (x : ℝ) (hx : ∀ n : ℤ, x ≠ n) :
    HurwitzZeta.cosZeta (x : UnitAddCircle) 1 =
      ((-Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * x)‖ : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x) with hzdef
  have hzI : z = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    rw [hzdef]; push_cast; ring_nf
  have hz : ‖z‖ = 1 := by rw [hzI]; exact Complex.norm_exp_ofReal_mul_I _
  have hcos : Real.cos (2 * Real.pi * x) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) (fun h => ?_)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
    apply hx n
    have : (n : ℝ) * (2 * Real.pi) = x * (2 * Real.pi) := by rw [hn]; ring
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    exact (mul_right_cancel₀ h2 this).symm
  have hzre : z.re = Real.cos (2 * Real.pi * x) := by rw [hzI, Complex.exp_ofReal_mul_I_re]
  have hslit : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    simp only [Complex.sub_re, Complex.one_re, hzre]; linarith
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at hzre; simp at hzre; linarith
  have hx0 : ((x : ℝ) : UnitAddCircle) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h
    exact hx n (by rw [← hn]; simp)
  -- Step 1: for σ ∈ (1,2], cosZeta x σ = Re G σ
  have hT2 : ∀ σ : ℝ, σ ∈ Set.Ioc (1 : ℝ) 2 →
      HurwitzZeta.cosZeta (x : UnitAddCircle) (σ : ℂ) = (((G z σ).re : ℝ) : ℂ) := by
    intro σ hσ
    have hs : 1 < ((σ : ℂ)).re := by simpa using hσ.1
    have h1 := (HurwitzZeta.hasSum_nat_cosZeta x hs).tendsto_sum_nat
    have h1' := (tendsto_add_atTop_iff_nat 1).2 h1
    have h2 : Tendsto (fun N => (((∑ n ∈ range N, z ^ (n + 1) * (w σ n : ℂ)).re : ℝ) : ℂ))
        atTop (𝓝 (((G z σ).re : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp
        (G_tendsto z hz hz1 σ ⟨hσ.1.le, hσ.2⟩)
    refine tendsto_nhds_unique h1' (h2.congr (fun N => ?_))
    rw [sum_range_succ']
    have hσ0 : (σ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [hσ.1]
    simp only [Nat.cast_zero, mul_zero, Real.cos_zero, Complex.ofReal_one,
      Complex.zero_cpow hσ0, div_zero, add_zero]
    rw [Complex.re_sum, Complex.ofReal_sum]
    refine sum_congr rfl (fun n _ => ?_)
    rw [term_eq x σ n, Complex.re_mul_ofReal]
  -- Step 2: cosZeta x 1 = Re G 1
  have hT4 : HurwitzZeta.cosZeta (x : UnitAddCircle) 1 = (((G z 1).re : ℝ) : ℂ) := by
    have hc : ContinuousAt (HurwitzZeta.cosZeta (x : UnitAddCircle)) 1 :=
      (HurwitzZeta.differentiableAt_cosZeta _ (Or.inr hx0)).continuousAt
    have hA : Tendsto (fun σ : ℝ => HurwitzZeta.cosZeta (x : UnitAddCircle) (σ : ℂ)) (𝓝[>] 1)
        (𝓝 (HurwitzZeta.cosZeta (x : UnitAddCircle) 1)) := by
      have : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
        have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
        simpa using this
      exact hc.tendsto.comp this
    have hGc : ContinuousWithinAt (G z) (Set.Icc 1 2) 1 :=
      G_continuousOn z hz hz1 1 ⟨le_rfl, by norm_num⟩
    have hB : Tendsto (fun σ : ℝ => (((G z σ).re : ℝ) : ℂ)) (𝓝[>] 1)
        (𝓝 (((G z 1).re : ℝ) : ℂ)) := by
      have hle : 𝓝[>] (1 : ℝ) ≤ 𝓝[Set.Icc 1 2] 1 := by
        apply nhdsWithin_le_of_mem
        filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with σ hσ
        exact ⟨hσ.1.le, hσ.2.le⟩
      exact ((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp
        (hGc.tendsto.mono_left hle)
    refine tendsto_nhds_unique hA (hB.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with σ hσ
    exact (hT2 σ ⟨hσ.1, hσ.2.le⟩).symm
  -- Step 3: G 1 = -log (1 - z) via Abel
  have hT5 : G z 1 = -Complex.log (1 - z) := by
    have hG1 := G_tendsto z hz hz1 1 ⟨le_rfl, by norm_num⟩
    set f : ℕ → ℂ := fun n => z ^ n / n with hf
    have hpart : Tendsto (fun N => ∑ i ∈ range N, f i) atTop (𝓝 (G z 1)) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine hG1.congr (fun N => ?_)
      rw [sum_range_succ']
      simp only [hf, Nat.cast_zero, div_zero, add_zero]
      refine sum_congr rfl (fun n _ => ?_)
      unfold w
      rw [Real.rpow_neg_one]
      push_cast
      rw [div_eq_mul_inv]
    have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hpart
    rw [tendsto_map'_iff] at hAbel
    have hlog : Tendsto (fun y : ℝ => -Complex.log (1 - (y : ℂ) * z)) (𝓝[<] 1)
        (𝓝 (-Complex.log (1 - z))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hca : ContinuousAt (fun y : ℝ => -Complex.log (1 - (y : ℂ) * z)) 1 := by
        apply ContinuousAt.neg
        apply ContinuousAt.clog
        · exact (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        · simpa using hslit
      simpa using hca.tendsto
    refine tendsto_nhds_unique hAbel (hlog.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with y hy
    have hyz : ‖(y : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hy.1, hy.2⟩
    rw [Function.comp_apply, ← (Complex.hasSum_taylorSeries_neg_log hyz).tsum_eq]
    refine tsum_congr (fun n => ?_)
    simp only [hf]; ring
  rw [hT4, hT5, Complex.neg_re, Complex.log_re]
