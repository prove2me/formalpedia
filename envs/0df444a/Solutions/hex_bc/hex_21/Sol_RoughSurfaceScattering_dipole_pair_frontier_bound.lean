-- Prove2me | solution 1 for RoughSurfaceScattering.dipole_pair_frontier_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:31:18.682813+00:00
-- url     : https://prove2.me/submissions/ed037a86-4b3e-44e3-a572-6188b1fde456

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open RoughSurfaceScattering
lemma dpf_phi0 (x z : R2) : Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, show (1:ℝ) / ‖x - z‖ = ‖x - z‖⁻¹ from one_div _, Real.log_inv]
  push_cast
  field_simp
  ring

lemma dpf_dipole (z ν y : R2) (hyz : y ≠ z) :
    dipoleSource 0 z ν y =
      ((-(1 / (2 * Real.pi)) * (@inner ℝ R2 _ (y - z) ν) / ‖y - z‖ ^ 2 : ℝ) : ℂ) := by
  have hne : ‖y - z‖ ^ 2 ≠ 0 := by
    have : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
    positivity
  have h1 : HasFDerivAt (fun x : R2 => ‖x - z‖ ^ 2) (2 • (innerSL ℝ (y - z)).comp
      (ContinuousLinearMap.id ℝ R2)) y :=
    ((hasFDerivAt_id y).sub_const z).norm_sq
  have h2 := (h1.log hne).const_mul (-(1 / (4 * Real.pi)))
  have h3 := (Complex.ofRealCLM.hasFDerivAt (x := _)).comp y h2
  have hfun : (fun x' : R2 => Phi 0 x' z) =
      Complex.ofRealCLM ∘ fun x => -(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) := by
    funext x; simp [dpf_phi0]
  unfold dipoleSource
  rw [hfun, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  field_simp
  ring

lemma dpf_real (h r ε B : ℝ) (hε : 0 < ε) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hh1 : |h| ≤ B * r ^ 2) (hh2 : |h| ≤ r / 2) :
    0 < r ^ 2 + 2 * ε * h + ε ^ 2 ∧ 0 < r ^ 2 - 2 * ε * h + ε ^ 2 ∧
    |(h + ε) / (r ^ 2 + 2 * ε * h + ε ^ 2) + (h - ε) / (r ^ 2 - 2 * ε * h + ε ^ 2)| ≤ 8 * B := by
  set q := r ^ 2 + ε ^ 2
  have hq : 0 < q := by positivity
  have hεh : |2 * ε * h| ≤ q / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * ε)]
    nlinarith [sq_nonneg (r - ε)]
  have hab := abs_le.mp hεh
  have hd1 : q / 2 ≤ r ^ 2 + 2 * ε * h + ε ^ 2 := by linarith [hab.1]
  have hd2 : q / 2 ≤ r ^ 2 - 2 * ε * h + ε ^ 2 := by linarith [hab.2]
  have hp1 : 0 < r ^ 2 + 2 * ε * h + ε ^ 2 := by linarith
  have hp2 : 0 < r ^ 2 - 2 * ε * h + ε ^ 2 := by linarith
  refine ⟨hp1, hp2, ?_⟩
  rw [div_add_div _ _ hp1.ne' hp2.ne', abs_div, abs_of_pos (mul_pos hp1 hp2), div_le_iff₀ (mul_pos hp1 hp2)]
  have hnum : (h + ε) * (r ^ 2 - 2 * ε * h + ε ^ 2) + (r ^ 2 + 2 * ε * h + ε ^ 2) * (h - ε) =
      2 * h * (r ^ 2 - ε ^ 2) := by ring
  rw [hnum, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hre : |r ^ 2 - ε ^ 2| ≤ q := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg r, sq_nonneg ε]
  have h1 : 2 * |h| * |r ^ 2 - ε ^ 2| ≤ 2 * (B * r ^ 2) * q := by
    have := mul_le_mul hh1 hre (abs_nonneg _) (by positivity)
    linarith
  have h2 : 2 * (B * r ^ 2) * q ≤ 8 * B * ((q / 2) * (q / 2)) := by
    have : r ^ 2 ≤ q := by simp [q]; positivity
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * B * q)
    nlinarith
  have h3 : (q / 2) * (q / 2) ≤ (r ^ 2 + 2 * ε * h + ε ^ 2) * (r ^ 2 - 2 * ε * h + ε ^ 2) :=
    mul_le_mul hd1 hd2 (by positivity) hp1.le
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 8 * B)
  linarith

lemma dpf_near (a n : R2) (hn : ‖n‖ = 1) (ε B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B)
    (hh1 : |@inner ℝ R2 _ a n| ≤ B * ‖a‖ ^ 2) (hh2 : |@inner ℝ R2 _ a n| ≤ ‖a‖ / 2) :
    0 < ‖a + ε • n‖ ^ 2 ∧ 0 < ‖a - ε • n‖ ^ 2 ∧
    |@inner ℝ R2 _ (a + ε • n) n / ‖a + ε • n‖ ^ 2 +
      @inner ℝ R2 _ (a - ε • n) n / ‖a - ε • n‖ ^ 2| ≤ 8 * B := by
  have hnn : @inner ℝ R2 _ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have e1 : ‖a + ε • n‖ ^ 2 = ‖a‖ ^ 2 + 2 * ε * @inner ℝ R2 _ a n + ε ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hε]; ring
  have e2 : ‖a - ε • n‖ ^ 2 = ‖a‖ ^ 2 - 2 * ε * @inner ℝ R2 _ a n + ε ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hε]; ring
  have i1 : @inner ℝ R2 _ (a + ε • n) n = @inner ℝ R2 _ a n + ε := by
    rw [inner_add_left, inner_smul_left, hnn]; simp
  have i2 : @inner ℝ R2 _ (a - ε • n) n = @inner ℝ R2 _ a n - ε := by
    rw [inner_sub_left, inner_smul_left, hnn]; simp
  rw [e1, e2, i1, i2]
  exact dpf_real _ _ _ _ hε (norm_nonneg _) hB hh1 hh2

lemma dpf_far (w n : R2) (hn : ‖n‖ = 1) (δ : ℝ) (hδ : 0 < δ) (hw : δ ≤ ‖w‖) :
    |@inner ℝ R2 _ w n / ‖w‖ ^ 2| ≤ 1 / δ := by
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hδ hw
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ‖w‖ ^ 2)]
  have hcs : |@inner ℝ R2 _ w n| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w n; rwa [hn, mul_one] at this
  rw [div_le_div_iff₀ (by positivity) hδ]
  nlinarith

lemma dpf_arcDen_ge (f : ℝ → ℝ) (s : ℝ) : 1 ≤ arcDen f s := by
  unfold arcDen
  calc (1:ℝ) = Real.sqrt 1 := by simp
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv f s)])

lemma dpf_inner (f : ℝ → ℝ) (s0 : ℝ) (a : R2) :
    @inner ℝ R2 _ a (normal f s0) = (arcDen f s0)⁻¹ * (a 0 * deriv f s0 - a 1) := by
  rw [normal, inner_smul_right]
  congr 1
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma dpf_normal_norm (f : ℝ → ℝ) (s0 : ℝ) : ‖normal f s0‖ = 1 := by
  have hL : 0 < arcDen f s0 := lt_of_lt_of_le one_pos (dpf_arcDen_ge f s0)
  have hsq : arcDen f s0 ^ 2 = 1 + deriv f s0 ^ 2 := by
    unfold arcDen; rw [Real.sq_sqrt (by positivity)]
  have h2 : ‖normal f s0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, dpf_inner]
    simp only [normal, pt, PiLp.smul_apply, smul_eq_mul]
    simp
    field_simp
    rw [hsq]; ring
  have := norm_nonneg (normal f s0)
  nlinarith [sq_nonneg (‖normal f s0‖ - 1)]

lemma dpf_taylor (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
    (hB : ∀ s t, |deriv f s - deriv f t| ≤ B * |s - t|) (s0 t : ℝ) :
    |f t - f s0 - deriv f s0 * (t - s0)| ≤ B * (t - s0) ^ 2 := by
  set g : ℝ → ℝ := fun x => f x - deriv f s0 * x
  have hg : ∀ x, HasDerivAt g (deriv f x - deriv f s0) x := fun x => by
    have := ((hd x).hasDerivAt).sub ((hasDerivAt_id' x).const_mul (deriv f s0))
    rw [mul_one] at this
    exact this
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.uIcc s0 t)
    (C := B * |t - s0|) (fun x _ => (hg x).differentiableAt)
    (fun x hx => by
      rw [(hg x).deriv, Real.norm_eq_abs]
      refine le_trans (hB x s0) ?_
      have hB0 : 0 ≤ B := by
        have h1 := hB 1 0; norm_num at h1; exact le_trans (abs_nonneg _) h1
      exact mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hx) hB0)
    (convex_uIcc s0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [g, Real.norm_eq_abs] at key
  have : f t - deriv f s0 * t - (f s0 - deriv f s0 * s0) = f t - f s0 - deriv f s0 * (t - s0) := by ring
  rw [this] at key
  calc _ ≤ B * |t - s0| * |t - s0| := key
    _ = B * (t - s0) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

lemma dpf_on_gamma (f : ℝ → ℝ) (hfc : Continuous f) (x0 : R2) (r : ℝ) (D0 : Set R2)
    (hD : IsOpen D0) (hball : Metric.ball x0 r ∩ Dminus f ⊆ D0) (hsub : D0 ⊆ Dminus f)
    (y : R2) (hy : y ∈ frontier D0) (hyb : y ∈ Metric.ball x0 r) : y 1 = f (y 0) := by
  rw [hD.frontier_eq] at hy
  have hc0 : Continuous fun x : R2 => x 0 := by fun_prop
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  rcases lt_trichotomy (y 1) (f (y 0)) with h | h | h
  · exact absurd (hball ⟨hyb, h⟩) hy.2
  · exact h
  · exfalso
    have hcl : closure D0 ⊆ {x : R2 | x 1 ≤ f (x 0)} :=
      closure_minimal (fun x hx => le_of_lt (show x 1 < f (x 0) from hsub hx)) (isClosed_le hc1 (hfc.comp hc0))
    have := hcl hy.1
    simp only [Set.mem_setOf_eq] at this
    linarith

lemma dpf_sum_norm (c X1 R1 X2 R2' : ℝ) (hc : 0 < c) :
    ‖(((-c) * X1 / R1 : ℝ) : ℂ) + (((-c) * X2 / R2' : ℝ) : ℂ)‖ = c * |X1 / R1 + X2 / R2'| := by
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have : (-c) * X1 / R1 + (-c) * X2 / R2' = -c * (X1 / R1 + X2 / R2') := by ring
  rw [this, abs_mul, abs_neg, abs_of_pos hc]

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ M : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ y ∈ frontier D0,
            ‖dipoleSource 0 (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (normal f s0) y +
              dipoleSource 0 (gpt f s0 + (δ / (j : ℝ)) • normal f s0) (normal f s0) y‖ ≤ M := by
  obtain ⟨Bh, hBh⟩ := hf.2.2.2.2
  set B := max Bh 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB' : ∀ s t, |deriv f s - deriv f t| ≤ B * |s - t| := fun s t => by
    have := hBh s t
    rw [Real.rpow_one] at this
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  refine ⟨1 / (4 * (B + 1)), by positivity, fun δ hδ hδ0 D0 hD0 hball hsub => ?_⟩
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  refine ⟨(1 / (2 * Real.pi)) * (8 * B + 2 / δ), fun j hj y hy => ?_⟩
  set x0 := gpt f s0 with hx0
  set n := normal f s0 with hn_def
  set ε : ℝ := δ / (j : ℝ) with hε_def
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hεδ : ε ≤ δ := div_le_self hδ.le hj'
  have hn : ‖n‖ = 1 := dpf_normal_norm f s0
  set a := y - x0 with ha_def
  have ha1 : y - (x0 - ε • n) = a + ε • n := by rw [ha_def]; abel
  have ha2 : y - (x0 + ε • n) = a - ε • n := by rw [ha_def]; abel
  have hM0 : 0 ≤ 8 * B := by positivity
  have hd0 : 0 ≤ 2 / δ := by positivity
  by_cases hyb : y ∈ Metric.ball x0 (2 * δ)
  · -- near `x₀`: `y ∈ Γ`, and the singular parts cancel
    have hyG : y 1 = f (y 0) := dpf_on_gamma f hf.1.continuous x0 (2 * δ) D0 hD0.1 hball hsub y hy hyb
    have ha0 : a 0 = y 0 - s0 := by simp [ha_def, hx0, gpt, pt]
    have ha1' : a 1 = f (y 0) - f s0 := by
      rw [ha_def, PiLp.sub_apply, hyG]; simp [hx0, gpt, pt]
    have hnormsq : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hL := dpf_arcDen_ge f s0
    have hLinv : (arcDen f s0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    have hLinv0 : 0 ≤ (arcDen f s0)⁻¹ := inv_nonneg.mpr (by linarith)
    have htay := dpf_taylor f hf.1 B hB' s0 (y 0)
    have hh1 : |@inner ℝ R2 _ a n| ≤ B * ‖a‖ ^ 2 := by
      rw [hn_def, dpf_inner, abs_mul, abs_of_nonneg hLinv0, ha0, ha1']
      have e : (y 0 - s0) * deriv f s0 - (f (y 0) - f s0) =
          -(f (y 0) - f s0 - deriv f s0 * (y 0 - s0)) := by ring
      rw [e, abs_neg]
      calc _ ≤ 1 * (B * (y 0 - s0) ^ 2) := mul_le_mul hLinv htay (abs_nonneg _) zero_le_one
        _ ≤ B * ‖a‖ ^ 2 := by
          rw [one_mul, hnormsq, ← ha0]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a 1)]) hB0
    have hra : ‖a‖ < 2 * δ := by
      have := Metric.mem_ball.mp hyb; rwa [dist_eq_norm] at this
    have hBa : B * ‖a‖ ≤ 1 / 2 := by
      have h1 : B * ‖a‖ ≤ B * (2 * δ) := mul_le_mul_of_nonneg_left hra.le hB0
      have h2 : B * (2 * δ) ≤ B * (2 * (1 / (4 * (B + 1)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hB0
      have h3 : B * (2 * (1 / (4 * (B + 1)))) ≤ 1 / 2 := by
        rw [show B * (2 * (1 / (4 * (B + 1)))) = B / (2 * (B + 1)) by field_simp; ring]
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hh2 : |@inner ℝ R2 _ a n| ≤ ‖a‖ / 2 := by
      have := mul_le_mul_of_nonneg_right hBa (norm_nonneg a)
      nlinarith [norm_nonneg a]
    obtain ⟨p1, p2, hbd⟩ := dpf_near a n hn ε B hε hB0 hh1 hh2
    have hne1 : y ≠ x0 - ε • n := by
      intro h; rw [← sub_eq_zero, ha1] at h; rw [h, norm_zero] at p1; norm_num at p1
    have hne2 : y ≠ x0 + ε • n := by
      intro h; rw [← sub_eq_zero, ha2] at h; rw [h, norm_zero] at p2; norm_num at p2
    rw [dpf_dipole _ _ _ hne1, dpf_dipole _ _ _ hne2, ha1, ha2, dpf_sum_norm _ _ _ _ _ hpi]
    calc _ ≤ 1 / (2 * Real.pi) * (8 * B) := mul_le_mul_of_nonneg_left hbd hpi.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hpi.le
  · -- away from `x₀`: both dipoles are bounded by `1/(2πδ)`
    have hra : 2 * δ ≤ ‖a‖ := by
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hyb; exact hyb
    have hεn : ‖ε • n‖ = ε := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hε]
    have hw1 : δ ≤ ‖a + ε • n‖ := by
      have := norm_sub_norm_le a (-(ε • n)); rw [sub_neg_eq_add, norm_neg, hεn] at this
      linarith
    have hw2 : δ ≤ ‖a - ε • n‖ := by
      have := norm_sub_norm_le a (ε • n); rw [hεn] at this
      linarith
    have hne1 : y ≠ x0 - ε • n := by
      intro h; rw [← sub_eq_zero, ha1] at h; rw [h, norm_zero] at hw1; linarith
    have hne2 : y ≠ x0 + ε • n := by
      intro h; rw [← sub_eq_zero, ha2] at h; rw [h, norm_zero] at hw2; linarith
    rw [dpf_dipole _ _ _ hne1, dpf_dipole _ _ _ hne2, ha1, ha2, dpf_sum_norm _ _ _ _ _ hpi]
    have b1 := dpf_far _ n hn δ hδ hw1
    have b2 := dpf_far _ n hn δ hδ hw2
    calc _ ≤ 1 / (2 * Real.pi) * (2 / δ) := by
          refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) ?_) hpi.le
          have : (2 : ℝ) / δ = 1 / δ + 1 / δ := by ring
          rw [this]; exact add_le_add b1 b2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hpi.le
