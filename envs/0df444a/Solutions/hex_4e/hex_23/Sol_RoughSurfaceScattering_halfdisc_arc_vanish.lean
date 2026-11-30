-- Prove2me | solution 1 for RoughSurfaceScattering.halfdisc_arc_vanish
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T14:24:28.724834+00:00
-- url     : https://prove2.me/submissions/8562ae38-a012-4381-9cff-ab91133fde04

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_6b.hex_2f.Thm_RoughSurfaceScattering_phi_contDiffOn

open MeasureTheory Filter Topology
open RoughSurfaceScattering



/-- comparing unit directions: `‖a/|a| - b/|b|‖ ≤ 2‖a - b‖/|a|` -/
lemma unit_diff_le (a b : R2) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    simp only [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hna]
  have h2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [inv_sub_inv hna.ne' hnb.ne', abs_div, abs_mul, abs_of_pos hna, abs_of_pos hnb]
    field_simp
  rw [h2]
  have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  rw [show 2 * ‖a - b‖ / ‖a‖ = ‖a‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖a‖ by field_simp; ring]
  gcongr

lemma norm_refl_sub (h : ℝ) (x y : R2) : ‖x - refl h y‖ = ‖y - refl h x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, RoughSurfaceScattering.refl, RoughSurfaceScattering.pt,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp
  ring

lemma Phi_symm (k : ℝ) (a b : R2) : Phi k a b = Phi k b a := by
  unfold Phi; rw [norm_sub_rev]

/-- the Dirichlet Green function as a function of `y` -/
lemma green_eq (k h : ℝ) (x : R2) :
    (fun y => Phi k x y - Phi k x (refl h y)) = fun y => Phi k y x - Phi k y (refl h x) := by
  funext y
  rw [Phi_symm k x y]
  congr 1
  unfold Phi; rw [norm_refl_sub]

/-- transfer of the Sommerfeld bound from the centre `p` to the centre `c` -/
lemma somm_transfer (k : ℝ) (f : R2 → ℂ) (p c y : R2) (R D A B : ℝ) (hR0 : 0 < R)
    (hR : ‖y - c‖ = R) (hyp : y ≠ p) (hD : ‖p - c‖ ≤ D) (hA : ‖fderiv ℝ f y‖ ≤ A)
    (hB : ‖fderiv ℝ f y (‖y - p‖⁻¹ • (y - p)) - Complex.I * k * f y‖ ≤ B) :
    ‖fderiv ℝ f y (R⁻¹ • (y - c)) - Complex.I * k * f y‖ ≤ B + A * (2 * D / R) := by
  have hyc : y - c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hR; linarith
  have hyp' : y - p ≠ 0 := sub_ne_zero.mpr hyp
  set uc := R⁻¹ • (y - c)
  set up := ‖y - p‖⁻¹ • (y - p)
  have hdiff : ‖uc - up‖ ≤ 2 * D / R := by
    have := unit_diff_le (y - c) (y - p) hyc hyp'
    rw [hR, show (y - c) - (y - p) = p - c by abel] at this
    exact this.trans (by gcongr)
  have e : fderiv ℝ f y uc - Complex.I * k * f y =
      (fderiv ℝ f y up - Complex.I * k * f y) + fderiv ℝ f y (uc - up) := by
    rw [map_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hB ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  exact mul_le_mul hA hdiff (norm_nonneg _) hA0

theorem solution (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, Filter.Tendsto (fun R : ℝ => ∫ φ in (-Real.pi)..0,
          ((Phi k x (pt (R * Real.cos φ) (h + R * Real.sin φ)) -
              Phi k x (refl h (pt (R * Real.cos φ) (h + R * Real.sin φ)))) *
            fderiv ℝ v (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ)) -
          v (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y))
              (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ))) * R) Filter.atTop (nhds 0) := by
  intro x hx
  obtain ⟨C1, hC1⟩ := phi_decay k hk
  obtain ⟨C2, hC2⟩ := phi_sommerfeld k hk
  obtain ⟨Cv, hCv⟩ := hdec
  set c : R2 := pt 0 h with hcdef
  set x' : R2 := refl h x with hx'def
  set C1' := max C1 0
  set C2' := max C2 0
  set Cv' := max Cv 0
  set D : ℝ := ‖x - c‖ + ‖z - c‖ + ‖x' - c‖ with hDdef
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := 8 * C1' * Cv' * (1 + D) + 8 * Cv' * (C2' + C1' * D)
  set R0 : ℝ := 2 * D + 2
  -- geometry of the arc
  have hgeo : ∀ R : ℝ, R0 ≤ R → ∀ φ ∈ Set.Icc (-Real.pi) 0,
      let y := pt (R * Real.cos φ) (h + R * Real.sin φ)
      ‖y - c‖ = R ∧ pt (Real.cos φ) (Real.sin φ) = R⁻¹ • (y - c) ∧ y 1 ≤ h ∧
        ∀ p : R2, ‖p - c‖ ≤ D → R / 2 ≤ ‖y - p‖ := by
    intro R hR φ hφ y
    have hR0 : 0 < R := by linarith
    have hyc : y - c = pt (R * Real.cos φ) (R * Real.sin φ) := by
      ext i; fin_cases i <;> simp [y, c, pt]
    have hn : ‖y - c‖ = R := by
      rw [hyc, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [pt, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hR0.le]
    refine ⟨hn, ?_, ?_, fun p hp => ?_⟩
    · rw [hyc]; ext i; fin_cases i <;> simp [pt] <;> field_simp
    · have : Real.sin φ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ.2 hφ.1
      simp [y, pt]; nlinarith
    · have := norm_sub_norm_le (y - c) (p - c)
      rw [show y - c - (p - c) = y - p by abel, hn] at this
      linarith
  have hpc : ‖x - c‖ ≤ D ∧ ‖x' - c‖ ≤ D ∧ ‖z - c‖ ≤ D := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hDdef] <;> linarith [norm_nonneg (x - c), norm_nonneg (z - c),
      norm_nonneg (x' - c)]
  have hpoint : ∀ R : ℝ, R0 ≤ R → ∀ φ ∈ Set.Icc (-Real.pi) 0,
      ‖((Phi k x (pt (R * Real.cos φ) (h + R * Real.sin φ)) -
              Phi k x (refl h (pt (R * Real.cos φ) (h + R * Real.sin φ)))) *
            fderiv ℝ v (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ)) -
          v (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y))
              (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ))) * R‖ ≤
        K / R := by
    intro R hR φ hφ
    obtain ⟨hn, hu, hy1, hdist⟩ := hgeo R hR φ hφ
    set y := pt (R * Real.cos φ) (h + R * Real.sin φ) with hydef
    have hR0 : 0 < R := by linarith
    have hR2 : 1 ≤ R / 2 := by linarith
    set w := (R / 2) ^ (-(1 / 2 : ℝ)) with hwdef
    have hw0 : 0 ≤ w := Real.rpow_nonneg (by linarith) _
    have hw2 : w ^ 2 = 2 / R := by
      rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [Real.rpow_neg_one]; field_simp
    have hw3 : (R / 2) ^ (-(3 / 2 : ℝ)) = w ^ 3 := by
      rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    -- distance bounds
    have hd : ∀ p : R2, ‖p - c‖ ≤ D → 1 ≤ ‖y - p‖ ∧ ‖y - p‖ ^ (-(1 / 2 : ℝ)) ≤ w ∧
        ‖y - p‖ ^ (-(3 / 2 : ℝ)) ≤ w ^ 3 ∧ y ≠ p := by
      intro p hp
      have h1 := hdist p hp
      have hpos : 0 < R / 2 := by linarith
      refine ⟨hR2.trans h1, Real.rpow_le_rpow_of_nonpos hpos h1 (by norm_num), ?_, ?_⟩
      · rw [← hw3]; exact Real.rpow_le_rpow_of_nonpos hpos h1 (by norm_num)
      · intro he; rw [he, sub_self, norm_zero] at h1; linarith
    -- the fundamental solution centred at `p`
    have hphi : ∀ p : R2, ‖p - c‖ ≤ D →
        ‖Phi k y p‖ ≤ C1' * w ∧
        ‖fderiv ℝ (fun y' => Phi k y' p) y (R⁻¹ • (y - c)) - Complex.I * k * Phi k y p‖ ≤
          C2' * w ^ 3 + C1' * w * (2 * D / R) := by
      intro p hp
      obtain ⟨hd1, hdw, hdw3, hne⟩ := hd p hp
      obtain ⟨b1, b2⟩ := hC1 p y hd1
      have b3 := hC2 p y hd1
      have hb1 : ‖Phi k y p‖ ≤ C1' * w := b1.trans (mul_le_mul (le_max_left _ _) hdw
        (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _))
      have hb2 : ‖fderiv ℝ (fun y' => Phi k y' p) y‖ ≤ C1' * w := b2.trans (mul_le_mul
        (le_max_left _ _) hdw (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _))
      have hb3 : ‖fderiv ℝ (fun y' => Phi k y' p) y (‖y - p‖⁻¹ • (y - p)) - Complex.I * k * Phi k y p‖
          ≤ C2' * w ^ 3 := b3.trans (mul_le_mul (le_max_left _ _) hdw3
            (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _))
      exact ⟨hb1, somm_transfer k (fun y' => Phi k y' p) p c y R D _ _ hR0 hn hne hp hb2 hb3⟩
    -- the field `v` centred at `z`
    obtain ⟨hzd1, hzw, hzw3, hzne⟩ := hd z hpc.2.2
    obtain ⟨v1, v2, v3⟩ := hCv y hy1 hzd1
    have hv1 : ‖v y‖ ≤ Cv' * w := v1.trans (mul_le_mul (le_max_left _ _) hzw
      (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _))
    have hv2 : ‖fderiv ℝ v y‖ ≤ Cv' * w := v2.trans (mul_le_mul (le_max_left _ _) hzw
      (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right _ _))
    have hv3 : ‖fderiv ℝ v y (‖y - z‖⁻¹ • (y - z)) - Complex.I * k * v y‖ ≤ Cv' * w ^ 3 :=
      v3.trans (mul_le_mul (le_max_left _ _) hzw3 (Real.rpow_nonneg (norm_nonneg _) _)
        (le_max_right _ _))
    have hvs := somm_transfer k v z c y R D _ _ hR0 hn hzne hpc.2.2 hv2 hv3
    obtain ⟨px1, px2⟩ := hphi x hpc.1
    obtain ⟨py1, py2⟩ := hphi x' hpc.2.1
    -- rewriting the Green function
    have hGfun := green_eq k h x
    have hdx : DifferentiableAt ℝ (fun y' => Phi k y' x) y :=
      ((phi_contDiffOn k hk x).differentiableOn (by norm_num) y (hd x hpc.1).2.2.2).differentiableAt
        (isOpen_ne.mem_nhds (hd x hpc.1).2.2.2)
    have hdx' : DifferentiableAt ℝ (fun y' => Phi k y' x') y :=
      ((phi_contDiffOn k hk x').differentiableOn (by norm_num) y (hd x' hpc.2.1).2.2.2).differentiableAt
        (isOpen_ne.mem_nhds (hd x' hpc.2.1).2.2.2)
    rw [hGfun, hu, ← hx'def]
    have hfs : fderiv ℝ (fun y' => Phi k y' x - Phi k y' x') y =
        fderiv ℝ (fun y' => Phi k y' x) y - fderiv ℝ (fun y' => Phi k y' x') y :=
      fderiv_fun_sub hdx hdx'
    rw [hfs]
    have hGv : Phi k x y - Phi k x (refl h y) = Phi k y x - Phi k y x' := by
      have := congrFun hGfun y; simpa using this
    rw [hGv]
    set u := R⁻¹ • (y - c)
    set Φx := Phi k y x; set Φx' := Phi k y x'
    set dx := fderiv ℝ (fun y' => Phi k y' x) y u
    set dx' := fderiv ℝ (fun y' => Phi k y' x') y u
    set dv := fderiv ℝ v y u
    have halg : ((Φx - Φx') * dv - v y * (fderiv ℝ (fun y' => Phi k y' x) y -
        fderiv ℝ (fun y' => Phi k y' x') y) u) * R =
        ((Φx - Φx') * (dv - Complex.I * k * v y) -
          v y * ((dx - Complex.I * k * Φx) - (dx' - Complex.I * k * Φx'))) * R := by
      simp only [ContinuousLinearMap.sub_apply, dx, dx']; ring
    rw [halg]
    have hC1n : 0 ≤ C1' := le_max_right _ _
    have hC2n : 0 ≤ C2' := le_max_right _ _
    have hCvn : 0 ≤ Cv' := le_max_right _ _
    have hDR : 0 ≤ 2 * D / R := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    have e1 : ‖(Φx - Φx') * (dv - Complex.I * k * v y) -
        v y * ((dx - Complex.I * k * Φx) - (dx' - Complex.I * k * Φx'))‖ ≤
        (C1' * w + C1' * w) * (Cv' * w ^ 3 + Cv' * w * (2 * D / R)) +
        Cv' * w * ((C2' * w ^ 3 + C1' * w * (2 * D / R)) + (C2' * w ^ 3 + C1' * w * (2 * D / R))) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add px1 py1)) hvs (norm_nonneg _)
          (by positivity)
      · rw [norm_mul]
        exact mul_le_mul hv1 ((norm_sub_le _ _).trans (add_le_add px2 py2)) (norm_nonneg _)
          (by positivity)
    have e2 : ((C1' * w + C1' * w) * (Cv' * w ^ 3 + Cv' * w * (2 * D / R)) +
        Cv' * w * ((C2' * w ^ 3 + C1' * w * (2 * D / R)) + (C2' * w ^ 3 + C1' * w * (2 * D / R)))) * R
        = K / R := by
      have hw4 : w ^ 4 = (2 / R) ^ 2 := by rw [← hw2]; ring
      have : ((C1' * w + C1' * w) * (Cv' * w ^ 3 + Cv' * w * (2 * D / R)) +
          Cv' * w * ((C2' * w ^ 3 + C1' * w * (2 * D / R)) + (C2' * w ^ 3 + C1' * w * (2 * D / R))))
          = 2 * C1' * Cv' * (w ^ 4 + w ^ 2 * (2 * D / R)) +
            2 * Cv' * (C2' * w ^ 4 + C1' * w ^ 2 * (2 * D / R)) := by ring
      rw [this, hw4, hw2]
      simp only [K]
      field_simp
      ring
    calc _ ≤ ((C1' * w + C1' * w) * (Cv' * w ^ 3 + Cv' * w * (2 * D / R)) +
          Cv' * w * ((C2' * w ^ 3 + C1' * w * (2 * D / R)) + (C2' * w ^ 3 + C1' * w * (2 * D / R)))) * R :=
          mul_le_mul_of_nonneg_right e1 hR0.le
      _ = K / R := e2
  have hb : Tendsto (fun R : ℝ => K / R * Real.pi) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := K)).div_atTop tendsto_id |>.mul_const Real.pi
    rw [zero_mul] at this
    exact this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop R0] with R hR
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := 0)
    (C := K / R) (fun φ hφ => by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ
      exact hpoint R hR φ ⟨hφ.1.le, hφ.2⟩)
  rw [show (0 : ℝ) - -Real.pi = Real.pi by ring, abs_of_pos Real.pi_pos] at this
  exact this
