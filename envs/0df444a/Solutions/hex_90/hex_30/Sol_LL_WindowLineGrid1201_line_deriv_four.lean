-- Prove2me | solution 1 for LL_WindowLineGrid1201.line_deriv_four
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-04T18:34:38.380472+00:00
-- url     : https://prove2.me/submissions/a574b245-0186-477c-a11f-410ef37ceb08

import Mathlib

open Complex Set

section LineDeriv4Helpers

open Real MeasureTheory Filter Topology


private noncomputable def bern1 (u : ℝ) : ℝ := u - 1 / 2
private noncomputable def bern2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2
private noncomputable def bern3 (u : ℝ) : ℝ := (u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) / 6
private noncomputable def bern4 (u : ℝ) : ℝ := (u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24

private lemma abs_bern4_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |bern4 u| ≤ 1 / 720 := by
  set t : ℝ := u * (1 - u)
  have ht0 : 0 ≤ t := mul_nonneg hu0 (by linarith)
  have ht1 : t ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hb : bern4 u = (t ^ 2 - 1 / 30) / 24 := by unfold bern4; dsimp only [t]; ring
  rw [hb, abs_le]; constructor <;> nlinarith [sq_nonneg t]

private lemma hasDerivAt_ofReal_add_cpow {c u : ℝ} (hcu : 0 < c + u) (z : ℂ) :
    HasDerivAt (fun t : ℝ => ((c + t : ℝ) : ℂ) ^ z) (z * ((c + u : ℝ) : ℂ) ^ (z - 1)) u := by
  have h1 : HasDerivAt (fun t : ℝ => c + t) 1 u := by simpa using (hasDerivAt_id u).const_add c
  have hslit : ((c + u : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hcu])
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ z) (z * ((c + u : ℝ) : ℂ) ^ (z - 1)) (c + u) := by
    simpa using ((hasDerivAt_id ((c + u : ℝ) : ℂ)).cpow_const hslit).comp_ofReal
  simpa [Function.comp_def] using h2.scomp u h1

private lemma hasDerivAt_bern1 (u : ℝ) : HasDerivAt bern1 1 u := by
  unfold bern1; simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)

private lemma hasDerivAt_bern2 (u : ℝ) : HasDerivAt bern2 (bern1 u) u := by
  unfold bern2 bern1
  exact ((((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_bern3 (u : ℝ) : HasDerivAt bern3 (bern2 u) u := by
  unfold bern3 bern2
  have h := ((((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ))).add
    ((hasDerivAt_id u).const_mul (1 / 2 : ℝ))).div_const 6)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_bern4 (u : ℝ) : HasDerivAt bern4 (bern3 u) u := by
  unfold bern4 bern3
  have h := (((((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 3 u).const_mul (2 : ℝ))).add
    (hasDerivAt_pow 2 u)).sub_const (1 / 30 : ℝ)).div_const 24)
  exact h.congr_deriv (by ring)

private lemma em4_unit_step {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s ≠ 1) :
    (c : ℂ) ^ (-s) =
      ((c : ℂ) ^ (1 - s) - ((c + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
      ((c : ℂ) ^ (-s) - ((c + 1 : ℝ) : ℂ) ^ (-s)) / 2 +
      s * ((c : ℂ) ^ (-s - 1) - ((c + 1 : ℝ) : ℂ) ^ (-s - 1)) / 12 -
      s * (s + 1) * (s + 2) * ((c : ℂ) ^ (-s - 3) - ((c + 1 : ℝ) : ℂ) ^ (-s - 3)) / 720 -
      s * (s + 1) * (s + 2) * (s + 3) *
        ∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  let p1 := s
  let p2 := s * (s + 1)
  let p3 := s * (s + 1) * (s + 2)
  let p4 := s * (s + 1) * (s + 2) * (s + 3)
  let G : ℝ → ℂ := fun u =>
    -(((c + u : ℝ) : ℂ) ^ (1 - s)) / (s - 1) -
    (bern1 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s) -
    p1 * (bern2 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 1) -
    p2 * (bern3 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 2) -
    p3 * (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 3)
  let g : ℝ → ℂ := fun u => p4 * ((bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4))
  have hG : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g u) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hcu : 0 < c + u := by linarith [hu.1]
    have hd0 := (hasDerivAt_ofReal_add_cpow hcu (1 - s)).neg.div_const (s - 1)
    have hd1 := (hasDerivAt_bern1 u).ofReal_comp.mul (hasDerivAt_ofReal_add_cpow hcu (-s))
    have hd2 := (((hasDerivAt_bern2 u).ofReal_comp).const_mul p1).mul (hasDerivAt_ofReal_add_cpow hcu (-s - 1))
    have hd3 := (((hasDerivAt_bern3 u).ofReal_comp).const_mul p2).mul (hasDerivAt_ofReal_add_cpow hcu (-s - 2))
    have hd4 := (((hasDerivAt_bern4 u).ofReal_comp).const_mul p3).mul (hasDerivAt_ofReal_add_cpow hcu (-s - 3))
    have htot := (((hd0.sub hd1).sub hd2).sub hd3).sub hd4
    have he1 : 1 - s - 1 = -s := by ring
    have he2 : -s - 1 - 1 = -s - 2 := by ring
    have he3 : -s - 2 - 1 = -s - 3 := by ring
    have he4 : -s - 3 - 1 = -s - 4 := by ring
    rw [he1, he2, he3, he4] at htot
    refine htot.congr_deriv ?_
    simp only [g, p1, p2, p3, p4, Complex.ofReal_one, one_mul]
    field_simp [hs1]
    ring
  have hint : IntervalIntegrable g volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn (by unfold bern4; fun_prop)
    · intro u hu
      have hcu : 0 < c + u := by linarith [hu.1]
      exact (hasDerivAt_ofReal_add_cpow hcu (-s - 4)).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have hmul : ∫ u in (0 : ℝ)..1, g u =
      p4 * ∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4) :=
    intervalIntegral.integral_const_mul _ _
  rw [hmul] at hftc
  have hb1_0 : bern1 0 = -1 / 2 := by unfold bern1; norm_num
  have hb1_1 : bern1 1 = 1 / 2 := by unfold bern1; norm_num
  have hb2_0 : bern2 0 = 1 / 12 := by unfold bern2; norm_num
  have hb2_1 : bern2 1 = 1 / 12 := by unfold bern2; norm_num
  have hb3_0 : bern3 0 = 0 := by unfold bern3; norm_num
  have hb3_1 : bern3 1 = 0 := by unfold bern3; norm_num
  have hb4_0 : bern4 0 = -1 / 720 := by unfold bern4; norm_num
  have hb4_1 : bern4 1 = -1 / 720 := by unfold bern4; norm_num
  have hG1 : G 1 =
      -(((c + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) - (1 / 2 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s) -
      p1 * (1 / 12 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s - 1) +
      p3 * (1 / 720 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s - 3) := by
    simp only [G, hb1_1, hb2_1, hb3_1, hb4_1]; push_cast; ring
  have hG0 : G 0 =
      -((c : ℂ) ^ (1 - s)) / (s - 1) + (1 / 2 : ℂ) * (c : ℂ) ^ (-s) -
      p1 * (1 / 12 : ℂ) * (c : ℂ) ^ (-s - 1) +
      p3 * (1 / 720 : ℂ) * (c : ℂ) ^ (-s - 3) := by
    simp only [G, add_zero, hb1_0, hb2_0, hb3_0, hb4_0]; push_cast; ring
  rw [hG1, hG0] at hftc
  rw [hftc]
  dsimp only [p1, p3, p4]
  ring

private noncomputable def em4Term (α : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((((m : ℝ) + 1 + α) + u : ℝ) : ℂ) ^ (-s - 4)

private noncomputable def em4Sum (α : ℝ) (s : ℂ) : ℂ := ∑' m : ℕ, em4Term α m s

private lemma em4Term_norm_le_param {α : ℝ} (hα : 0 < α) (m : ℕ) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hre : δ ≤ s.re) :
    ‖em4Term α m s‖ ≤
      (((m : ℝ) + 1 + α) ^ (-δ - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-δ - 3)) /
        (720 * (δ + 3)) := by
  set c : ℝ := (m : ℝ) + 1 + α
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ (1 / 720 : ℝ) * (c + u) ^ (-δ - 4) := by
    intro u hu
    have hcu1 : 1 ≤ c + u := by simp only [c]; linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]
    have hcu : 0 < c + u := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hcu]
    have hre' : (-s - 4).re = -s.re - 4 := by simp
    rw [hre']
    have hrp : (c + u) ^ (-s.re - 4) ≤ (c + u) ^ (-δ - 4) :=
      Real.rpow_le_rpow_of_exponent_le hcu1 (by linarith)
    exact mul_le_mul (abs_bern4_le hu.1.le hu.2) hrp (Real.rpow_nonneg hcu.le _) (by norm_num)
  have hint_g : IntervalIntegrable (fun u : ℝ => (1 / 720 : ℝ) * (c + u) ^ (-δ - 4)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro u hu
    have hcu : 0 < c + u := by simp only [c]; linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]
    exact ((Real.continuousAt_rpow_const (c + u) (-δ - 4) (Or.inl hcu.ne')).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbound) hint_g
  have hftc : ∫ u in (0 : ℝ)..1, (1 / 720 : ℝ) * (c + u) ^ (-δ - 4) =
      (c ^ (-δ - 3) - (c + 1) ^ (-δ - 3)) / (720 * (δ + 3)) := by
    let F : ℝ → ℝ := fun u => -(c + u) ^ (-δ - 3) / (720 * (δ + 3))
    have hF : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 / 720 : ℝ) * (c + u) ^ (-δ - 4)) u := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by simp only [c]; linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]
      have h1' : HasDerivAt (fun t : ℝ => c + t) 1 u := by simpa using (hasDerivAt_id u).const_add c
      have h2 := ((h1'.rpow_const (p := -δ - 3) (Or.inl hcu.ne')).neg).div_const (720 * (δ + 3))
      exact h2.congr_deriv (by
        have hne : δ + 3 ≠ 0 := by linarith
        have hexp : -δ - 3 - 1 = -δ - 4 := by ring
        rw [hexp]; field_simp [hne]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_g]; simp only [F, add_zero]; ring
  have hc1 : c + 1 = ((m + 1 : ℕ) : ℝ) + 1 + α := by simp only [c]; push_cast; ring
  rw [hftc, hc1] at hle
  exact hle

private lemma em4Term_norm_le {α : ℝ} (hα : 0 < α) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖em4Term α m s‖ ≤
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3)) :=
  em4Term_norm_le_param hα m hs le_rfl

private lemma continuousOn_log_add {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun u : ℝ => Complex.log ((c + u : ℝ) : ℂ)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hreal : ContinuousOn (fun u : ℝ => ((Real.log (c + u) : ℝ) : ℂ)) (Icc (0 : ℝ) 1) := by
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log hcu.ne').comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  exact hreal.congr fun u hu => by
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (Complex.ofReal_log hcu.le).symm

private lemma em4Term_differentiable {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Differentiable ℂ (em4Term α m) := by
  intro s₀
  set c : ℝ := (m : ℝ) + 1 + α
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : 0 < c := by linarith
  let F : ℂ → ℝ → ℂ := fun s u => (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4)
  let F' : ℂ → ℝ → ℂ := fun s u => -(F s u) * Complex.log ((c + u : ℝ) : ℂ)
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc (0 : ℝ) 1) := by
    intro s
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by unfold bern4; fun_prop)) ?_
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (hasDerivAt_ofReal_add_cpow hcu (-s - 4)).continuousAt.continuousWithinAt
  have hcont_F' : ContinuousOn (F' s₀) (uIcc (0 : ℝ) 1) :=
    (hcont_F s₀).neg.mul (continuousOn_log_add hc)
  let B : ℝ := max (c ^ (-(s₀.re - 1) - 4)) ((c + 1) ^ (-(s₀.re - 1) - 4))
  let L : ℝ := Real.log (c + 1)
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (F := F) (F' := F') (bound := fun _ => B * L)
    (Eventually.of_forall fun s => ((hcont_F s).aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    ((hcont_F s₀).intervalIntegrable)
    ((hcont_F'.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    (Eventually.of_forall fun u hu s hs => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu1 : 1 ≤ c + u := by linarith [hu.1]
      have hcu : 0 < c + u := by linarith
      have hcu_lo : c ≤ c + u := by linarith [hu.1]
      have hcu_hi : c + u ≤ c + 1 := by linarith [hu.2]
      have hre_lo : s₀.re - 1 ≤ s.re := by
        have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have hlt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        linarith [(abs_le.mp (hd.trans hlt.le)).1]
      have hbern : ‖(bern4 u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_bern4_le hu.1.le hu.2]
      have hlog : ‖Complex.log ((c + u : ℝ) : ℂ)‖ ≤ L := by
        rw [← Complex.ofReal_log hcu.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hcu1)]
        exact Real.log_le_log hcu hcu_hi
      have hpow : ‖((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ B := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hcu]
        have hre : (-s - 4).re = -s.re - 4 := by simp
        rw [hre]
        have h1 : (c + u) ^ (-s.re - 4) ≤ (c + u) ^ (-(s₀.re - 1) - 4) :=
          Real.rpow_le_rpow_of_exponent_le hcu1 (by linarith)
        rcases le_or_gt (0 : ℝ) (-(s₀.re - 1) - 4) with he | he
        · exact h1.trans (le_trans (Real.rpow_le_rpow hcu.le hcu_hi he) (le_max_right _ _))
        · exact h1.trans (le_trans (Real.rpow_le_rpow_of_nonpos hc hcu_lo he.le) (le_max_left _ _))
      simp only [F', F, norm_mul, norm_neg]
      have h1 : ‖(bern4 u : ℂ)‖ * ‖((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ 1 * B :=
        mul_le_mul hbern hpow (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul h1 hlog (norm_nonneg _) (by linarith [le_trans (norm_nonneg _) hpow])
      linarith)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun u hu s _ => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have hcuC : ((c + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcu.ne'
      have hd_exp : HasDerivAt (fun w : ℂ => -w - 4) (-1 : ℂ) s := by
        simpa using (hasDerivAt_id s).neg.sub_const (4 : ℂ)
      have hd_pow := hd_exp.const_cpow (Or.inl hcuC)
      have hd_mul := hd_pow.const_mul (bern4 u : ℂ)
      exact hd_mul.congr_deriv (by dsimp only [F', F]; ring))
  exact hres.2.differentiableAt

private lemma telescoping_rpow_hasSum {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    HasSum (fun m : ℕ => (((m : ℝ) + a) ^ (-σ) - (((m + 1 : ℕ) : ℝ) + a) ^ (-σ))) (a ^ (-σ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (((m : ℝ) + a) ^ (-σ) - (((m + 1 : ℕ) : ℝ) + a) ^ (-σ)) =
        a ^ (-σ) - ((M : ℝ) + a) ^ (-σ) := by
      intro M; induction M with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    have ht : Tendsto (fun M : ℕ => ((M : ℝ) + a) ^ (-σ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (M : ℝ) + a) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hσ).comp h1
    simpa using tendsto_const_nhds.sub ht
  · intro m
    have hm : 0 < (m : ℝ) + a := by positivity
    have hle : (m : ℝ) + a ≤ ((m + 1 : ℕ) : ℝ) + a := by push_cast; linarith
    linarith [Real.rpow_le_rpow_of_nonpos hm hle (by linarith : -σ ≤ 0)]

private lemma em4Sum_summable {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : ℕ => em4Term α m s) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ =>
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3))) ?_ (fun m => em4Term_norm_le hα m hs)
  have hts := (telescoping_rpow_hasSum (a := 1 + α) (σ := s.re + 3)
    (by positivity) (by linarith)).div_const (720 * (s.re + 3))
  refine hts.summable.congr fun m => ?_
  have hm1 : (m : ℝ) + (1 + α) = (m : ℝ) + 1 + α := by ring
  have hm2 : ((m + 1 : ℕ) : ℝ) + (1 + α) = ((m + 1 : ℕ) : ℝ) + 1 + α := by ring
  have he : -(s.re + 3) = -s.re - 3 := by ring
  rw [hm1, hm2, he]

private lemma em4Sum_norm_le {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 0 < s.re) :
    ‖em4Sum α s‖ ≤ (1 + α) ^ (-s.re - 3) / (720 * (s.re + 3)) := by
  have hts := (telescoping_rpow_hasSum (a := 1 + α) (σ := s.re + 3)
    (by positivity) (by linarith)).div_const (720 * (s.re + 3))
  have he : -(s.re + 3) = -s.re - 3 := by ring
  rw [he] at hts
  have hts' : HasSum (fun m : ℕ =>
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3)))
      ((1 + α) ^ (-s.re - 3) / (720 * (s.re + 3))) := by
    refine hts.congr_fun fun m => ?_
    have hm1 : (m : ℝ) + (1 + α) = (m : ℝ) + 1 + α := by ring
    have hm2 : ((m + 1 : ℕ) : ℝ) + (1 + α) = ((m + 1 : ℕ) : ℝ) + 1 + α := by ring
    rw [hm1, hm2]
  have hs1 := (em4Sum_summable hα hs).norm
  have hle1 : ‖em4Sum α s‖ ≤ ∑' m : ℕ, ‖em4Term α m s‖ := norm_tsum_le_tsum_norm hs1
  have hle2 : (∑' m : ℕ, ‖em4Term α m s‖) ≤ ∑' m : ℕ,
      (((m : ℝ) + 1 + α) ^ (-s.re - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-s.re - 3)) /
        (720 * (s.re + 3)) :=
    hs1.tsum_le_tsum (fun m => em4Term_norm_le hα m hs) hts'.summable
  exact (hle1.trans hle2).trans_eq hts'.tsum_eq

private lemma em4Sum_differentiableAt {α : ℝ} (hα : 0 < α) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ (em4Sum α) s₀ := by
  set δ : ℝ := s₀.re / 2
  set U : Set ℂ := {w : ℂ | δ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s₀ ∈ U := by dsimp [U, δ]; linarith
  let u : ℕ → ℝ := fun m =>
    (((m : ℝ) + 1 + α) ^ (-δ - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-δ - 3)) / (720 * (δ + 3))
  have hu : Summable u := by
    have hts := (telescoping_rpow_hasSum (a := 1 + α) (σ := δ + 3)
      (by positivity) (by dsimp [δ]; linarith)).div_const (720 * (δ + 3))
    refine hts.summable.congr fun m => ?_
    have hm1 : (m : ℝ) + (1 + α) = (m : ℝ) + 1 + α := by ring
    have hm2 : ((m + 1 : ℕ) : ℝ) + (1 + α) = ((m + 1 : ℕ) : ℝ) + 1 + α := by ring
    have he : -(δ + 3) = -δ - 3 := by ring
    dsimp only [u]; rw [hm1, hm2, he]
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ (em4Term α m) U := fun m w _ =>
    (em4Term_differentiable hα m w).differentiableWithinAt
  have hdom : ∀ (m : ℕ) (w : ℂ), w ∈ U → ‖em4Term α m w‖ ≤ u m := fun m w hw =>
    em4Term_norm_le_param hα m (by dsimp [δ]; linarith) hw.le
  exact (Complex.differentiableOn_tsum_of_summable_norm hu hdiff hU_open hdom).differentiableAt
    (hU_open.mem_nhds hsU)

private lemma isPreconnected_rightHalf_compl_one :
    IsPreconnected ({w : ℂ | 0 < w.re ∧ w ≠ 1}) := by
  have hpath : IsPathConnected ({w : ℂ | 0 < w.re ∧ w ≠ 1}) := by
    refine ⟨2, by simp, fun w hw => ?_⟩
    have pos_comb : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < (1 - t) * 2 + t * w.re := by
      intro t ht0 ht1
      by_cases h0 : t = 0
      · subst h0; norm_num
      · nlinarith [hw.1, lt_of_le_of_ne ht0 (Ne.symm h0)]
    by_cases him : w.im = 0
    · have hre : w.re ≠ 1 := by
        intro h; apply hw.2; apply Complex.ext <;> simp [h, him]
      have seg : ∀ a b : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1}) →
          JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} a b := fun a b hab =>
        ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩,
          fun t => hab t t.2⟩
      have j1 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} 2 (2 + I) := seg 2 (2 + I) fun t ht => by
        refine ⟨by simp [Complex.real_smul]; linarith [ht.1, ht.2], fun h => ?_⟩
        have := congrArg Complex.re h; simp [Complex.real_smul] at this; linarith
      have j2 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} (2 + I) (w + I) := seg (2 + I) (w + I) fun t ht => by
        refine ⟨by simp [Complex.real_smul]; exact pos_comb ht.1 ht.2, fun h => ?_⟩
        have := congrArg Complex.im h; simp [Complex.real_smul, him] at this
      have j3 : JoinedIn {z : ℂ | 0 < z.re ∧ z ≠ 1} (w + I) w := seg (w + I) w fun t ht => by
        refine ⟨by simp [Complex.real_smul]; linarith [hw.1], fun h => ?_⟩
        have := congrArg Complex.re h; simp [Complex.real_smul] at this; exact hre (by linarith)
      exact (j1.trans j2).trans j3
    · refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • (2 : ℂ) + (t : ℝ) • w, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
      refine ⟨by simp [Complex.real_smul]; exact pos_comb t.2.1 t.2.2, fun h => ?_⟩
      have hre := congrArg Complex.re h
      have him' := congrArg Complex.im h
      simp [Complex.real_smul] at hre him'
      rcases him' with ht0 | hwi
      · rw [ht0] at hre; norm_num at hre
      · exact him hwi
  exact hpath.isConnected.isPreconnected

private noncomputable def em4HzMain (α : ℝ) (s : ℂ) : ℂ :=
  (α : ℂ) ^ (-s) +
  ((1 : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
  ((1 : ℂ) + (α : ℂ)) ^ (-s) / 2 +
  s * ((1 : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
  s * (s + 1) * (s + 2) * ((1 : ℂ) + (α : ℂ)) ^ (-s - 3) / 720

private lemma hurwitzZeta_em4_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      em4HzMain α s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum α s := by
  have hsne : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hhas := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hhas' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s) := by
    refine hhas.congr_fun fun n => ?_
    rw [one_div, Complex.cpow_neg]
  have htail_has : HasSum (fun m : ℕ => (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s))
      (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s - (α : ℂ) ^ (-s)) := by
    have htail' := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s))).mpr hhas'
    simpa [Nat.cast_add, Nat.cast_one] using htail'.congr_fun fun m => by push_cast; ring_nf
  have hpart : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) =
        (((1 : ℂ) + (α : ℂ)) ^ (1 - s) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (1 - s)) / (s - 1) +
        (((1 : ℂ) + (α : ℂ)) ^ (-s) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s)) / 2 +
        s * (((1 : ℂ) + (α : ℂ)) ^ (-s - 1) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12 -
        s * (s + 1) * (s + 2) *
          (((1 : ℂ) + (α : ℂ)) ^ (-s - 3) - ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ (-s - 3)) / 720 -
        s * (s + 1) * (s + 2) * (s + 3) * ∑ m ∈ Finset.range M, em4Term α m s := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hc : 0 < (k : ℝ) + 1 + α := by positivity
      have hcast0 : (((k : ℝ) + 1 + α : ℝ) : ℂ) = (1 : ℂ) + (k : ℂ) + (α : ℂ) := by push_cast; ring
      have hcast1 : (((k : ℝ) + 1 + α + 1 : ℝ) : ℂ) = (1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ) := by
        push_cast; ring
      have hst : ((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) =
          (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (1 - s) - ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (1 - s)) / (s - 1) +
          (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) - ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) / 2 +
          s * (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s - 1) -
            ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12 -
          s * (s + 1) * (s + 2) * (((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s - 3) -
            ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) + (α : ℂ)) ^ (-s - 3)) / 720 -
          s * (s + 1) * (s + 2) * (s + 3) * em4Term α k s := by
        simpa only [hcast0, hcast1, em4Term] using em4_unit_step hc hsne
      have hbase_k : ((1 + k : ℕ) : ℂ) + (α : ℂ) = (1 : ℂ) + (k : ℂ) + (α : ℂ) := by push_cast; ring
      have hlhs : ∑ m ∈ Finset.range (k + 1), (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s) =
          (∑ m ∈ Finset.range k, (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) +
            ((1 : ℂ) + (k : ℂ) + (α : ℂ)) ^ (-s) := by rw [Finset.sum_range_succ, hbase_k]
      rw [hlhs, congrArg₂ (· + ·) ih hst, Finset.sum_range_succ (f := fun m => em4Term α m s)]
      ring
  have ht_cpow : ∀ {z : ℂ}, z.re < 0 →
      Tendsto (fun M : ℕ => ((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ z) atTop (𝓝 0) := by
    intro z hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℕ, ‖((1 : ℂ) + (M : ℂ) + (α : ℂ)) ^ z‖ = (1 + (M : ℝ) + α) ^ z.re := fun M => by
      have hpos : 0 < 1 + (M : ℝ) + α := by positivity
      rw [show (1 : ℂ) + (M : ℂ) + (α : ℂ) = (((1 + (M : ℝ) + α : ℝ) : ℂ)) by push_cast; rfl]
      exact Complex.norm_cpow_eq_rpow_re_of_pos hpos z
    simp_rw [hnorm]
    have hpos_neg : 0 < -z.re := by linarith
    have hgrow : Tendsto (fun M : ℕ => 1 + (M : ℝ) + α) atTop atTop := by
      have : Tendsto (fun M : ℕ => (M : ℝ) + (1 + α)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact this.congr fun M => by ring
    simpa [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hpos_neg).comp hgrow
  have ht1 := ht_cpow (z := 1 - s) (by simp; linarith)
  have ht2 := ht_cpow (z := -s) (by simp; linarith)
  have ht3 := ht_cpow (z := -s - 1) (by simp; linarith)
  have ht4 := ht_cpow (z := -s - 3) (by simp; linarith)
  have ht_em : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, em4Term α m s) atTop (𝓝 (em4Sum α s)) :=
    (em4Sum_summable hα0 (by linarith : 0 < s.re)).hasSum.tendsto_sum_nat
  have ht_rhs : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (((1 + m : ℕ) : ℂ) + (α : ℂ)) ^ (-s)) atTop
      (𝓝 (((1 : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) +
        ((1 : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((1 : ℂ) + (α : ℂ)) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) * ((1 : ℂ) + (α : ℂ)) ^ (-s - 3) / 720 -
        s * (s + 1) * (s + 2) * (s + 3) * em4Sum α s)) := by
    simp_rw [hpart]
    have c1 := (tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (1 - s)).sub ht1).div_const (s - 1)
    have c2 := (tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (-s)).sub ht2).div_const (2 : ℂ)
    have c3 := ((tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (-s - 1)).sub ht3).const_mul s).div_const (12 : ℂ)
    have c4 := ((tendsto_const_nhds (x := ((1 : ℂ) + (α : ℂ)) ^ (-s - 3)).sub ht4).const_mul
      (s * (s + 1) * (s + 2))).div_const (720 : ℂ)
    have c5 := ht_em.const_mul (s * (s + 1) * (s + 2) * (s + 3))
    simpa using (((c1.add c2).add c3).sub c4).sub c5
  have heq := tendsto_nhds_unique htail_has.tendsto_sum_nat ht_rhs
  have : HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      (α : ℂ) ^ (-s) + (HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s - (α : ℂ) ^ (-s)) := by ring
  rw [this, heq]; unfold em4HzMain; ring

private lemma hurwitzZeta_em4_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (α : UnitAddCircle) s =
      em4HzMain α s - s * (s + 1) * (s + 2) * (s + 3) * em4Sum α s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  let f : ℂ → ℂ := fun w => HurwitzZeta.hurwitzZeta (α : UnitAddCircle) w
  let g : ℂ → ℂ := fun w => em4HzMain α w - w * (w + 1) * (w + 2) * (w + 3) * em4Sum α w
  have ha_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have h1a_ne : ((1 : ℂ) + (α : ℂ)) ≠ 0 := by
    have hp : 0 < 1 + α := by positivity
    rw [show (1 : ℂ) + (α : ℂ) = (((1 + α : ℝ) : ℂ)) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have hf : AnalyticOnNhd ℂ f U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU_open
    exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hw.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU_open
    have d0 : DifferentiableAt ℂ (fun z => (α : ℂ) ^ (-z)) w :=
      (differentiableAt_id.neg).const_cpow (Or.inl ha_ne)
    have d1 : DifferentiableAt ℂ (fun z => ((1 : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1)) w :=
      ((differentiableAt_id.const_sub 1).const_cpow (Or.inl h1a_ne)).div
        (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hw.2)
    have d2 : DifferentiableAt ℂ (fun z => ((1 : ℂ) + (α : ℂ)) ^ (-z) / 2) w :=
      ((differentiableAt_id.neg).const_cpow (Or.inl h1a_ne)).div_const 2
    have d3 : DifferentiableAt ℂ (fun z => z * ((1 : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) w :=
      (differentiableAt_id.mul ((differentiableAt_id.neg.sub_const 1).const_cpow
        (Or.inl h1a_ne))).div_const 12
    have d4 : DifferentiableAt ℂ (fun z => z * (z + 1) * (z + 2) * ((1 : ℂ) + (α : ℂ)) ^ (-z - 3) / 720) w :=
      (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
        (differentiableAt_id.add_const 2)).mul
        ((differentiableAt_id.neg.sub_const 3).const_cpow (Or.inl h1a_ne))).div_const 720
    have d5 : DifferentiableAt ℂ (fun z => z * (z + 1) * (z + 2) * (z + 3) * em4Sum α z) w :=
      (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
        (differentiableAt_id.add_const 2)).mul (differentiableAt_id.add_const 3)).mul
        (em4Sum_differentiableAt hα0 hw.1)
    have dmain : DifferentiableAt ℂ (em4HzMain α) w := (((d0.add d1).add d2).add d3).sub d4
    exact (dmain.sub d5).differentiableWithinAt
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    refine eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)) fun w hw => ?_
    exact hurwitzZeta_em4_of_one_lt_re hα0 hα1 hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_rightHalf_compl_one
    (⟨by simp, by norm_num⟩ : (2 : ℂ) ∈ U) hev ⟨hs, h1⟩

private lemma zmod_Icc_sum {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ j : ZMod q, f j) = ∑ a ∈ Finset.Icc 1 q, f (a : ZMod q) := by
  have hq : 0 < q := NeZero.pos q
  symm
  refine Finset.sum_nbij (fun a => (a : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hmod : a % q = b % q := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
    by_cases haq : a = q
    · by_cases hbq : b = q
      · exact haq.trans hbq.symm
      · exfalso
        have hblt : b < q := lt_of_le_of_ne hb.2 hbq
        rw [haq, Nat.mod_self, Nat.mod_eq_of_lt hblt] at hmod; omega
    · by_cases hbq : b = q
      · exfalso
        have halt : a < q := lt_of_le_of_ne ha.2 haq
        rw [hbq, Nat.mod_self, Nat.mod_eq_of_lt halt] at hmod; omega
      · have halt : a < q := lt_of_le_of_ne ha.2 haq
        have hblt : b < q := lt_of_le_of_ne hb.2 hbq
        rwa [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at hmod
  · intro j _
    by_cases hj : j.val = 0
    · refine ⟨q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq, le_rfl⟩), ?_⟩
      have hj0 : j = 0 := by
        have := ZMod.natCast_zmod_val j; rw [hj, Nat.cast_zero] at this; exact this.symm
      simp [hj0]
    · refine ⟨j.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj, (ZMod.val_lt j).le⟩), ?_⟩
      exact ZMod.natCast_zmod_val j

private lemma toAddCircle_of_Icc {q a : ℕ} [NeZero q] (ha : a ∈ Finset.Icc 1 q) :
    ZMod.toAddCircle (a : ZMod q) = (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := by
  rw [Finset.mem_Icc] at ha; rw [ZMod.toAddCircle_apply]
  by_cases haq : a = q
  · subst haq
    have hq0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
    rw [ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, zero_div, div_self hq0]
    exact (AddCircle.coe_period (1 : ℝ)).symm.trans (by simp)
  · have halt : a < q := lt_of_le_of_ne ha.2 haq
    rw [ZMod.val_natCast_of_lt halt]

private lemma cpow_ofReal_mul_shift {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (s k : ℂ) :
    (q : ℂ) ^ (-s) * ((x / q : ℝ) : ℂ) ^ (k - s) = (x : ℂ) ^ (k - s) / (q : ℂ) ^ k := by
  have h1 : ((x / q : ℝ) : ℂ) ^ (k - s) = ((x : ℝ) : ℂ) ^ (k - s) * ((q⁻¹ : ℝ) : ℂ) ^ (k - s) := by
    rw [← Complex.mul_cpow_ofReal_nonneg hx.le (inv_nonneg.mpr hq.le)]
    congr 1; push_cast; ring
  have h2 : ((q⁻¹ : ℝ) : ℂ) ^ (k - s) = (q : ℂ) ^ (-(k - s)) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
      if_neg (by rw [Complex.arg_eq_pi_iff]; rintro ⟨h, _⟩; simp at h; linarith),
      Complex.cpow_neg]
  rw [h1, h2]
  have hadd : (q : ℂ) ^ (-s) * (q : ℂ) ^ (-(k - s)) = (q : ℂ) ^ (-k) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
    congr 1; ring
  calc (q : ℂ) ^ (-s) * ((x : ℂ) ^ (k - s) * (q : ℂ) ^ (-(k - s)))
      = (x : ℂ) ^ (k - s) * ((q : ℂ) ^ (-s) * (q : ℂ) ^ (-(k - s))) := by ring
    _ = (x : ℂ) ^ (k - s) / (q : ℂ) ^ k := by rw [hadd, Complex.cpow_neg, div_eq_mul_inv]

private noncomputable def em4Aq (q x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) / ((q : ℂ) * (s - 1)) + 1 / 2 + (q : ℂ) * s / (12 * (x : ℂ)) -
    (q : ℂ) ^ 3 * s * (s + 1) * (s + 2) / (720 * (x : ℂ) ^ 3)

private lemma q_mul_em4HzMain {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (s : ℂ) :
    (q : ℂ) ^ (-s) * em4HzMain (x / q) s =
      (x : ℂ) ^ (-s) + em4Aq q (q + x) s * ((q + x : ℝ) : ℂ) ^ (-s) := by
  have hqx : 0 < q + x := by linarith
  have hqx_ne : ((q + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqx.ne'
  have hc0 : (q : ℂ) ^ (-s) * ((x / q : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) := by
    simpa using cpow_ofReal_mul_shift hq hx s 0
  have hc1a : (1 : ℂ) + ((x / q : ℝ) : ℂ) = (((q + x) / q : ℝ) : ℂ) := by
    push_cast; field_simp [hq.ne']
  have hc1 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (1 - s) =
      ((q + x : ℝ) : ℂ) ^ (1 - s) / (q : ℂ) := by
    simpa using cpow_ofReal_mul_shift hq hqx s 1
  have hc2 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s) = ((q + x : ℝ) : ℂ) ^ (-s) := by
    simpa using cpow_ofReal_mul_shift hq hqx s 0
  have hc3 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 1) =
      (q : ℂ) * ((q + x : ℝ) : ℂ) ^ (-s - 1) := by
    have := cpow_ofReal_mul_shift hq hqx s (-1)
    rw [show (-1 : ℂ) - s = -s - 1 by ring, Complex.cpow_neg_one, div_inv_eq_mul] at this
    exact this.trans (mul_comm _ _)
  have hc4 : (q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 3) =
      (q : ℂ) ^ 3 * ((q + x : ℝ) : ℂ) ^ (-s - 3) := by
    have := cpow_ofReal_mul_shift hq hqx s (-3)
    rw [show (-3 : ℂ) - s = -s - 3 by ring] at this
    rw [this]
    have hq3 : (q : ℂ) ^ (-3 : ℂ) = ((q : ℂ) ^ 3)⁻¹ := by
      rw [Complex.cpow_neg]; norm_cast
    rw [hq3, div_inv_eq_mul, mul_comm]
  have hp1 : ((q + x : ℝ) : ℂ) ^ (1 - s) = ((q + x : ℝ) : ℂ) * ((q + x : ℝ) : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) hqx_ne, Complex.cpow_one]
  have hpm1 : ((q + x : ℝ) : ℂ) ^ (-s - 1) = ((q + x : ℝ) : ℂ)⁻¹ * ((q + x : ℝ) : ℂ) ^ (-s) := by
    rw [show (-s - 1 : ℂ) = (-1 : ℂ) + (-s) by ring, Complex.cpow_add (-1) (-s) hqx_ne,
      Complex.cpow_neg_one]
  have hpm3 : ((q + x : ℝ) : ℂ) ^ (-s - 3) = (((q + x : ℝ) : ℂ)⁻¹ ^ 3) * ((q + x : ℝ) : ℂ) ^ (-s) := by
    rw [show (-s - 3 : ℂ) = (-3 : ℂ) + (-s) by ring, Complex.cpow_add (-3) (-s) hqx_ne,
      Complex.cpow_neg]
    norm_cast; rw [inv_pow]
  unfold em4HzMain
  rw [mul_sub, mul_add, mul_add, mul_add, hc1a, hc0]
  rw [show (q : ℂ) ^ (-s) * ((((q + x) / q : ℝ) : ℂ) ^ (1 - s) / (s - 1)) =
      ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (1 - s)) / (s - 1) by ring, hc1,
    show (q : ℂ) ^ (-s) * ((((q + x) / q : ℝ) : ℂ) ^ (-s) / 2) =
      ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s)) / 2 by ring, hc2,
    show (q : ℂ) ^ (-s) * (s * (((q + x) / q : ℝ) : ℂ) ^ (-s - 1) / 12) =
      s * ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 1)) / 12 by ring, hc3,
    show (q : ℂ) ^ (-s) * (s * (s + 1) * (s + 2) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 3) / 720) =
      s * (s + 1) * (s + 2) * ((q : ℂ) ^ (-s) * (((q + x) / q : ℝ) : ℂ) ^ (-s - 3)) / 720 by ring, hc4]
  rw [hp1, hpm1, hpm3]
  unfold em4Aq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


private lemma exp_bound_n6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)| ≤
      |x| ^ 6 * (7 / 4320) := by
  have h := Real.exp_bound hx (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢; linarith [h]

private lemma log_bounds_of_exp8 {a lo hi : ℝ} (ha : 0 < a)
    (hlo : Real.exp (lo / 8) ^ 8 < a) (hhi : a < Real.exp (hi / 8) ^ 8) :
    lo < Real.log a ∧ Real.log a < hi := by
  have e8 : ∀ t : ℝ, Real.exp (t / 8) ^ 8 = Real.exp t := fun t => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e8] at hlo hhi
  exact ⟨(Real.lt_log_iff_exp_lt ha).mpr hlo, (Real.log_lt_iff_lt_exp ha).mpr hhi⟩

private lemma log2_bounds : (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 :=
  ⟨Real.log_two_gt_d9.trans' (by norm_num), Real.log_two_lt_d9.trans (by norm_num)⟩

private lemma log3_bounds : (1098611 / 1000000 : ℝ) < Real.log 3 ∧ Real.log 3 < 1098614 / 1000000 := by
  apply log_bounds_of_exp8 (by norm_num)
  · have h := exp_bound_n6 (x := (1098611 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : Real.exp ((1098611 / 1000000 : ℝ) / 8) < 5736013 / 5000000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((1098611 / 1000000 : ℝ) / 8) := (Real.exp_pos _).le
    calc Real.exp ((1098611 / 1000000 : ℝ) / 8) ^ 8 < (5736013 / 5000000 : ℝ) ^ 8 := by gcongr
      _ < 3 := by norm_num
  · have h := exp_bound_n6 (x := (1098614 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : (11472029 / 10000000 : ℝ) < Real.exp ((1098614 / 1000000 : ℝ) / 8) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (3 : ℝ) < (11472029 / 10000000 : ℝ) ^ 8 := by norm_num
      _ < Real.exp ((1098614 / 1000000 : ℝ) / 8) ^ 8 := by gcongr

private lemma log4_bounds : (1386294 / 1000000 : ℝ) < Real.log 4 ∧ Real.log 4 < 1386296 / 1000000 := by
  have h : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  rw [h]; constructor <;> linarith [log2_bounds.1, log2_bounds.2]

private lemma log5_bounds : (1609435 / 1000000 : ℝ) < Real.log 5 ∧ Real.log 5 < 1609441 / 1000000 := by
  apply log_bounds_of_exp8 (by norm_num)
  · have h := exp_bound_n6 (x := (1609435 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : Real.exp ((1609435 / 1000000 : ℝ) / 8) < 6114221 / 5000000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((1609435 / 1000000 : ℝ) / 8) := (Real.exp_pos _).le
    calc Real.exp ((1609435 / 1000000 : ℝ) / 8) ^ 8 < (6114221 / 5000000 : ℝ) ^ 8 := by gcongr
      _ < 5 := by norm_num
  · have h := exp_bound_n6 (x := (1609441 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : (382139 / 312500 : ℝ) < Real.exp ((1609441 / 1000000 : ℝ) / 8) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (5 : ℝ) < (382139 / 312500 : ℝ) ^ 8 := by norm_num
      _ < Real.exp ((1609441 / 1000000 : ℝ) / 8) ^ 8 := by gcongr

private lemma log6_bounds : (1791758 / 1000000 : ℝ) < Real.log 6 ∧ Real.log 6 < 1791762 / 1000000 := by
  have h : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h]; constructor <;> linarith [log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2]

private lemma log7_bounds : (1945907 / 1000000 : ℝ) < Real.log 7 ∧ Real.log 7 < 1945916 / 1000000 := by
  apply log_bounds_of_exp8 (by norm_num)
  · have h := exp_bound_n6 (x := (1945907 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : Real.exp ((1945907 / 1000000 : ℝ) / 8) < 12753727 / 10000000 := by
      have := (abs_le.mp h).2; norm_num at this; linarith
    have h0 : 0 ≤ Real.exp ((1945907 / 1000000 : ℝ) / 8) := (Real.exp_pos _).le
    calc Real.exp ((1945907 / 1000000 : ℝ) / 8) ^ 8 < (12753727 / 10000000 : ℝ) ^ 8 := by gcongr
      _ < 7 := by norm_num
  · have h := exp_bound_n6 (x := (1945916 / 1000000 : ℝ) / 8) (by norm_num)
    have h1 : (6376867 / 5000000 : ℝ) < Real.exp ((1945916 / 1000000 : ℝ) / 8) := by
      have := (abs_le.mp h).1; norm_num at this; linarith
    calc (7 : ℝ) < (6376867 / 5000000 : ℝ) ^ 8 := by norm_num
      _ < Real.exp ((1945916 / 1000000 : ℝ) / 8) ^ 8 := by gcongr

private lemma log8_bounds : (2079441 / 1000000 : ℝ) < Real.log 8 ∧ Real.log 8 < 2079444 / 1000000 := by
  have h : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
  rw [h]; constructor <;> linarith [log2_bounds.1, log2_bounds.2]

private lemma log9_bounds : (2197222 / 1000000 : ℝ) < Real.log 9 ∧ Real.log 9 < 2197228 / 1000000 := by
  have h : Real.log 9 = 2 * Real.log 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; ring
  rw [h]; constructor <;> linarith [log3_bounds.1, log3_bounds.2]

private lemma inv_sqrt_bounds_of_sq {n a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : a ^ 2 * n ≤ 1) (h2 : 1 ≤ b ^ 2 * n) (hn : 0 < n) :
    a ≤ (Real.sqrt n)⁻¹ ∧ (Real.sqrt n)⁻¹ ≤ b := by
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsq1 : Real.sqrt n ≤ a⁻¹ := by
    rw [Real.sqrt_le_iff]; refine ⟨(inv_pos.mpr ha).le, ?_⟩
    rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith)
  have hsq2 : b⁻¹ ≤ Real.sqrt n := by
    rw [Real.le_sqrt (inv_pos.mpr hb).le hn.le, inv_pow, ← one_div]
    exact (div_le_iff₀ (sq_pos_of_pos hb)).mpr (by linarith)
  exact ⟨(le_inv_comm₀ hs0 ha).mp hsq1, (inv_le_comm₀ hb hs0).mp hsq2⟩

private lemma inv_sqrt2_bounds : (707106 / 1000000 : ℝ) ≤ (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ ≤ 707107 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt3_bounds : (577350 / 1000000 : ℝ) ≤ (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ ≤ 577351 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt4_eq : (Real.sqrt 4)⁻¹ = (1 / 2 : ℝ) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma inv_sqrt5_bounds : (447213 / 1000000 : ℝ) ≤ (Real.sqrt 5)⁻¹ ∧ (Real.sqrt 5)⁻¹ ≤ 447214 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt6_bounds : (408248 / 1000000 : ℝ) ≤ (Real.sqrt 6)⁻¹ ∧ (Real.sqrt 6)⁻¹ ≤ 408249 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt7_bounds : (377964 / 1000000 : ℝ) ≤ (Real.sqrt 7)⁻¹ ∧ (Real.sqrt 7)⁻¹ ≤ 377965 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt8_bounds : (353553 / 1000000 : ℝ) ≤ (Real.sqrt 8)⁻¹ ∧ (Real.sqrt 8)⁻¹ ≤ 353554 / 1000000 :=
  inv_sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt9_eq : (Real.sqrt 9)⁻¹ = (1 / 3 : ℝ) := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma cpow_half_it_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) =
      ((Real.sqrt x)⁻¹ : ℂ) * Complex.exp (-((t * Real.log x : ℝ) : ℂ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
  have hexp : (Real.log x : ℂ) * -(1 / 2 + (t : ℂ) * I) =
      ((-(Real.log x / 2) : ℝ) : ℂ) + -((t * Real.log x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
  congr 1
  have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_one_div]
  rw [hsq, Real.exp_neg, ← Complex.ofReal_inv]

private lemma norm_exp_I_eq_one (t : ℝ) : ‖Complex.exp ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_exp_neg_I_eq_one (t : ℝ) : ‖Complex.exp ((-(t : ℝ) : ℂ) * I)‖ = 1 := by
  simpa using norm_exp_I_eq_one (-t)

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h1 : ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ =
      ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ := by
    have heq : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
        Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, norm_mul, norm_exp_I_eq_one, one_mul]
  rw [h1]
  have hre : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).re = Real.cos (a - b) - 1 := by simp [Complex.exp_re]
  have him : (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1).im = Real.sin (a - b) := by simp [Complex.exp_im]
  have hsq : ‖Complex.exp (((a - b : ℝ) : ℂ) * I) - 1‖ ^ 2 ≤ (a - b) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := a - b), Real.cos_sq_add_sin_sq (a - b)]
  nlinarith [norm_nonneg (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1), sq_abs (a - b), abs_nonneg (a - b)]

private lemma norm_complex_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

private lemma norm_le_one_of_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ‖(a : ℂ) + (b : ℂ) * I‖ ≤ 1 := by
  have hsq : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [sq] using h
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * I)]

private lemma norm_le_of_sq {z : ℂ} {B : ℝ} (_hB : 0 ≤ B) (h : z.re ^ 2 + z.im ^ 2 ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  have hsq : ‖z‖ ^ 2 ≤ B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; exact h
  nlinarith [norm_nonneg z]

private lemma norm_ge_of_sq {z : ℂ} {B : ℝ} (_hB : 0 ≤ B) (h : B ^ 2 ≤ z.re ^ 2 + z.im ^ 2) :
    B ≤ ‖z‖ := by
  have hsq : B ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; exact h
  nlinarith [norm_nonneg z]

private lemma cpow2_step {z w w' : ℂ} {ε δ : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h1 : ‖z - w‖ ≤ ε) (h2 : ‖w ^ 2 - w'‖ ≤ δ) :
    ‖z ^ 2 - w'‖ ≤ 2 * ε + δ := by
  have hsq : ‖z ^ 2 - w ^ 2‖ ≤ 2 * ε := by
    have : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
    rw [this, norm_mul]
    nlinarith [norm_add_le z w, norm_nonneg (z - w), norm_nonneg (z + w)]
  calc ‖z ^ 2 - w'‖ = ‖(z ^ 2 - w ^ 2) + (w ^ 2 - w')‖ := by ring_nf
    _ ≤ ‖z ^ 2 - w ^ 2‖ + ‖w ^ 2 - w'‖ := norm_add_le _ _
    _ ≤ 2 * ε + δ := by linarith

private lemma cis_small_approx {t q c0 s0 ε : ℝ} (hq : |q| ≤ 1)
    (h : |t - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε) :
    ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤ ε := by
  have h1 : ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)‖ ≤ |t - q| := by
    have h0 := norm_exp_I_sub_le (-t) (-q)
    rw [show |-t - -q| = |t - q| by rw [show -t - -q = -(t - q) by ring, abs_neg]] at h0
    simpa using h0
  have h2 : ‖Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖ ≤
      |Real.cos q - c0| + |-Real.sin q - s0| := by
    have hle := norm_complex_le_re_im (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))
    simpa [Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg] using hle
  have hc := Real.cos_bound hq; have hs := Real.sin_bound hq
  have h3 : |Real.cos q - c0| ≤ |q| ^ 4 * (5 / 96) + |(1 - q ^ 2 / 2) - c0| := by
    calc |Real.cos q - c0| = |(Real.cos q - (1 - q ^ 2 / 2)) + ((1 - q ^ 2 / 2) - c0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have h4 : |-Real.sin q - s0| ≤ |q| ^ 5 / 100 + |-(q - q ^ 3 / 6) - s0| := by
    calc |-Real.sin q - s0| = |-(Real.sin q - (q - q ^ 3 / 6)) + (-(q - q ^ 3 / 6) - s0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_neg]
      _ ≤ _ := by linarith
  calc ‖Complex.exp ((-(t : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I)‖
      = ‖(Complex.exp ((-(t : ℝ) : ℂ) * I) - Complex.exp ((-(q : ℝ) : ℂ) * I)) +
          (Complex.exp ((-(q : ℝ) : ℂ) * I) - ((c0 : ℂ) + (s0 : ℂ) * I))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε := by linarith

private lemma cis_16_approx {θ q c0 s0 c1 s1 c2 s2 c3 s3 c4 s4 ε0 ε : ℝ}
    (hq : |q| ≤ 1)
    (h0 : |θ / 16 - q| + |q| ^ 4 * (5 / 96) + |q| ^ 5 / 100 +
      |(1 - q ^ 2 / 2) - c0| + |-(q - q ^ 3 / 6) - s0| ≤ ε0)
    (hsq0 : c0 ^ 2 + s0 ^ 2 ≤ 1) (hsq1 : c1 ^ 2 + s1 ^ 2 ≤ 1)
    (hsq2 : c2 ^ 2 + s2 ^ 2 ≤ 1) (hsq3 : c3 ^ 2 + s3 ^ 2 ≤ 1)
    (hstep : 16 * ε0 +
      8 * (|(c0 ^ 2 - s0 ^ 2) - c1| + |2 * c0 * s0 - s1|) +
      4 * (|(c1 ^ 2 - s1 ^ 2) - c2| + |2 * c1 * s1 - s2|) +
      2 * (|(c2 ^ 2 - s2 ^ 2) - c3| + |2 * c2 * s2 - s3|) +
      (|(c3 ^ 2 - s3 ^ 2) - c4| + |2 * c3 * s3 - s4|) ≤ ε) :
    ‖Complex.exp ((-(θ : ℝ) : ℂ) * I) - ((c4 : ℂ) + (s4 : ℂ) * I)‖ ≤ ε := by
  have heq : ∀ u : ℝ, Complex.exp ((-(u : ℝ) : ℂ) * I) ^ 2 = Complex.exp ((-((2 * u : ℝ)) : ℂ) * I) := fun u => by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsqerr : ∀ a b a' b' : ℝ,
      ‖((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)‖ ≤ |(a ^ 2 - b ^ 2) - a'| + |2 * a * b - b'| := by
    intro a b a' b'
    have hle := norm_complex_le_re_im (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I))
    have hre : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).re = (a ^ 2 - b ^ 2) - a' := by simp [sq]
    have him : (((a : ℂ) + (b : ℂ) * I) ^ 2 - ((a' : ℂ) + (b' : ℂ) * I)).im = 2 * a * b - b' := by
      simp [sq]; ring
    rwa [hre, him] at hle
  have hz : ∀ u : ℝ, ‖Complex.exp ((-(u : ℝ) : ℂ) * I)‖ ≤ 1 := fun u => by
    simpa using (norm_exp_I_eq_one (-u)).le
  have h1 := cis_small_approx hq h0
  have h2 := cpow2_step (hz (θ / 16)) (norm_le_one_of_sq hsq0) h1 (hsqerr c0 s0 c1 s1)
  rw [heq] at h2
  have h3 := cpow2_step (hz (2 * (θ / 16))) (norm_le_one_of_sq hsq1) h2 (hsqerr c1 s1 c2 s2)
  rw [heq] at h3
  have h4 := cpow2_step (hz (2 * (2 * (θ / 16)))) (norm_le_one_of_sq hsq2) h3 (hsqerr c2 s2 c3 s3)
  rw [heq] at h4
  have h5 := cpow2_step (hz (2 * (2 * (2 * (θ / 16))))) (norm_le_one_of_sq hsq3) h4 (hsqerr c3 s3 c4 s4)
  rw [heq] at h5
  have h16 : 2 * (2 * (2 * (2 * (θ / 16)))) = θ := by ring
  rw [h16] at h5
  linarith

private lemma cis_step_mul {u u' v v' z' : ℂ} {εu εv δ εtot : ℝ}
    (hu : ‖u - u'‖ ≤ εu) (hv : ‖v - v'‖ ≤ εv)
    (hvn : ‖v‖ ≤ 1) (hu'n : ‖u'‖ ≤ 1)
    (heps : εu + εv + δ ≤ εtot)
    (hprod : ‖u' * v' - z'‖ ≤ δ) :
    ‖u * v - z'‖ ≤ εtot := by
  have hid : u * v - z' = (u - u') * v + u' * (v - v') + (u' * v' - z') := by ring
  rw [hid]
  have t1 := norm_add_le ((u - u') * v + u' * (v - v')) (u' * v' - z')
  have t2 := norm_add_le ((u - u') * v) (u' * (v - v'))
  have m1 : ‖(u - u') * v‖ ≤ εu * 1 := by
    rw [norm_mul]; exact mul_le_mul hu hvn (norm_nonneg _) (le_trans (norm_nonneg _) hu)
  have m2 : ‖u' * (v - v')‖ ≤ 1 * εv := by
    rw [norm_mul]; exact mul_le_mul hu'n hv (norm_nonneg _) zero_le_one
  linarith



private lemma em4Term_hasDerivAt {α : ℝ} (hα : 0 < α) (m : ℕ) (s₀ : ℂ) :
    HasDerivAt (em4Term α m)
      (-∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((((m : ℝ) + 1 + α) + u : ℝ) : ℂ) ^ (-s₀ - 4) *
        Complex.log ((((m : ℝ) + 1 + α) + u : ℝ) : ℂ)) s₀ := by
  set c : ℝ := (m : ℝ) + 1 + α
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : 0 < c := by linarith
  let F : ℂ → ℝ → ℂ := fun s u => (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4)
  let F' : ℂ → ℝ → ℂ := fun s u => -(F s u) * Complex.log ((c + u : ℝ) : ℂ)
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc (0 : ℝ) 1) := by
    intro s
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by unfold bern4; fun_prop)) ?_
    intro u hu
    have hcu : 0 < c + u := by linarith [hu.1]
    exact (hasDerivAt_ofReal_add_cpow hcu (-s - 4)).continuousAt.continuousWithinAt
  have hcont_F' : ContinuousOn (F' s₀) (uIcc (0 : ℝ) 1) :=
    (hcont_F s₀).neg.mul (continuousOn_log_add hc)
  let B : ℝ := max (c ^ (-(s₀.re - 1) - 4)) ((c + 1) ^ (-(s₀.re - 1) - 4))
  let L : ℝ := Real.log (c + 1)
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (F := F) (F' := F') (bound := fun _ => B * L)
    (Eventually.of_forall fun s => ((hcont_F s).aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    ((hcont_F s₀).intervalIntegrable)
    ((hcont_F'.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    (Eventually.of_forall fun u hu s hs => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu1 : 1 ≤ c + u := by linarith [hu.1]
      have hcu : 0 < c + u := by linarith
      have hcu_lo : c ≤ c + u := by linarith [hu.1]
      have hcu_hi : c + u ≤ c + 1 := by linarith [hu.2]
      have hre_lo : s₀.re - 1 ≤ s.re := by
        have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have hlt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        linarith [(abs_le.mp (hd.trans hlt.le)).1]
      have hbern : ‖(bern4 u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_bern4_le hu.1.le hu.2]
      have hlog : ‖Complex.log ((c + u : ℝ) : ℂ)‖ ≤ L := by
        rw [← Complex.ofReal_log hcu.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hcu1)]
        exact Real.log_le_log hcu hcu_hi
      have hpow : ‖((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ B := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hcu]
        have hre : (-s - 4).re = -s.re - 4 := by simp
        rw [hre]
        have h1 : (c + u) ^ (-s.re - 4) ≤ (c + u) ^ (-(s₀.re - 1) - 4) :=
          Real.rpow_le_rpow_of_exponent_le hcu1 (by linarith)
        rcases le_or_gt (0 : ℝ) (-(s₀.re - 1) - 4) with he | he
        · exact h1.trans (le_trans (Real.rpow_le_rpow hcu.le hcu_hi he) (le_max_right _ _))
        · exact h1.trans (le_trans (Real.rpow_le_rpow_of_nonpos hc hcu_lo he.le) (le_max_left _ _))
      simp only [F', F, norm_mul, norm_neg]
      have h1 : ‖(bern4 u : ℂ)‖ * ‖((c + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ 1 * B :=
        mul_le_mul hbern hpow (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul h1 hlog (norm_nonneg _) (by linarith [le_trans (norm_nonneg _) hpow])
      linarith)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun u hu s _ => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have hcuC : ((c + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcu.ne'
      have hd_exp : HasDerivAt (fun w : ℂ => -w - 4) (-1 : ℂ) s := by
        simpa using (hasDerivAt_id s).neg.sub_const (4 : ℂ)
      have hd_pow := hd_exp.const_cpow (Or.inl hcuC)
      have hd_mul := hd_pow.const_mul (bern4 u : ℂ)
      exact hd_mul.congr_deriv (by dsimp only [F', F]; ring))
  have hneg : ∫ u in (0 : ℝ)..1, F' s₀ u =
      -∫ u in (0 : ℝ)..1, (bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s₀ - 4) *
        Complex.log ((c + u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext u; dsimp only [F', F]; ring
  rw [hneg] at hres
  exact hres.2

private noncomputable def logTail4 (a x : ℝ) : ℝ :=
  (Real.log x / a + 1 / a ^ 2) * x ^ (-a) / 720

private lemma integral_log_rpow_eq4 {c a : ℝ} (hc : 1 ≤ c) (ha : 0 < a) :
    ∫ u in (0 : ℝ)..1, (1 / 720 : ℝ) * ((c + u) ^ (-a - 1) * Real.log (c + u)) =
      logTail4 a c - logTail4 a (c + 1) := by
  let F : ℝ → ℝ := fun u => -logTail4 a (c + u)
  have hF : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 / 720 : ℝ) * ((c + u) ^ (-a - 1) * Real.log (c + u))) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hcu : 0 < c + u := by linarith [hu.1]
    have h1 : HasDerivAt (fun t : ℝ => c + t) 1 u := by simpa using (hasDerivAt_id u).const_add c
    have hlog : HasDerivAt (fun t : ℝ => Real.log (c + t) / a + 1 / a ^ 2) ((1 / (c + u)) / a) u := by
      have hl : HasDerivAt (fun t : ℝ => Real.log (c + t)) (1 / (c + u)) u := by
        simpa using h1.log hcu.ne'
      exact (hl.div_const a).add_const (1 / a ^ 2)
    have hpow : HasDerivAt (fun t : ℝ => (c + t) ^ (-a)) ((-a) * (c + u) ^ (-a - 1)) u := by
      simpa using h1.rpow_const (p := -a) (Or.inl hcu.ne')
    have hmul := ((hlog.mul hpow).div_const 720).neg
    refine hmul.congr_deriv ?_
    have hpow_step : (c + u) ^ (-a) / (c + u) = (c + u) ^ (-a - 1) := by
      rw [Real.rpow_sub hcu, Real.rpow_one]
    have ha0 : a ≠ 0 := ha.ne'
    have hcu0 : c + u ≠ 0 := hcu.ne'
    have h1eq : (1 / (c + u) / a * (c + u) ^ (-a)) = (c + u) ^ (-a - 1) / a := by
      rw [← hpow_step]; field_simp [ha0, hcu0]
    rw [h1eq]
    field_simp [ha0]
    ring
  have hint : IntervalIntegrable (fun u : ℝ => (1 / 720 : ℝ) * ((c + u) ^ (-a - 1) * Real.log (c + u))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
    · intro u hu
      have hcu : 0 < c + u := by linarith [hu.1]
      exact ((Real.continuousAt_rpow_const (c + u) (-a - 1) (Or.inl hcu.ne')).comp
        (continuousAt_const.add continuousAt_id)).continuousWithinAt
    · intro u hu
      have hcu : 0 < c + u := by linarith [hu.1]
      exact ((Real.continuousAt_log hcu.ne').comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, add_zero]; ring

private lemma telescoping_logTail4_hasSum {α : ℝ} (hα : 0 < α) {a : ℝ} (ha : 1 < a) :
    HasSum (fun m : ℕ => logTail4 a ((m : ℝ) + (1 + α)) - logTail4 a (((m + 1 : ℕ) : ℝ) + (1 + α)))
      (logTail4 a (1 + α)) := by
  have ha0 : 0 < a := by linarith
  have hnonneg : ∀ m : ℕ, 0 ≤ logTail4 a ((m : ℝ) + (1 + α)) - logTail4 a (((m + 1 : ℕ) : ℝ) + (1 + α)) := by
    intro m
    have hc : 1 ≤ (m : ℝ) + (1 + α) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have heq := integral_log_rpow_eq4 hc ha0
    have hc1 : ((m : ℝ) + (1 + α)) + 1 = ((m + 1 : ℕ) : ℝ) + (1 + α) := by push_cast; ring
    rw [hc1] at heq
    rw [← heq]
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
    have hcu1 : 1 ≤ ((m : ℝ) + (1 + α)) + u := by linarith [hu.1]
    have hcu : 0 < ((m : ℝ) + (1 + α)) + u := by linarith
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hcu.le _) (Real.log_nonneg hcu1))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      (logTail4 a ((m : ℝ) + (1 + α)) - logTail4 a (((m + 1 : ℕ) : ℝ) + (1 + α))) =
      logTail4 a (1 + α) - logTail4 a ((M : ℝ) + (1 + α)) := by
    intro M; induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [hsum]
  have ht : Tendsto (fun M : ℕ => logTail4 a ((M : ℝ) + (1 + α))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun M : ℕ => (M : ℝ) + (1 + α)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hupper : Tendsto (fun M : ℕ =>
        (((M : ℝ) + (1 + α)) ^ (-(a - 1)) / a + ((M : ℝ) + (1 + α)) ^ (-a) / a ^ 2) / 720) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun M : ℕ => ((M : ℝ) + (1 + α)) ^ (-(a - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < a - 1)).comp hbase
      have ht2 : Tendsto (fun M : ℕ => ((M : ℝ) + (1 + α)) ^ (-a)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop ha0).comp hbase
      simpa using ((ht1.div_const a).add (ht2.div_const (a ^ 2))).div_const 720
    refine squeeze_zero (fun M => ?_) (fun M => ?_) hupper
    · have hm1 : 1 ≤ (M : ℝ) + (1 + α) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have hm0 : 0 < (M : ℝ) + (1 + α) := by linarith
      unfold logTail4
      exact div_nonneg (mul_nonneg (add_nonneg (div_nonneg (Real.log_nonneg hm1) ha0.le) (by positivity))
        (Real.rpow_nonneg hm0.le _)) (by norm_num)
    · have hm0 : 0 < (M : ℝ) + (1 + α) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      unfold logTail4
      have hlog : Real.log ((M : ℝ) + (1 + α)) ≤ (M : ℝ) + (1 + α) := by
        linarith [Real.log_le_sub_one_of_pos hm0]
      have hrp : ((M : ℝ) + (1 + α)) * ((M : ℝ) + (1 + α)) ^ (-a) = ((M : ℝ) + (1 + α)) ^ (-(a - 1)) := by
        have hM : ((M : ℝ) + (1 + α)) = ((M : ℝ) + (1 + α)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        conv_lhs => arg 1; rw [hM]
        rw [← Real.rpow_add hm0]; congr 1; ring
      have hmul : Real.log ((M : ℝ) + (1 + α)) / a * ((M : ℝ) + (1 + α)) ^ (-a) ≤
          ((M : ℝ) + (1 + α)) ^ (-(a - 1)) / a := by
        rw [← hrp]
        have h' : Real.log ((M : ℝ) + (1 + α)) * ((M : ℝ) + (1 + α)) ^ (-a) ≤
            ((M : ℝ) + (1 + α)) * ((M : ℝ) + (1 + α)) ^ (-a) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hm0.le _)
        have h'' := div_le_div_of_nonneg_right h' ha0.le
        linarith [div_mul_eq_mul_div (Real.log ((M : ℝ) + (1 + α))) a (((M : ℝ) + (1 + α)) ^ (-a))]
      have hexp : (Real.log ((M : ℝ) + (1 + α)) / a + 1 / a ^ 2) * ((M : ℝ) + (1 + α)) ^ (-a) =
          Real.log ((M : ℝ) + (1 + α)) / a * ((M : ℝ) + (1 + α)) ^ (-a) + ((M : ℝ) + (1 + α)) ^ (-a) / a ^ 2 := by ring
      rw [hexp]; linarith
  simpa using tendsto_const_nhds.sub ht

private lemma em4Term_deriv_norm_le {α : ℝ} (hα : 0 < α) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖deriv (em4Term α m) s‖ ≤
      logTail4 (s.re + 3) ((m : ℝ) + (1 + α)) - logTail4 (s.re + 3) (((m + 1 : ℕ) : ℝ) + (1 + α)) := by
  set c : ℝ := (m : ℝ) + 1 + α
  have hc : 1 ≤ c := by simp only [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha : 0 < s.re + 3 := by linarith
  rw [(em4Term_hasDerivAt hα m s).deriv, norm_neg]
  have hbound : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bern4 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s - 4) * Complex.log ((c + u : ℝ) : ℂ)‖ ≤
        (1 / 720 : ℝ) * ((c + u) ^ (-(s.re + 3) - 1) * Real.log (c + u)) := by
    intro u hu
    have hcu1 : 1 ≤ c + u := by linarith [hu.1]
    have hcu : 0 < c + u := by linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hcu, ← Complex.ofReal_log hcu.le, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hcu1)]
    have hre : (-s - 4).re = -(s.re + 3) - 1 := by simp; ring
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_right (abs_bern4_le hu.1.le hu.2)
      (Real.rpow_nonneg hcu.le (-(s.re + 3) - 1))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hcu1)
    linarith
  have hint : IntervalIntegrable
      (fun u : ℝ => (1 / 720 : ℝ) * ((c + u) ^ (-(s.re + 3) - 1) * Real.log (c + u))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
    · intro u hu
      have hcu : 0 < c + u := by linarith [hu.1]
      exact ((Real.continuousAt_rpow_const (c + u) (-(s.re + 3) - 1) (Or.inl hcu.ne')).comp
        (continuousAt_const.add continuousAt_id)).continuousWithinAt
    · intro u hu
      have hcu : 0 < c + u := by linarith [hu.1]
      exact ((Real.continuousAt_log hcu.ne').comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbound) hint
  have heq := integral_log_rpow_eq4 hc ha
  have hc1 : c + 1 = ((m + 1 : ℕ) : ℝ) + (1 + α) := by simp only [c]; push_cast; ring
  rw [hc1] at heq
  refine hle.trans_eq ?_
  rw [heq, show c = (m : ℝ) + (1 + α) by simp only [c]; ring]

private lemma em4Sum_deriv_norm_le {α : ℝ} (hα : 0 < α) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    ‖deriv (em4Sum α) s₀‖ ≤ logTail4 (s₀.re + 3) (1 + α) := by
  set δ : ℝ := s₀.re / 2
  set U : Set ℂ := {w : ℂ | δ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s₀ ∈ U := by dsimp [U, δ]; linarith
  let u : ℕ → ℝ := fun m =>
    (((m : ℝ) + 1 + α) ^ (-δ - 3) - (((m + 1 : ℕ) : ℝ) + 1 + α) ^ (-δ - 3)) / (720 * (δ + 3))
  have hu : Summable u := by
    have hts := (telescoping_rpow_hasSum (a := 1 + α) (σ := δ + 3) (by positivity)
      (by dsimp [δ]; linarith)).div_const (720 * (δ + 3))
    refine hts.summable.congr fun m => ?_
    dsimp only [u]; rw [show -(δ + 3) = -δ - 3 by ring, show (m : ℝ) + (1 + α) = (m : ℝ) + 1 + α by ring,
      show ((m + 1 : ℕ) : ℝ) + (1 + α) = ((m + 1 : ℕ) : ℝ) + 1 + α by ring]
  have hdiff : ∀ m : ℕ, DifferentiableOn ℂ (em4Term α m) U := fun m w _ =>
    (em4Term_hasDerivAt hα m w).differentiableAt.differentiableWithinAt
  have hdom : ∀ (m : ℕ) (w : ℂ), w ∈ U → ‖em4Term α m w‖ ≤ u m := fun m w hw =>
    em4Term_norm_le_param hα m (by dsimp [δ]; linarith) hw.le
  have hds : HasSum (fun m : ℕ => deriv (em4Term α m) s₀) (deriv (em4Sum α) s₀) :=
    Complex.hasSum_deriv_of_summable_norm hu hdiff hU_open hdom hsU
  have hmaj := telescoping_logTail4_hasSum hα (a := s₀.re + 3) (by linarith)
  have hsum_norm : Summable (fun m : ℕ => ‖deriv (em4Term α m) s₀‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => em4Term_deriv_norm_le hα m hs₀) hmaj.summable
  rw [← hds.tsum_eq]
  have hle1 : ‖∑' m : ℕ, deriv (em4Term α m) s₀‖ ≤ ∑' m : ℕ, ‖deriv (em4Term α m) s₀‖ :=
    norm_tsum_le_tsum_norm hsum_norm
  have hle2 : (∑' m : ℕ, ‖deriv (em4Term α m) s₀‖) ≤
      ∑' m : ℕ, (logTail4 (s₀.re + 3) ((m : ℝ) + (1 + α)) -
        logTail4 (s₀.re + 3) (((m + 1 : ℕ) : ℝ) + (1 + α))) :=
    hsum_norm.tsum_le_tsum (fun m => em4Term_deriv_norm_le hα m hs₀) hmaj.summable
  exact (hle1.trans hle2).trans_eq hmaj.tsum_eq

private lemma em4Sum_half_deriv_norm_le {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ‖deriv (em4Sum α) (1 / 2 + (t : ℂ) * I)‖ ≤ ((1 + α) ^ (-3 : ℝ) * (α + 2 / 7)) / 2520 := by
  have h1 := em4Sum_deriv_norm_le hα (s₀ := 1 / 2 + (t : ℂ) * I) (by simp)
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at h1
  have ha : (1 / 2 : ℝ) + 3 = 7 / 2 := by norm_num
  rw [ha] at h1
  unfold logTail4 at h1
  have h1a : 1 ≤ 1 + α := by linarith
  have h1a_pos : 0 < 1 + α := by linarith
  have hlog : Real.log (1 + α) ≤ α := by linarith [Real.log_le_sub_one_of_pos h1a_pos]
  have hrpow : (1 + α) ^ (-(7 / 2 : ℝ)) ≤ (1 + α) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1a (by norm_num)
  have hpow_nn : 0 ≤ (1 + α) ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg h1a_pos.le _
  have hadd_le : Real.log (1 + α) / (7 / 2) + 1 / (7 / 2) ^ 2 ≤ α / (7 / 2) + 1 / (7 / 2) ^ 2 := by linarith
  have hadd_nn : 0 ≤ α / (7 / 2) + 1 / (7 / 2) ^ 2 := by positivity
  have hm := mul_le_mul hadd_le hrpow hpow_nn hadd_nn
  have heq : (α / (7 / 2) + 1 / (7 / 2) ^ 2) * (1 + α) ^ (-3 : ℝ) / 720 =
      ((1 + α) ^ (-3 : ℝ) * (α + 2 / 7)) / 2520 := by ring
  linarith

private noncomputable def em4Aq_d1 (q x : ℝ) (s : ℂ) : ℂ :=
  -(x : ℂ) / ((q : ℂ) * (s - 1) ^ 2) + (q : ℂ) / (12 * (x : ℂ)) -
    (q : ℂ) ^ 3 * (3 * s ^ 2 + 6 * s + 2) / (720 * (x : ℂ) ^ 3)

private noncomputable def em4Bq (q x : ℝ) (s : ℂ) : ℂ :=
  1 / 2 + (q : ℂ) * s / (12 * (x : ℂ)) -
    (q : ℂ) ^ 3 * s * (s + 1) * (s + 2) / (720 * (x : ℂ) ^ 3)

private noncomputable def em4Bq_d1 (q x : ℝ) (s : ℂ) : ℂ :=
  (q : ℂ) / (12 * (x : ℂ)) -
    (q : ℂ) ^ 3 * (3 * s ^ 2 + 6 * s + 2) / (720 * (x : ℂ) ^ 3)

private noncomputable def em4Bq_d2 (q x : ℝ) (s : ℂ) : ℂ :=
  -(q : ℂ) ^ 3 * (s + 1) / (120 * (x : ℂ) ^ 3)

private noncomputable def Ipow (xa xb : ℝ) (s : ℂ) : ℂ :=
  ∫ x in xa..xb, (x : ℂ) ^ (-s)

private noncomputable def Ipow_d1 (xa xb : ℝ) (s : ℂ) : ℂ :=
  ∫ x in xa..xb, -Complex.log (x : ℂ) * (x : ℂ) ^ (-s)

private noncomputable def Ipow_d2 (xa xb : ℝ) (s : ℂ) : ℂ :=
  ∫ x in xa..xb, Complex.log (x : ℂ) ^ 2 * (x : ℂ) ^ (-s)

private noncomputable def M_alg (q base xa xb : ℝ) (s : ℂ) : ℂ :=
  1 - (base : ℂ) ^ (-s) + em4Aq q xa s * (xa : ℂ) ^ (-s) - em4Aq q xb s * (xb : ℂ) ^ (-s)

private noncomputable def M_alg_d1 (q base xa xb : ℝ) (s : ℂ) : ℂ :=
  (Real.log base : ℂ) * (base : ℂ) ^ (-s) +
    (em4Aq_d1 q xa s - (Real.log xa : ℂ) * em4Aq q xa s) * (xa : ℂ) ^ (-s) -
    (em4Aq_d1 q xb s - (Real.log xb : ℂ) * em4Aq q xb s) * (xb : ℂ) ^ (-s)

private noncomputable def M_int (q base xa xb : ℝ) (s : ℂ) : ℂ :=
  1 - (base : ℂ) ^ (-s) + (1 / (q : ℂ)) * Ipow xa xb s +
    em4Bq q xa s * (xa : ℂ) ^ (-s) - em4Bq q xb s * (xb : ℂ) ^ (-s)

private noncomputable def M_int_d1 (q base xa xb : ℝ) (s : ℂ) : ℂ :=
  (Real.log base : ℂ) * (base : ℂ) ^ (-s) + (1 / (q : ℂ)) * Ipow_d1 xa xb s +
    (em4Bq_d1 q xa s - (Real.log xa : ℂ) * em4Bq q xa s) * (xa : ℂ) ^ (-s) -
    (em4Bq_d1 q xb s - (Real.log xb : ℂ) * em4Bq q xb s) * (xb : ℂ) ^ (-s)

private noncomputable def M_int_d2 (q base xa xb : ℝ) (s : ℂ) : ℂ :=
  -((Real.log base : ℂ) ^ 2) * (base : ℂ) ^ (-s) + (1 / (q : ℂ)) * Ipow_d2 xa xb s +
    (em4Bq_d2 q xa s - 2 * (Real.log xa : ℂ) * em4Bq_d1 q xa s + (Real.log xa : ℂ) ^ 2 * em4Bq q xa s) * (xa : ℂ) ^ (-s) -
    (em4Bq_d2 q xb s - 2 * (Real.log xb : ℂ) * em4Bq_d1 q xb s + (Real.log xb : ℂ) ^ 2 * em4Bq q xb s) * (xb : ℂ) ^ (-s)

private lemma hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
  simpa using hasDerivAt_ofReal_add_cpow (c := 0) (by linarith : 0 < 0 + x) z

private lemma hasDerivAt_const_neg_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z)) (-(Real.log x : ℂ) * (x : ℂ) ^ (-s)) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 := ((hasDerivAt_id s).neg).const_cpow (Or.inl hx0)
  exact h1.congr_deriv (by rw [← Complex.ofReal_log hx.le]; dsimp; ring)

private lemma Ipow_ftc {xa xb : ℝ} (hxa : 0 < xa) (hxb : xa ≤ xb) {s : ℂ} (hs1 : s ≠ 1) :
    Ipow xa xb s = ((xa : ℂ) ^ (1 - s) - (xb : ℂ) ^ (1 - s)) / (s - 1) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  let F : ℝ → ℂ := fun x => -((x : ℂ) ^ (1 - s)) / (s - 1)
  have hF : ∀ x ∈ uIcc xa xb, HasDerivAt F ((x : ℂ) ^ (-s)) x := by
    intro x hx
    rw [uIcc_of_le hxb] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x :=
      (hasDerivAt_ofReal_cpow hx0 (1 - s)).congr_deriv (by rw [show (1 - s) - 1 = -s by ring])
    have hdiv := (hd.neg).div_const (s - 1)
    refine hdiv.congr_deriv ?_
    have : -(1 - s) / (s - 1) = 1 := by field_simp [hs1']; ring
    rw [show -((1 - s) * (x : ℂ) ^ (-s)) / (s - 1) = (-(1 - s) / (s - 1)) * (x : ℂ) ^ (-s) by ring, this, one_mul]
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume xa xb := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hxb]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact (hasDerivAt_ofReal_cpow hx0 (-s)).continuousAt.continuousWithinAt
  rw [Ipow, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]; ring

private lemma M_alg_eq_M_int {q base xa xb : ℝ} (hq : 0 < q) (hxa : 0 < xa) (hxb : xa ≤ xb)
    {s : ℂ} (hs1 : s ≠ 1) :
    M_alg q base xa xb s = M_int q base xa xb s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hxa0 : (xa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxa.ne'
  have hxb_pos : 0 < xb := by linarith
  have hxb0 : (xb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxb_pos.ne'
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpa : (xa : ℂ) ^ (1 - s) = (xa : ℂ) * (xa : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) hxa0, Complex.cpow_one]
  have hpb : (xb : ℂ) ^ (1 - s) = (xb : ℂ) * (xb : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add 1 (-s) hxb0, Complex.cpow_one]
  unfold M_alg M_int
  rw [Ipow_ftc hxa hxb hs1, hpa, hpb]
  unfold em4Aq em4Bq
  field_simp [hq0, hs1']
  ring

private lemma Ipow_hasDerivAt_aux {xa xb : ℝ} (hxa : 1 ≤ xa) (hxb : xa ≤ xb) (k : ℕ) (s₀ : ℂ) :
    HasDerivAt (fun s : ℂ => ∫ x in xa..xb, ((-Complex.log (x : ℂ)) ^ k * (x : ℂ) ^ (-s)))
      (∫ x in xa..xb, ((-Complex.log (x : ℂ)) ^ (k + 1) * (x : ℂ) ^ (-s₀))) s₀ := by
  have hxa_pos : 0 < xa := by linarith
  have hxb_pos : 0 < xb := by linarith
  let F : ℂ → ℝ → ℂ := fun s x => (-Complex.log (x : ℂ)) ^ k * (x : ℂ) ^ (-s)
  let F' : ℂ → ℝ → ℂ := fun s x => (-Complex.log (x : ℂ)) ^ (k + 1) * (x : ℂ) ^ (-s)
  have hlogC : ContinuousOn (fun x : ℝ => -Complex.log (x : ℂ)) (uIcc xa xb) := by
    rw [uIcc_of_le hxb]
    have hreal : ContinuousOn (fun x : ℝ => -((Real.log x : ℝ) : ℂ)) (Icc xa xb) := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      exact (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx0.ne')).neg.continuousWithinAt
    exact hreal.congr fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      dsimp; rw [Complex.ofReal_log hx0.le]
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc xa xb) := by
    intro s
    refine (hlogC.pow k).mul ?_
    rw [uIcc_of_le hxb]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact (hasDerivAt_ofReal_cpow hx0 (-s)).continuousAt.continuousWithinAt
  have hcont_F' : ContinuousOn (F' s₀) (uIcc xa xb) :=
    (hlogC.pow (k + 1)).mul (by
      rw [uIcc_of_le hxb]
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      exact (hasDerivAt_ofReal_cpow hx0 (-s₀)).continuousAt.continuousWithinAt)
  let B : ℝ := max (xa ^ (-(s₀.re - 1))) (xb ^ (-(s₀.re - 1)))
  let L : ℝ := Real.log xb
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hsub : uIoc xa xb ⊆ uIcc xa xb := by
    rw [uIoc_of_le hxb, uIcc_of_le hxb]; exact Ioc_subset_Icc_self
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (F := F) (F' := F') (bound := fun _ => L ^ (k + 1) * B)
    (Eventually.of_forall fun s => ((hcont_F s).aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    ((hcont_F s₀).intervalIntegrable)
    ((hcont_F'.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono hsub le_rfl))
    (Eventually.of_forall fun x hx s hs => by
      rw [uIoc_of_le hxb] at hx
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have hx0 : 0 < x := by linarith
      have hre_lo : s₀.re - 1 ≤ s.re := by
        have hd : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        have hlt : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
        linarith [(abs_le.mp (hd.trans hlt.le)).1]
      have hlogx : ‖-Complex.log (x : ℂ)‖ ≤ L := by
        rw [norm_neg, ← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx1)]
        exact Real.log_le_log hx0 hx.2
      have hpowx : ‖(x : ℂ) ^ (-s)‖ ≤ B := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
        have h1 : x ^ (-s.re) ≤ x ^ (-(s₀.re - 1)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        rcases le_or_gt (0 : ℝ) (-(s₀.re - 1)) with he | he
        · exact h1.trans (le_trans (Real.rpow_le_rpow hx0.le hx.2 he) (le_max_right _ _))
        · exact h1.trans (le_trans (Real.rpow_le_rpow_of_nonpos hxa_pos hx.1.le he.le) (le_max_left _ _))
      dsimp only [F']
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlogx (k + 1)) hpowx (norm_nonneg _) (pow_nonneg hL0 _))
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun x hx s _ => by
      rw [uIoc_of_le hxb] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have hd_pow := ((hasDerivAt_id s).neg).const_cpow (Or.inl hxC)
      have hd_mul := hd_pow.const_mul ((-Complex.log (x : ℂ)) ^ k)
      exact hd_mul.congr_deriv (by dsimp only [F']; rw [pow_succ]; simp; ring))
  exact hres.2

private lemma Ipow_hasDerivAt {xa xb : ℝ} (hxa : 1 ≤ xa) (hxb : xa ≤ xb) (s₀ : ℂ) :
    HasDerivAt (Ipow xa xb) (Ipow_d1 xa xb s₀) s₀ := by
  have h := Ipow_hasDerivAt_aux hxa hxb 0 s₀
  have hid1 : (fun s : ℂ => ∫ x in xa..xb, (-Complex.log (x : ℂ)) ^ 0 * (x : ℂ) ^ (-s)) = Ipow xa xb := by
    ext s; unfold Ipow; simp
  have hid2 : (∫ x in xa..xb, (-Complex.log (x : ℂ)) ^ (0 + 1) * (x : ℂ) ^ (-s₀)) = Ipow_d1 xa xb s₀ := by
    unfold Ipow_d1; simp
  rwa [hid1, hid2] at h

private lemma Ipow_d1_hasDerivAt {xa xb : ℝ} (hxa : 1 ≤ xa) (hxb : xa ≤ xb) (s₀ : ℂ) :
    HasDerivAt (Ipow_d1 xa xb) (Ipow_d2 xa xb s₀) s₀ := by
  have h := Ipow_hasDerivAt_aux hxa hxb 1 s₀
  have hid1 : (fun s : ℂ => ∫ x in xa..xb, (-Complex.log (x : ℂ)) ^ 1 * (x : ℂ) ^ (-s)) = Ipow_d1 xa xb := by
    ext s; unfold Ipow_d1; congr 1; ext x; ring
  have hid2 : (∫ x in xa..xb, (-Complex.log (x : ℂ)) ^ 2 * (x : ℂ) ^ (-s₀)) = Ipow_d2 xa xb s₀ := by
    unfold Ipow_d2; congr 1; ext x; ring
  rwa [hid1, hid2] at h

private lemma em4Aq_term_hasDerivAt {q x : ℝ} (hq : 0 < q) (hx : 0 < x) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (fun z : ℂ => em4Aq q x z * (x : ℂ) ^ (-z))
      ((em4Aq_d1 q x s - (Real.log x : ℂ) * em4Aq q x s) * (x : ℂ) ^ (-s)) s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd_inv : HasDerivAt (fun z : ℂ => (x : ℂ) / ((q : ℂ) * (z - 1)))
      (-(x : ℂ) / ((q : ℂ) * (s - 1) ^ 2)) s := by
    have h0 : HasDerivAt (fun z : ℂ => (q : ℂ) * (z - 1)) (q : ℂ) s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul (q : ℂ)
    refine (((h0.inv (mul_ne_zero hq0 hs1')).const_mul (x : ℂ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun z => by dsimp; rw [div_eq_mul_inv]
    · field_simp [hq0, hs1']
  have hd_lin : HasDerivAt (fun z : ℂ => 1 / 2 + (q : ℂ) * z / (12 * (x : ℂ))) ((q : ℂ) / (12 * (x : ℂ))) s := by
    have h1 := ((hasDerivAt_id s).const_mul (q : ℂ)).div_const (12 * (x : ℂ))
    exact (h1.const_add (1 / 2 : ℂ)).congr_deriv (by simp)
  have hd_cub : HasDerivAt (fun z : ℂ => (q : ℂ) ^ 3 * z * (z + 1) * (z + 2) / (720 * (x : ℂ) ^ 3))
      ((q : ℂ) ^ 3 * (3 * s ^ 2 + 6 * s + 2) / (720 * (x : ℂ) ^ 3)) s := by
    have hpoly : HasDerivAt (fun z : ℂ => z ^ 3 + 3 * z ^ 2 + 2 * z) (3 * s ^ 2 + 6 * s + 2) s := by
      have d1 := (hasDerivAt_pow 3 s).add ((hasDerivAt_pow 2 s).const_mul (3 : ℂ))
      have d2 := d1.add ((hasDerivAt_id s).const_mul (2 : ℂ))
      exact d2.congr_deriv (by norm_num; ring)
    have hsc := (hpoly.const_mul ((q : ℂ) ^ 3)).div_const (720 * (x : ℂ) ^ 3)
    have heq : (fun z : ℂ => (q : ℂ) ^ 3 * (z ^ 3 + 3 * z ^ 2 + 2 * z) / (720 * (x : ℂ) ^ 3)) =
        (fun z : ℂ => (q : ℂ) ^ 3 * z * (z + 1) * (z + 2) / (720 * (x : ℂ) ^ 3)) := by
      ext z; ring
    rw [heq] at hsc; exact hsc
  have hdA : HasDerivAt (em4Aq q x) (em4Aq_d1 q x s) s := by
    refine (((hd_inv.add hd_lin).sub hd_cub).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun z => by dsimp [em4Aq]; ring
    · unfold em4Aq_d1; ring
  exact (hdA.mul (hasDerivAt_const_neg_cpow hx s)).congr_deriv (by ring)

private lemma em4Bq_term_hasDerivAt {q x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => em4Bq q x z * (x : ℂ) ^ (-z))
      ((em4Bq_d1 q x s - (Real.log x : ℂ) * em4Bq q x s) * (x : ℂ) ^ (-s)) s := by
  have hd_lin : HasDerivAt (fun z : ℂ => 1 / 2 + (q : ℂ) * z / (12 * (x : ℂ))) ((q : ℂ) / (12 * (x : ℂ))) s := by
    have h1 := ((hasDerivAt_id s).const_mul (q : ℂ)).div_const (12 * (x : ℂ))
    exact (h1.const_add (1 / 2 : ℂ)).congr_deriv (by simp)
  have hd_cub : HasDerivAt (fun z : ℂ => (q : ℂ) ^ 3 * z * (z + 1) * (z + 2) / (720 * (x : ℂ) ^ 3))
      ((q : ℂ) ^ 3 * (3 * s ^ 2 + 6 * s + 2) / (720 * (x : ℂ) ^ 3)) s := by
    have hpoly : HasDerivAt (fun z : ℂ => z ^ 3 + 3 * z ^ 2 + 2 * z) (3 * s ^ 2 + 6 * s + 2) s := by
      have d1 := (hasDerivAt_pow 3 s).add ((hasDerivAt_pow 2 s).const_mul (3 : ℂ))
      have d2 := d1.add ((hasDerivAt_id s).const_mul (2 : ℂ))
      exact d2.congr_deriv (by norm_num; ring)
    have hsc := (hpoly.const_mul ((q : ℂ) ^ 3)).div_const (720 * (x : ℂ) ^ 3)
    have heq : (fun z : ℂ => (q : ℂ) ^ 3 * (z ^ 3 + 3 * z ^ 2 + 2 * z) / (720 * (x : ℂ) ^ 3)) =
        (fun z : ℂ => (q : ℂ) ^ 3 * z * (z + 1) * (z + 2) / (720 * (x : ℂ) ^ 3)) := by
      ext z; ring
    rw [heq] at hsc; exact hsc
  have hdB : HasDerivAt (em4Bq q x) (em4Bq_d1 q x s) s := hd_lin.sub hd_cub
  exact (hdB.mul (hasDerivAt_const_neg_cpow hx s)).congr_deriv (by ring)

private lemma em4Bq_term_d1_hasDerivAt {q x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (em4Bq_d1 q x z - (Real.log x : ℂ) * em4Bq q x z) * (x : ℂ) ^ (-z))
      ((em4Bq_d2 q x s - 2 * (Real.log x : ℂ) * em4Bq_d1 q x s +
        (Real.log x : ℂ) ^ 2 * em4Bq q x s) * (x : ℂ) ^ (-s)) s := by
  have hd_lin : HasDerivAt (fun z : ℂ => 1 / 2 + (q : ℂ) * z / (12 * (x : ℂ))) ((q : ℂ) / (12 * (x : ℂ))) s := by
    have h1 := ((hasDerivAt_id s).const_mul (q : ℂ)).div_const (12 * (x : ℂ))
    exact (h1.const_add (1 / 2 : ℂ)).congr_deriv (by simp)
  have hd_cub : HasDerivAt (fun z : ℂ => (q : ℂ) ^ 3 * z * (z + 1) * (z + 2) / (720 * (x : ℂ) ^ 3))
      ((q : ℂ) ^ 3 * (3 * s ^ 2 + 6 * s + 2) / (720 * (x : ℂ) ^ 3)) s := by
    have hpoly : HasDerivAt (fun z : ℂ => z ^ 3 + 3 * z ^ 2 + 2 * z) (3 * s ^ 2 + 6 * s + 2) s := by
      have d1 := (hasDerivAt_pow 3 s).add ((hasDerivAt_pow 2 s).const_mul (3 : ℂ))
      have d2 := d1.add ((hasDerivAt_id s).const_mul (2 : ℂ))
      exact d2.congr_deriv (by norm_num; ring)
    have hsc := (hpoly.const_mul ((q : ℂ) ^ 3)).div_const (720 * (x : ℂ) ^ 3)
    have heq : (fun z : ℂ => (q : ℂ) ^ 3 * (z ^ 3 + 3 * z ^ 2 + 2 * z) / (720 * (x : ℂ) ^ 3)) =
        (fun z : ℂ => (q : ℂ) ^ 3 * z * (z + 1) * (z + 2) / (720 * (x : ℂ) ^ 3)) := by
      ext z; ring
    rw [heq] at hsc; exact hsc
  have hdB : HasDerivAt (em4Bq q x) (em4Bq_d1 q x s) s := hd_lin.sub hd_cub
  have hdB1 : HasDerivAt (em4Bq_d1 q x) (em4Bq_d2 q x s) s := by
    have hpoly : HasDerivAt (fun z : ℂ => 3 * z ^ 2 + 6 * z + 2) (6 * s + 6) s := by
      have d1 := ((hasDerivAt_pow 2 s).const_mul (3 : ℂ)).add ((hasDerivAt_id s).const_mul (6 : ℂ))
      exact (d1.add_const (2 : ℂ)).congr_deriv (by norm_num; ring)
    have hsc := (((hpoly.const_mul ((q : ℂ) ^ 3)).div_const (720 * (x : ℂ) ^ 3)).const_sub
      ((q : ℂ) / (12 * (x : ℂ))))
    unfold em4Bq_d1 em4Bq_d2
    refine hsc.congr_deriv ?_; ring
  have hd_coef : HasDerivAt (fun z : ℂ => em4Bq_d1 q x z - (Real.log x : ℂ) * em4Bq q x z)
      (em4Bq_d2 q x s - (Real.log x : ℂ) * em4Bq_d1 q x s) s := hdB1.sub (hdB.const_mul (Real.log x : ℂ))
  exact (hd_coef.mul (hasDerivAt_const_neg_cpow hx s)).congr_deriv (by ring)

private lemma M_alg_hasDerivAt {q base xa xb : ℝ} (hq : 0 < q) (hb : 0 < base) (hxa : 0 < xa) (hxb : 0 < xb)
    {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (M_alg q base xa xb) (M_alg_d1 q base xa xb s) s := by
  have hd0 := (hasDerivAt_const_neg_cpow hb s).const_sub (1 : ℂ)
  have hda := em4Aq_term_hasDerivAt hq hxa hs1
  have hdb := em4Aq_term_hasDerivAt hq hxb hs1
  unfold M_alg M_alg_d1
  exact ((hd0.add hda).sub hdb).congr_deriv (by ring)

private lemma M_int_hasDerivAt {q base xa xb : ℝ} (hb : 0 < base) (hxa : 1 ≤ xa) (hxb : xa ≤ xb) (s : ℂ) :
    HasDerivAt (M_int q base xa xb) (M_int_d1 q base xa xb s) s := by
  have hd0 := (hasDerivAt_const_neg_cpow hb s).const_sub (1 : ℂ)
  have hdi := (Ipow_hasDerivAt hxa hxb s).const_mul (1 / (q : ℂ))
  have hda := em4Bq_term_hasDerivAt (q := q) (by linarith : 0 < xa) s
  have hdb := em4Bq_term_hasDerivAt (q := q) (by linarith : 0 < xb) s
  unfold M_int M_int_d1
  exact (((hd0.add hdi).add hda).sub hdb).congr_deriv (by ring)

private lemma M_int_d1_hasDerivAt {q base xa xb : ℝ} (hb : 0 < base) (hxa : 1 ≤ xa) (hxb : xa ≤ xb) (s : ℂ) :
    HasDerivAt (M_int_d1 q base xa xb) (M_int_d2 q base xa xb s) s := by
  have hd0 := (hasDerivAt_const_neg_cpow hb s).const_mul (Real.log base : ℂ)
  have hdi := (Ipow_d1_hasDerivAt hxa hxb s).const_mul (1 / (q : ℂ))
  have hda := em4Bq_term_d1_hasDerivAt (q := q) (by linarith : 0 < xa) s
  have hdb := em4Bq_term_d1_hasDerivAt (q := q) (by linarith : 0 < xb) s
  unfold M_int_d1 M_int_d2
  exact (((hd0.add hdi).add hda).sub hdb).congr_deriv (by ring)

private lemma M_alg_d1_eq_M_int_d1 {q base xa xb : ℝ} (hq : 0 < q) (hb : 0 < base) (hxa : 1 ≤ xa)
    (hxb : xa ≤ xb) {s : ℂ} (hs1 : s ≠ 1) :
    M_alg_d1 q base xa xb s = M_int_d1 q base xa xb s := by
  have hev : M_alg q base xa xb =ᶠ[𝓝 s] M_int q base xa xb := by
    refine eventually_of_mem (isOpen_compl_singleton.mem_nhds hs1) fun w hw => ?_
    exact M_alg_eq_M_int hq (by linarith) hxb hw
  rw [← (M_alg_hasDerivAt hq hb (by linarith) (by linarith) hs1).deriv, hev.deriv_eq,
    (M_int_hasDerivAt hb hxa hxb s).deriv]

private lemma M_alg_d1_lipschitz {q base xa xb T_seg L_q : ℝ}
    (hb : 0 < base) (hxa : 1 ≤ xa) (hxb : xa ≤ xb)
    (hbound : ∀ t : ℝ, 1 ≤ t → t ≤ T_seg → ‖M_int_d2 q base xa xb (1 / 2 + (t : ℂ) * I)‖ ≤ L_q)
    {t tj : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ T_seg) (htj1 : 1 ≤ tj) (htj2 : tj ≤ T_seg)
    (hq : 0 < q) :
    ‖M_alg_d1 q base xa xb (1 / 2 + (t : ℂ) * I) - M_alg_d1 q base xa xb (1 / 2 + (tj : ℂ) * I)‖ ≤
      L_q * |t - tj| := by
  let S : Set ℂ := {z : ℂ | z.re = 1 / 2 ∧ 1 ≤ z.im ∧ z.im ≤ T_seg}
  have hS_conv : Convex ℝ S := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb_pos hab
    refine ⟨?_, ?_, ?_⟩
    · simp [hx.1, hy.1]; linarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [hx.2.1, hy.2.1]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [hx.2.2, hy.2.2]
  have hf_diff : ∀ z ∈ S, DifferentiableAt ℂ (M_int_d1 q base xa xb) z := fun z _ =>
    (M_int_d1_hasDerivAt hb hxa hxb z).differentiableAt
  have hf_bound : ∀ z ∈ S, ‖deriv (M_int_d1 q base xa xb) z‖ ≤ L_q := by
    intro z hz
    rw [(M_int_d1_hasDerivAt hb hxa hxb z).deriv]
    have hzeq : z = 1 / 2 + (z.im : ℂ) * I := by
      apply Complex.ext
      · simp [hz.1]
      · simp
    rw [hzeq]
    exact hbound z.im hz.2.1 hz.2.2
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hf_diff hf_bound hS_conv
    (x := 1 / 2 + (tj : ℂ) * I) (y := 1 / 2 + (t : ℂ) * I)
    (by simp [S, htj1, htj2]) (by simp [S, ht1, ht2])
  have hs1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hsj1 : (1 / 2 + (tj : ℂ) * I) ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [M_alg_d1_eq_M_int_d1 hq hb hxa hxb hs1, M_alg_d1_eq_M_int_d1 hq hb hxa hxb hsj1]
  have hnorm : ‖(1 / 2 + (t : ℂ) * I) - (1 / 2 + (tj : ℂ) * I)‖ = |t - tj| := by
    rw [show (1 / 2 + (t : ℂ) * I) - (1 / 2 + (tj : ℂ) * I) = ((t - tj : ℝ) : ℂ) * I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm] at hlip

private lemma norm_Ipow_d2_le {xa xb : ℝ} (hxa : 1 ≤ xa) (hxb : xa ≤ xb)
    {rx_hi lxb_hi : ℝ} (hrx : (Real.sqrt xa)⁻¹ ≤ rx_hi) (hlxb : Real.log xb ≤ lxb_hi) (t : ℝ) :
    ‖Ipow_d2 xa xb (1 / 2 + (t : ℂ) * I)‖ ≤ (xb - xa) * lxb_hi ^ 2 * rx_hi := by
  have hxa0 : 0 < xa := by linarith
  have hxb0 : 0 < xb := by linarith
  have hl0 : 0 ≤ Real.log xb := Real.log_nonneg (by linarith)
  have hbound : ∀ x ∈ Ioc xa xb,
      ‖Complex.log (x : ℂ) ^ 2 * (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ lxb_hi ^ 2 * rx_hi := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hx0 : 0 < x := by linarith
    have hlogx : ‖Complex.log (x : ℂ)‖ ≤ lxb_hi := by
      rw [← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1)]
      exact (Real.log_le_log hx0 hx.2).trans hlxb
    have hpowx : ‖(x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ rx_hi := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (-(1 / 2 + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
      rw [hre]
      have h1 : x ^ (-(1 / 2 : ℝ)) ≤ xa ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hxa0 hx.1.le (by norm_num)
      have h2 : xa ^ (-(1 / 2 : ℝ)) = (Real.sqrt xa)⁻¹ := by
        rw [Real.rpow_neg hxa0.le, ← Real.sqrt_eq_rpow]
      exact h1.trans (h2 ▸ hrx)
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlogx 2) hpowx (norm_nonneg _)
      (sq_nonneg _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le hxb (Eventually.of_forall hbound)
    (intervalIntegrable_const (μ := volume))
  simpa [Ipow_d2, mul_assoc, mul_comm, mul_left_comm] using hle

private lemma norm_em4Bq_term_d2_le {q x T r0 r1 r2 rx_hi lx_hi : ℝ}
    (hq : 0 < q) (hx : 1 ≤ x) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hr0 : √((1 / 2 : ℝ) ^ 2 + T ^ 2) ≤ r0)
    (hr1 : √((3 / 2 : ℝ) ^ 2 + T ^ 2) ≤ r1)
    (hr2 : √((5 / 2 : ℝ) ^ 2 + T ^ 2) ≤ r2)
    (hrx : (Real.sqrt x)⁻¹ ≤ rx_hi) (hlx : Real.log x ≤ lx_hi)
    (hr0_0 : 0 ≤ r0) (hr1_0 : 0 ≤ r1) :
    ‖(em4Bq_d2 q x (1 / 2 + (t : ℂ) * I) -
        2 * (Real.log x : ℂ) * em4Bq_d1 q x (1 / 2 + (t : ℂ) * I) +
        (Real.log x : ℂ) ^ 2 * em4Bq q x (1 / 2 + (t : ℂ) * I)) *
        (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤
      (q ^ 3 * r1 / (120 * x ^ 3) +
        2 * lx_hi * (q / (12 * x) + q ^ 3 * (3 * r1 ^ 2 + 1) / (720 * x ^ 3)) +
        lx_hi ^ 2 * (1 / 2 + q * r0 / (12 * x) + q ^ 3 * r0 * r1 * r2 / (720 * x ^ 3))) * rx_hi := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have hx0 : 0 < x := by linarith
  have n0 : ‖s‖ ≤ r0 := by
    have hsq : ‖s‖ = √((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [s, sq]
    rw [hsq]; exact (Real.sqrt_le_sqrt (by nlinarith)).trans hr0
  have n1 : ‖s + 1‖ ≤ r1 := by
    have hsq : ‖s + 1‖ = √((3 / 2 : ℝ) ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [s, sq]; ring_nf
    rw [hsq]; exact (Real.sqrt_le_sqrt (by nlinarith)).trans hr1
  have n2 : ‖s + 2‖ ≤ r2 := by
    have hsq : ‖s + 2‖ = √((5 / 2 : ℝ) ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [s, sq]; ring_nf
    rw [hsq]; exact (Real.sqrt_le_sqrt (by nlinarith)).trans hr2
  have n_3s2 : ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 3 * r1 ^ 2 + 1 := by
    have hid : 3 * s ^ 2 + 6 * s + 2 = 3 * (s + 1) ^ 2 - 1 := by ring
    rw [hid]
    have h1 := norm_sub_le (3 * (s + 1) ^ 2) 1
    have h3c : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [norm_mul, norm_pow, norm_one, h3c] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg (s + 1)) n1 2
    linarith
  have nq : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have nx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have nB0 : ‖em4Bq q x s‖ ≤ 1 / 2 + q * r0 / (12 * x) + q ^ 3 * r0 * r1 * r2 / (720 * x ^ 3) := by
    unfold em4Bq
    have t1 := norm_sub_le (1 / 2 + (q : ℂ) * s / (12 * (x : ℂ)))
      ((q : ℂ) ^ 3 * s * (s + 1) * (s + 2) / (720 * (x : ℂ) ^ 3))
    have t2 := norm_add_le (1 / 2 : ℂ) ((q : ℂ) * s / (12 * (x : ℂ)))
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hlin : ‖(q : ℂ) * s / (12 * (x : ℂ))‖ ≤ q * r0 / (12 * x) := by
      rw [norm_div, norm_mul, norm_mul, nq, nx,
        show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n0 hq.le) (by positivity)
    have hcub : ‖(q : ℂ) ^ 3 * s * (s + 1) * (s + 2) / (720 * (x : ℂ) ^ 3)‖ ≤
        q ^ 3 * r0 * r1 * r2 / (720 * x ^ 3) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_pow, nq, nx,
        show (720 : ℂ) = ((720 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 720)]
      have hnum1 : q ^ 3 * ‖s‖ ≤ q ^ 3 * r0 := mul_le_mul_of_nonneg_left n0 (by positivity)
      have hnum2 : q ^ 3 * ‖s‖ * ‖s + 1‖ ≤ q ^ 3 * r0 * r1 :=
        mul_le_mul hnum1 n1 (norm_nonneg _) (by positivity)
      have hnum3 : q ^ 3 * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ q ^ 3 * r0 * r1 * r2 :=
        mul_le_mul hnum2 n2 (norm_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right hnum3 (by positivity)
    linarith
  have nB1 : ‖em4Bq_d1 q x s‖ ≤ q / (12 * x) + q ^ 3 * (3 * r1 ^ 2 + 1) / (720 * x ^ 3) := by
    unfold em4Bq_d1
    have t1 := norm_sub_le ((q : ℂ) / (12 * (x : ℂ)))
      ((q : ℂ) ^ 3 * (3 * s ^ 2 + 6 * s + 2) / (720 * (x : ℂ) ^ 3))
    have hlin : ‖(q : ℂ) / (12 * (x : ℂ))‖ = q / (12 * x) := by
      rw [norm_div, norm_mul, nq, nx,
        show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    have hcub : ‖(q : ℂ) ^ 3 * (3 * s ^ 2 + 6 * s + 2) / (720 * (x : ℂ) ^ 3)‖ ≤
        q ^ 3 * (3 * r1 ^ 2 + 1) / (720 * x ^ 3) := by
      rw [norm_div, norm_mul, norm_pow, norm_mul, norm_pow, nq, nx,
        show (720 : ℂ) = ((720 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 720)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n_3s2 (by positivity)) (by positivity)
    linarith
  have nB2 : ‖em4Bq_d2 q x s‖ ≤ q ^ 3 * r1 / (120 * x ^ 3) := by
    unfold em4Bq_d2
    rw [norm_div, norm_mul, norm_neg, norm_pow, norm_mul, norm_pow, nq, nx,
      show (120 : ℂ) = ((120 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 120)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n1 (by positivity)) (by positivity)
  have nlx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have nlx_ub : Real.log x ≤ lx_hi := hlx
  have hlx0 : 0 ≤ lx_hi := le_trans nlx0 hlx
  have hr2_0 : 0 ≤ r2 := le_trans (Real.sqrt_nonneg _) hr2
  have nclx : ‖(Real.log x : ℂ)‖ ≤ lx_hi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nlx0]; exact nlx_ub
  have n2clx : ‖2 * (Real.log x : ℂ)‖ ≤ 2 * lx_hi := by
    rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have ncoef : ‖em4Bq_d2 q x s - 2 * (Real.log x : ℂ) * em4Bq_d1 q x s +
      (Real.log x : ℂ) ^ 2 * em4Bq q x s‖ ≤
      q ^ 3 * r1 / (120 * x ^ 3) +
      2 * lx_hi * (q / (12 * x) + q ^ 3 * (3 * r1 ^ 2 + 1) / (720 * x ^ 3)) +
      lx_hi ^ 2 * (1 / 2 + q * r0 / (12 * x) + q ^ 3 * r0 * r1 * r2 / (720 * x ^ 3)) := by
    have t1 := norm_add_le (em4Bq_d2 q x s - 2 * (Real.log x : ℂ) * em4Bq_d1 q x s)
      ((Real.log x : ℂ) ^ 2 * em4Bq q x s)
    have t2 := norm_sub_le (em4Bq_d2 q x s) (2 * (Real.log x : ℂ) * em4Bq_d1 q x s)
    rw [norm_mul] at t2
    rw [norm_mul, norm_pow] at t1
    have m1 := mul_le_mul n2clx nB1 (norm_nonneg _) (by linarith)
    have m2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) nclx 2) nB0 (norm_nonneg _) (sq_nonneg _)
    linarith
  have npowx : ‖(x : ℂ) ^ (-s)‖ ≤ rx_hi := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
    rw [hre, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
    exact hrx
  rw [norm_mul]
  exact mul_le_mul ncoef npowx (norm_nonneg _) (by positivity)



private lemma prim_mod4_deriv (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    χ 0 = 0 ∧ χ 1 = 1 ∧ χ 2 = 0 ∧ χ 3 = -1 := by
  have h0nu : ¬ IsUnit (0 : ZMod 4) := fun ⟨u, hu⟩ => by
    have h1u : (u : ZMod 4) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hu, zero_mul] at h1u; exact absurd h1u (by decide)
  have h0 : χ 0 = 0 := χ.map_nonunit h0nu
  have h1 : χ 1 = 1 := χ.map_one
  have h2nu : ¬ IsUnit (2 : ZMod 4) := fun ⟨u, hu⟩ => by
    have h0' : (u : ZMod 4) * 2 = 0 := by rw [hu]; decide
    have h20 := congrArg (fun z : ZMod 4 => ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) * z) h0'
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h20
    exact absurd h20 (by decide)
  have h2 : χ 2 = 0 := χ.map_nonunit h2nu
  have hne : χ ≠ 1 := by
    intro h; rw [h] at hχ
    have h1c : (1 : DirichletCharacter ℂ 4).conductor = 1 := DirichletCharacter.conductor_one
    have h4c : (1 : DirichletCharacter ℂ 4).conductor = 4 := hχ
    omega
  have hsq : χ 3 * χ 3 = 1 := by
    rw [← map_mul, show (3 : ZMod 4) * 3 = 1 by decide]; exact h1
  have h3ne : χ 3 ≠ 1 := by
    intro h3; apply hne; ext u
    have hlt : (u : ZMod 4).val < 4 := ZMod.val_lt (u : ZMod 4)
    have hveq : ((u : ZMod 4).val : ZMod 4) = u := ZMod.natCast_zmod_val (u : ZMod 4)
    rw [MulChar.one_apply u.isUnit]
    interval_cases hv : (u : ZMod 4).val
    · exfalso; exact h0nu (by rw [← show ((0 : ℕ) : ZMod 4) = 0 from rfl, hveq]; exact u.isUnit)
    · rw [← hveq]; simp [h1]
    · exfalso; exact h2nu (by rw [← show ((2 : ℕ) : ZMod 4) = 2 from rfl, hveq]; exact u.isUnit)
    · rw [← hveq]; simp [h3]
  have h3 : χ 3 = -1 := by
    have : (χ 3 - 1) * (χ 3 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h3ne
    · linear_combination h
  exact ⟨h0, h1, h2, h3⟩



private lemma M_int_d2_mod4_le :
    ∀ t : ℝ, 1 ≤ t → t ≤ (22 / 5 : ℝ) →
      ‖M_int_d2 4 3 5 7 (1 / 2 + (t : ℂ) * I)‖ ≤ (3877 / 1000 : ℝ) := by
  intro t ht1 ht
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have n0 : √((1 / 2 : ℝ) ^ 2 + ((22 / 5 : ℝ)) ^ 2) ≤ (4429 / 1000 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have n1 : √((3 / 2 : ℝ) ^ 2 + ((22 / 5 : ℝ)) ^ 2) ≤ (4649 / 1000 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have n2 : √((5 / 2 : ℝ) ^ 2 + ((22 / 5 : ℝ)) ^ 2) ≤ (5061 / 1000 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hbase : ‖-((Real.log 3 : ℂ) ^ 2) * ((3 : ℝ) : ℂ) ^ (-s)‖ ≤
      (549307 / 500000 : ℝ) ^ 2 * (577351 / 1000000 : ℝ) := by
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num)),
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
    rw [hre, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (log3_bounds.2.le.trans (by norm_num)) 2)
      (inv_sqrt3_bounds.2.trans (by norm_num)) (by positivity) (by positivity)
  have hint : ‖(1 / ((4 : ℝ) : ℂ)) * Ipow_d2 5 7 s‖ ≤
      (1 / (4 : ℝ)) * ((7 - 5) * (486479 / 250000 : ℝ) ^ 2 * (223607 / 500000 : ℝ)) := by
    rw [norm_mul, norm_div, norm_one,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left
      (norm_Ipow_d2_le (by norm_num) (by norm_num) (inv_sqrt5_bounds.2.trans (by norm_num)) (log7_bounds.2.le.trans (by norm_num)) t)
      (by norm_num)
  have hta := norm_em4Bq_term_d2_le (q := 4) (x := 5) (T := (22 / 5 : ℝ))
    (r0 := (4429 / 1000 : ℝ)) (r1 := (4649 / 1000 : ℝ)) (r2 := (5061 / 1000 : ℝ))
    (rx_hi := (223607 / 500000 : ℝ)) (lx_hi := (1609441 / 1000000 : ℝ))
    (by norm_num) (by norm_num) (by linarith) ht n0 n1 n2 (inv_sqrt5_bounds.2.trans (by norm_num)) (log5_bounds.2.le.trans (by norm_num)) (by norm_num) (by norm_num)
  have htb := norm_em4Bq_term_d2_le (q := 4) (x := 7) (T := (22 / 5 : ℝ))
    (r0 := (4429 / 1000 : ℝ)) (r1 := (4649 / 1000 : ℝ)) (r2 := (5061 / 1000 : ℝ))
    (rx_hi := (75593 / 200000 : ℝ)) (lx_hi := (486479 / 250000 : ℝ))
    (by norm_num) (by norm_num) (by linarith) ht n0 n1 n2 (inv_sqrt7_bounds.2.trans (by norm_num)) (log7_bounds.2.le.trans (by norm_num)) (by norm_num) (by norm_num)
  unfold M_int_d2
  have htri : ∀ z1 z2 z3 z4 : ℂ, ‖z1 + z2 + z3 - z4‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ := fun z1 z2 z3 z4 => by
    have a1 := norm_sub_le (z1 + z2 + z3) z4
    have a2 := norm_add_le (z1 + z2) z3
    have a3 := norm_add_le z1 z2
    linarith
  refine (htri _ _ _ _).trans ?_
  dsimp only [s] at hbase hint ⊢
  linarith



private lemma LFunction_mod4_deriv_le (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I) -
      M_alg_d1 4 3 5 7 (1 / 2 + (t : ℂ) * I)‖ ≤ (2333 / 10000 : ℝ) := by
  have hp := prim_mod4_deriv χ hχ
  have hL : ∀ w : ℂ, DirichletCharacter.LFunction χ w =
      (4 : ℂ) ^ (-w) * (HurwitzZeta.hurwitzZeta (((1 : ℝ) / 4 : ℝ) : UnitAddCircle) w -
        HurwitzZeta.hurwitzZeta (((3 : ℝ) / 4 : ℝ) : UnitAddCircle) w) := by
    intro w
    rw [DirichletCharacter.LFunction, ZMod.LFunction]
    congr 1; rw [zmod_Icc_sum]
    have h1' : ∑ a ∈ Finset.Icc (1 : ℕ) 4, χ (a : ZMod 4) *
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (a : ZMod 4)) w =
        ∑ a ∈ Finset.Icc (1 : ℕ) 4, χ (a : ZMod 4) *
        HurwitzZeta.hurwitzZeta (((a : ℝ) / (4 : ℝ) : ℝ) : UnitAddCircle) w := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [toAddCircle_of_Icc ha]; push_cast; rfl
    rw [h1', show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    have h4z : ((4 : ℕ) : ZMod 4) = 0 := by decide
    rw [show ((1 : ℕ) : ZMod 4) = 1 from rfl, show ((2 : ℕ) : ZMod 4) = 2 from rfl,
      show ((3 : ℕ) : ZMod 4) = 3 from rfl, h4z, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    push_cast; ring
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  let D : ℂ → ℂ := fun w => em4Sum (1 / 4) w - em4Sum (3 / 4) w
  let P4 : ℂ → ℂ := fun w => w * (w + 1) * (w + 2) * (w + 3)
  let P4_d1 : ℂ → ℂ := fun w =>
    (w + 1) * (w + 2) * (w + 3) + w * (w + 2) * (w + 3) +
      w * (w + 1) * (w + 3) + w * (w + 1) * (w + 2)
  let R : ℂ → ℂ := fun w => P4 w * ((4 : ℂ) ^ (-w) * D w)
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w ≠ 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hsU : s ∈ U := ⟨by simp [s], hs1⟩
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] fun w => M_alg 4 3 5 7 w - R w := by
    refine eventually_of_mem (hU_open.mem_nhds hsU) fun w hw => ?_
    have he1 := hurwitzZeta_em4_eq (α := 1 / 4) (by norm_num) (by norm_num) hw.1 hw.2
    have he2 := hurwitzZeta_em4_eq (α := 3 / 4) (by norm_num) (by norm_num) hw.1 hw.2
    have qt1 := q_mul_em4HzMain (q := 4) (x := 1) (by norm_num) (by norm_num) w
    have qt2 := q_mul_em4HzMain (q := 4) (x := 3) (by norm_num) (by norm_num) w
    norm_num at qt1 qt2
    rw [hL w, he1, he2]
    dsimp only [R, P4, D]
    unfold M_alg
    calc (4 : ℂ) ^ (-w) *
          ((em4HzMain (1 / 4) w - w * (w + 1) * (w + 2) * (w + 3) * em4Sum (1 / 4) w) -
           (em4HzMain (3 / 4) w - w * (w + 1) * (w + 2) * (w + 3) * em4Sum (3 / 4) w))
        = ((4 : ℂ) ^ (-w) * em4HzMain (1 / 4) w - (4 : ℂ) ^ (-w) * em4HzMain (3 / 4) w) -
            w * (w + 1) * (w + 2) * (w + 3) * ((4 : ℂ) ^ (-w) * (em4Sum (1 / 4) w - em4Sum (3 / 4) w)) := by ring
      _ = _ := by rw [qt1, qt2]; simp; ring
  have hd_M := M_alg_hasDerivAt (q := 4) (base := 3) (xa := 5) (xb := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs1
  have hd_P4 : HasDerivAt P4 (P4_d1 s) s := by
    have d0 := hasDerivAt_id s
    have d1 := d0.add_const (1 : ℂ)
    have d2 := d0.add_const (2 : ℂ)
    have d3 := d0.add_const (3 : ℂ)
    exact (((d0.mul d1).mul d2).mul d3).congr_deriv (by simp only [P4_d1, Pi.mul_apply, id_eq]; ring)
  have hd_D : HasDerivAt D (deriv D s) s :=
    ((em4Sum_differentiableAt (α := 1 / 4) (by norm_num) (by simp [s])).sub
      (em4Sum_differentiableAt (α := 3 / 4) (by norm_num) (by simp [s]))).hasDerivAt
  have hd_q : HasDerivAt (fun w : ℂ => (4 : ℂ) ^ (-w)) (-(Real.log 4 : ℂ) * (4 : ℂ) ^ (-s)) s :=
    hasDerivAt_const_neg_cpow (by norm_num : (0 : ℝ) < 4) s
  have hd_R : HasDerivAt R
      (P4_d1 s * ((4 : ℂ) ^ (-s) * D s) +
        P4 s * ((-(Real.log 4 : ℂ) * (4 : ℂ) ^ (-s)) * D s + (4 : ℂ) ^ (-s) * deriv D s)) s :=
    hd_P4.mul (hd_q.mul hd_D)
  have hd_MR : HasDerivAt (fun w : ℂ => M_alg 4 3 5 7 w - R w)
      (M_alg_d1 4 3 5 7 s -
        (P4_d1 s * ((4 : ℂ) ^ (-s) * D s) +
          P4 s * ((-(Real.log 4 : ℂ) * (4 : ℂ) ^ (-s)) * D s + (4 : ℂ) ^ (-s) * deriv D s))) s :=
    hd_M.sub hd_R
  rw [hev.deriv_eq, hd_MR.deriv]
  rw [show M_alg_d1 4 3 5 7 s -
      (P4_d1 s * ((4 : ℂ) ^ (-s) * D s) +
        P4 s * ((-(Real.log 4 : ℂ) * (4 : ℂ) ^ (-s)) * D s + (4 : ℂ) ^ (-s) * deriv D s)) -
      M_alg_d1 4 3 5 7 s =
      -(((P4_d1 s - P4 s * (Real.log 4 : ℂ)) * D s + P4 s * deriv D s) * (4 : ℂ) ^ (-s)) by ring]
  rw [norm_neg, norm_mul]
  have n0 : ‖s‖ ≤ (4429 / 1000 : ℝ) := by
    have hsq : ‖s‖ ^ 2 ≤ (4429 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s, sq]; nlinarith
    nlinarith [norm_nonneg s]
  have n1 : ‖s + 1‖ ≤ (4649 / 1000 : ℝ) := by
    have hsq : ‖s + 1‖ ^ 2 ≤ (4649 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s, sq]; nlinarith
    nlinarith [norm_nonneg (s + 1)]
  have n2 : ‖s + 2‖ ≤ (5061 / 1000 : ℝ) := by
    have hsq : ‖s + 2‖ ^ 2 ≤ (5061 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s, sq]; nlinarith
    nlinarith [norm_nonneg (s + 2)]
  have n3 : ‖s + 3‖ ≤ (5623 / 1000 : ℝ) := by
    have hsq : ‖s + 3‖ ^ 2 ≤ (5623 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s, sq]; nlinarith
    nlinarith [norm_nonneg (s + 3)]
  have nP4 : ‖P4 s‖ ≤ (585962262589263 / 1000000000000 : ℝ) := by
    dsimp only [P4]; rw [norm_mul, norm_mul, norm_mul]
    have h1 := mul_le_mul n0 n1 (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul h1 n2 (norm_nonneg _) (by norm_num)
    have h3 := mul_le_mul h2 n3 (norm_nonneg _) (by norm_num)
    linarith
  have nP4d : ‖P4_d1 s‖ ≤ (239164904599 / 500000000 : ℝ) := by
    dsimp only [P4_d1]
    have htri : ‖(s + 1) * (s + 2) * (s + 3) + s * (s + 2) * (s + 3) +
        s * (s + 1) * (s + 3) + s * (s + 1) * (s + 2)‖ ≤
        ‖(s + 1) * (s + 2) * (s + 3)‖ + ‖s * (s + 2) * (s + 3)‖ +
        ‖s * (s + 1) * (s + 3)‖ + ‖s * (s + 1) * (s + 2)‖ := by
      have a1 := norm_add_le ((s + 1) * (s + 2) * (s + 3) + s * (s + 2) * (s + 3) + s * (s + 1) * (s + 3)) (s * (s + 1) * (s + 2))
      have a2 := norm_add_le ((s + 1) * (s + 2) * (s + 3) + s * (s + 2) * (s + 3)) (s * (s + 1) * (s + 3))
      have a3 := norm_add_le ((s + 1) * (s + 2) * (s + 3)) (s * (s + 2) * (s + 3))
      linarith
    simp only [norm_mul] at htri
    have m1 := mul_le_mul (mul_le_mul n1 n2 (norm_nonneg _) (by norm_num)) n3 (norm_nonneg _) (by norm_num)
    have m2 := mul_le_mul (mul_le_mul n0 n2 (norm_nonneg _) (by norm_num)) n3 (norm_nonneg _) (by norm_num)
    have m3 := mul_le_mul (mul_le_mul n0 n1 (norm_nonneg _) (by norm_num)) n3 (norm_nonneg _) (by norm_num)
    have m4 := mul_le_mul (mul_le_mul n0 n1 (norm_nonneg _) (by norm_num)) n2 (norm_nonneg _) (by norm_num)
    linarith
  have nD : ‖D s‖ ≤ (416 / 1500625 : ℝ) := by
    dsimp only [D]
    have hs1n := em4Sum_norm_le (α := 1 / 4) (s := s) (by norm_num) (by simp [s])
    have hs2n := em4Sum_norm_le (α := 3 / 4) (s := s) (by norm_num) (by simp [s])
    have hsre : s.re = 1 / 2 := by simp [s]
    rw [hsre] at hs1n hs2n
    have hp1 : (1 + 1 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ (4 / (5 : ℝ)) ^ 3 := by
      have ha1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1 + 1 / 4) (by norm_num : -(1 / 2 : ℝ) - 3 ≤ -3)
      have ha2 : (1 + 1 / 4 : ℝ) ^ (-3 : ℝ) = (4 / (5 : ℝ)) ^ 3 := by rw [Real.rpow_neg (by norm_num)]; norm_num
      linarith
    have hp2 : (1 + 3 / 4 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ (4 / (7 : ℝ)) ^ 3 := by
      have ha1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1 + 3 / 4) (by norm_num : -(1 / 2 : ℝ) - 3 ≤ -3)
      have ha2 : (1 + 3 / 4 : ℝ) ^ (-3 : ℝ) = (4 / (7 : ℝ)) ^ 3 := by rw [Real.rpow_neg (by norm_num)]; norm_num
      linarith
    have h1' : ‖em4Sum (1 / 4) s‖ ≤ ((4 / (5 : ℝ)) ^ 3) / (720 * (1 / 2 + 3)) :=
      hs1n.trans (div_le_div_of_nonneg_right hp1 (by norm_num))
    have h2' : ‖em4Sum (3 / 4) s‖ ≤ ((4 / (7 : ℝ)) ^ 3) / (720 * (1 / 2 + 3)) :=
      hs2n.trans (div_le_div_of_nonneg_right hp2 (by norm_num))
    have htri := norm_sub_le (em4Sum (1 / 4) s) (em4Sum (3 / 4) s)
    linarith
  have nDd : ‖deriv D s‖ ≤ (3508 / 18907875 : ℝ) := by
    have hdiffD : deriv D s = deriv (em4Sum (1 / 4)) s - deriv (em4Sum (3 / 4)) s := by
      have d1 := (em4Sum_differentiableAt (α := 1 / 4) (s₀ := s) (by norm_num) (by simp [s])).hasDerivAt
      have d2 := (em4Sum_differentiableAt (α := 3 / 4) (s₀ := s) (by norm_num) (by simp [s])).hasDerivAt
      exact (d1.sub d2).deriv
    rw [hdiffD]
    have e1 := em4Sum_half_deriv_norm_le (α := 1 / 4) (by norm_num) t
    have e2 := em4Sum_half_deriv_norm_le (α := 3 / 4) (by norm_num) t
    have hr1 : (1 + 1 / 4 : ℝ) ^ (-3 : ℝ) = (4 / (5 : ℝ)) ^ 3 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    have hr2 : (1 + 3 / 4 : ℝ) ^ (-3 : ℝ) = (4 / (7 : ℝ)) ^ 3 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [hr1] at e1; rw [hr2] at e2
    have htri := norm_sub_le (deriv (em4Sum (1 / 4)) s) (deriv (em4Sum (3 / 4)) s)
    norm_num at e1 e2 ⊢
    linarith
  have nqpow : ‖(4 : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
    rw [hre, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_sqrt4_eq.le
  have nlogq : ‖(Real.log 4 : ℂ)‖ ≤ (173287 / 125000 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    exact (log4_bounds.2.le.trans (by norm_num))
  have hcoef1 : ‖P4_d1 s - P4 s * (Real.log 4 : ℂ)‖ ≤
      (239164904599 / 500000000 : ℝ) +
      (585962262589263 / 1000000000000 : ℝ) * (173287 / 125000 : ℝ) := by
    have h1 := norm_sub_le (P4_d1 s) (P4 s * (Real.log 4 : ℂ))
    rw [norm_mul] at h1
    have h2 := mul_le_mul nP4 nlogq (norm_nonneg _) (by norm_num)
    linarith
  have hbig : ‖(P4_d1 s - P4 s * (Real.log 4 : ℂ)) * D s + P4 s * deriv D s‖ ≤
      ((239164904599 / 500000000 : ℝ) +
        (585962262589263 / 1000000000000 : ℝ) * (173287 / 125000 : ℝ)) * (416 / 1500625 : ℝ) +
      (585962262589263 / 1000000000000 : ℝ) * (3508 / 18907875 : ℝ) := by
    have t1 := norm_add_le ((P4_d1 s - P4 s * (Real.log 4 : ℂ)) * D s) (P4 s * deriv D s)
    rw [norm_mul, norm_mul] at t1
    have m1 := mul_le_mul hcoef1 nD (norm_nonneg _) (by positivity)
    have m2 := mul_le_mul nP4 nDd (norm_nonneg _) (by norm_num)
    linarith
  have hfin := mul_le_mul hbig nqpow (norm_nonneg _) (by positivity)
  exact hfin.trans (by norm_num)



private lemma mod4_deriv_grid_point_step
    {tj : ℝ} (htj1 : 1 ≤ tj) (htj2 : tj ≤ (22 / 5 : ℝ))
    {ub ua uxb : ℂ} {eb ea exb : ℝ}
    (hub : ‖Complex.exp (-((tj * Real.log 3 : ℝ) : ℂ) * I) - ub‖ ≤ eb)
    (hua : ‖Complex.exp (-((tj * Real.log 5 : ℝ) : ℂ) * I) - ua‖ ≤ ea)
    (huxb : ‖Complex.exp (-((tj * Real.log 7 : ℝ) : ℂ) * I) - uxb‖ ≤ exb)
    {B aa ab ad1a ad1b : ℝ}
    (haa : ‖em4Aq 4 5 (1 / 2 + (tj : ℂ) * I)‖ ≤ aa)
    (hab : ‖em4Aq 4 7 (1 / 2 + (tj : ℂ) * I)‖ ≤ ab)
    (had1a : ‖em4Aq_d1 4 5 (1 / 2 + (tj : ℂ) * I)‖ ≤ ad1a)
    (had1b : ‖em4Aq_d1 4 7 (1 / 2 + (tj : ℂ) * I)‖ ≤ ad1b)
    (hm : ‖((101485516189 / 160000000000 : ℝ) : ℝ) * ub +
        (em4Aq_d1 4 5 (1 / 2 + (tj : ℂ) * I) - ((804719 / 500000 : ℝ) : ℂ) * em4Aq 4 5 (1 / 2 + (tj : ℂ) * I)) *
          (((894427 / 2000000 : ℝ) : ℝ) * ua) -
        (em4Aq_d1 4 7 (1 / 2 + (tj : ℂ) * I) - ((3891823 / 2000000 : ℝ) : ℂ) * em4Aq 4 7 (1 / 2 + (tj : ℂ) * I)) *
          (((755929 / 2000000 : ℝ) : ℝ) * uxb)‖ ≤ B)
    (hmargin : B +
      ((1732053 / 2000000000000 : ℝ) + (87889 / 80000 : ℝ) * ((1 / 2000000 : ℝ) + (577351 / 1000000 : ℝ) * eb)) +
      ((ad1a + (804719 / 500000 : ℝ) * aa) * ((1 / 2000000 : ℝ) + (223607 / 500000 : ℝ) * ea) + (3 / 1000000 : ℝ) * aa * (223607 / 500000 : ℝ)) +
      ((ad1b + (3891823 / 2000000 : ℝ) * ab) * ((1 / 2000000 : ℝ) + (75593 / 200000 : ℝ) * exb) + (9 / 2000000 : ℝ) * ab * (75593 / 200000 : ℝ)) +
      (10087 / 10000 : ℝ) ≤ 2) :
    ∀ {t : ℝ}, 1 ≤ t → t ≤ (22 / 5 : ℝ) → |t - tj| ≤ (1 / 5 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ 4), χ.IsPrimitive →
        ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  intro t ht1 ht hdiff_t χ hχ
  set sj : ℂ := 1 / 2 + (tj : ℂ) * I
  have hrem := LFunction_mod4_deriv_le χ hχ ht1 ht
  have hlip := M_alg_d1_lipschitz (q := 4) (base := 3) (xa := 5) (xb := 7)
    (T_seg := (22 / 5 : ℝ)) (L_q := (3877 / 1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) M_int_d2_mod4_le ht1 ht htj1 htj2 (by norm_num)
  have hlip' : ‖M_alg_d1 4 3 5 7 (1 / 2 + (t : ℂ) * I) - M_alg_d1 4 3 5 7 sj‖ ≤
      (3877 / 1000 : ℝ) * (1 / 5 : ℝ) :=
    hlip.trans (mul_le_mul_of_nonneg_left hdiff_t (by norm_num))
  have herr_pow : ∀ {x : ℝ} {r r' rb err_r : ℝ} {u u' : ℂ} {er : ℝ},
      0 < x → r = (Real.sqrt x)⁻¹ → |r - r'| ≤ err_r → 0 ≤ r' → r' ≤ rb →
      u = Complex.exp (-((tj * Real.log x : ℝ) : ℂ) * I) → ‖u - u'‖ ≤ er →
      ‖(x : ℂ) ^ (-sj) - (r' : ℂ) * u'‖ ≤ err_r + rb * er := by
    intro x r r' rb err_r u u' er hx hr hrr hr'0 hr'b hu huu
    have hcw : (x : ℂ) ^ (-sj) = (r : ℂ) * u := by rw [hr, hu]; simpa [sj] using cpow_half_it_eq hx tj
    rw [hcw]
    have hid : (r : ℂ) * u - (r' : ℂ) * u' = ((r - r' : ℝ) : ℂ) * u + (r' : ℂ) * (u - u') := by push_cast; ring
    have hu_n : ‖u‖ = 1 := by rw [hu]; exact norm_exp_neg_I_eq_one _
    calc ‖(r : ℂ) * u - (r' : ℂ) * u'‖
        ≤ ‖((r - r' : ℝ) : ℂ) * u‖ + ‖(r' : ℂ) * (u - u')‖ := by rw [hid]; exact norm_add_le _ _
      _ = |r - r'| * 1 + r' * ‖u - u'‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hr'0, hu_n]
      _ ≤ err_r + rb * er := by
          have := mul_le_mul hr'b huu (norm_nonneg _) (le_trans hr'0 hr'b); linarith
  have heb : ‖(3 : ℂ) ^ (-sj) - ((1154701 / 2000000 : ℝ) : ℝ) * ub‖ ≤
      (1 / 2000000 : ℝ) + (577351 / 1000000 : ℝ) * eb := by
    simpa using herr_pow (x := 3) (r := (Real.sqrt 3)⁻¹) (r' := (1154701 / 2000000 : ℝ))
      (rb := (577351 / 1000000 : ℝ)) (err_r := (1 / 2000000 : ℝ)) (er := eb)
      (by norm_num) rfl (abs_le.mpr ⟨by linarith [inv_sqrt3_bounds.1], by linarith [inv_sqrt3_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hub
  have hea : ‖(5 : ℂ) ^ (-sj) - ((894427 / 2000000 : ℝ) : ℝ) * ua‖ ≤
      (1 / 2000000 : ℝ) + (223607 / 500000 : ℝ) * ea := by
    simpa using herr_pow (x := 5) (r := (Real.sqrt 5)⁻¹) (r' := (894427 / 2000000 : ℝ))
      (rb := (223607 / 500000 : ℝ)) (err_r := (1 / 2000000 : ℝ)) (er := ea)
      (by norm_num) rfl (abs_le.mpr ⟨by linarith [inv_sqrt5_bounds.1], by linarith [inv_sqrt5_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl hua
  have hexb : ‖(7 : ℂ) ^ (-sj) - ((755929 / 2000000 : ℝ) : ℝ) * uxb‖ ≤
      (1 / 2000000 : ℝ) + (75593 / 200000 : ℝ) * exb := by
    simpa using herr_pow (x := 7) (r := (Real.sqrt 7)⁻¹) (r' := (755929 / 2000000 : ℝ))
      (rb := (75593 / 200000 : ℝ)) (err_r := (1 / 2000000 : ℝ)) (er := exb)
      (by norm_num) rfl (abs_le.mpr ⟨by linarith [inv_sqrt7_bounds.1], by linarith [inv_sqrt7_bounds.2]⟩)
      (by norm_num) (by norm_num) rfl huxb
  have hnb : ‖(3 : ℂ) ^ (-sj)‖ ≤ (577351 / 1000000 : ℝ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-sj).re = -(1 / 2 : ℝ) := by simp [sj]
    rw [hre, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]; exact (inv_sqrt3_bounds.2.trans (by norm_num))
  have hna : ‖(5 : ℂ) ^ (-sj)‖ ≤ (223607 / 500000 : ℝ) := by
    rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-sj).re = -(1 / 2 : ℝ) := by simp [sj]
    rw [hre, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]; exact (inv_sqrt5_bounds.2.trans (by norm_num))
  have hnxb : ‖(7 : ℂ) ^ (-sj)‖ ≤ (75593 / 200000 : ℝ) := by
    rw [show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-sj).re = -(1 / 2 : ℝ) := by simp [sj]
    rw [hre, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]; exact (inv_sqrt7_bounds.2.trans (by norm_num))
  have hlb_d : |Real.log 3 - (87889 / 80000 : ℝ)| ≤ (3 / 2000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [log3_bounds.1], by linarith [log3_bounds.2]⟩
  have hla_d : |Real.log 5 - (804719 / 500000 : ℝ)| ≤ (3 / 1000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [log5_bounds.1], by linarith [log5_bounds.2]⟩
  have hlxb_d : |Real.log 7 - (3891823 / 2000000 : ℝ)| ≤ (9 / 2000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [log7_bounds.1], by linarith [log7_bounds.2]⟩
  have htb_err : ‖(Real.log 3 : ℂ) * (3 : ℂ) ^ (-sj) - ((101485516189 / 160000000000 : ℝ) : ℝ) * ub‖ ≤
      (1732053 / 2000000000000 : ℝ) + (87889 / 80000 : ℝ) * ((1 / 2000000 : ℝ) + (577351 / 1000000 : ℝ) * eb) := by
    have hid : (Real.log 3 : ℂ) * (3 : ℂ) ^ (-sj) - ((101485516189 / 160000000000 : ℝ) : ℝ) * ub =
        ((Real.log 3 - (87889 / 80000 : ℝ) : ℝ) : ℂ) * (3 : ℂ) ^ (-sj) +
        ((87889 / 80000 : ℝ) : ℂ) * ((3 : ℂ) ^ (-sj) - ((1154701 / 2000000 : ℝ) : ℝ) * ub) := by push_cast; ring
    rw [hid]
    have t1 := norm_add_le (((Real.log 3 - (87889 / 80000 : ℝ) : ℝ) : ℂ) * (3 : ℂ) ^ (-sj))
      (((87889 / 80000 : ℝ) : ℂ) * ((3 : ℂ) ^ (-sj) - ((1154701 / 2000000 : ℝ) : ℝ) * ub))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (87889 / 80000 : ℝ))] at t1
    have m1 := mul_le_mul hlb_d hnb (norm_nonneg _) (by norm_num)
    have m2 := mul_le_mul_of_nonneg_left heb (by norm_num : (0 : ℝ) ≤ (87889 / 80000 : ℝ))
    linarith
  have hterm_x : ∀ {x : ℝ} {A Ad1 : ℂ} {l_m l_r r_m r_h err_r aa_b ad1_b ax_b e_x : ℝ} {u_x : ℂ},
      ‖(Real.log x - l_m : ℝ)‖ ≤ l_r → 0 ≤ l_m → 0 ≤ l_r →
      ‖A‖ ≤ aa_b → ‖Ad1‖ ≤ ad1_b → 0 ≤ aa_b → 0 ≤ ad1_b →
      ‖(x : ℂ) ^ (-sj)‖ ≤ r_h → ‖(x : ℂ) ^ (-sj) - (r_m : ℂ) * u_x‖ ≤ err_r + r_h * e_x →
      0 ≤ err_r + r_h * e_x → 0 ≤ r_h →
      ax_b = ad1_b + l_m * aa_b →
      ‖(Ad1 - (Real.log x : ℂ) * A) * (x : ℂ) ^ (-sj) - (Ad1 - (l_m : ℂ) * A) * ((r_m : ℂ) * u_x)‖ ≤
        ax_b * (err_r + r_h * e_x) + l_r * aa_b * r_h := by
    intro x A Ad1 l_m l_r r_m r_h err_r aa_b ad1_b ax_b e_x u_x hl hm0 hr0 hA hAd1 haa0 had0 hxpow herr _herr0 hrh0 hax
    have hid : (Ad1 - (Real.log x : ℂ) * A) * (x : ℂ) ^ (-sj) - (Ad1 - (l_m : ℂ) * A) * ((r_m : ℂ) * u_x) =
        (Ad1 - (l_m : ℂ) * A) * ((x : ℂ) ^ (-sj) - (r_m : ℂ) * u_x) -
        ((Real.log x - l_m : ℝ) : ℂ) * A * (x : ℂ) ^ (-sj) := by push_cast; ring
    rw [hid]
    have t1 := norm_sub_le ((Ad1 - (l_m : ℂ) * A) * ((x : ℂ) ^ (-sj) - (r_m : ℂ) * u_x))
      (((Real.log x - l_m : ℝ) : ℂ) * A * (x : ℂ) ^ (-sj))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real] at t1
    have hcoef : ‖Ad1 - (l_m : ℂ) * A‖ ≤ ax_b := by
      have t2 := norm_sub_le Ad1 ((l_m : ℂ) * A)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0] at t2
      have m1 := mul_le_mul_of_nonneg_left hA hm0
      rw [hax]; linarith
    have mA := mul_le_mul hcoef herr (norm_nonneg _) (by rw [hax]; positivity)
    have mB1 := mul_le_mul hl hA (norm_nonneg _) hr0
    have mB2 := mul_le_mul mB1 hxpow (norm_nonneg _) (mul_nonneg hr0 haa0)
    linarith
  have hta_err : ‖(em4Aq_d1 4 5 sj - (Real.log 5 : ℂ) * em4Aq 4 5 sj) * (5 : ℂ) ^ (-sj) -
        (em4Aq_d1 4 5 sj - ((804719 / 500000 : ℝ) : ℂ) * em4Aq 4 5 sj) * (((894427 / 2000000 : ℝ) : ℝ) * ua)‖ ≤
      (ad1a + (804719 / 500000 : ℝ) * aa) * ((1 / 2000000 : ℝ) + (223607 / 500000 : ℝ) * ea) + (3 / 1000000 : ℝ) * aa * (223607 / 500000 : ℝ) := by
    simpa using hterm_x (x := 5) (A := em4Aq 4 5 sj) (Ad1 := em4Aq_d1 4 5 sj)
      (l_m := (804719 / 500000 : ℝ)) (l_r := (3 / 1000000 : ℝ)) (r_m := (894427 / 2000000 : ℝ)) (r_h := (223607 / 500000 : ℝ))
      (err_r := (1 / 2000000 : ℝ)) (aa_b := aa) (ad1_b := ad1a) (ax_b := ad1a + (804719 / 500000 : ℝ) * aa)
      (e_x := ea) (u_x := ua) hla_d (by norm_num) (by norm_num) haa had1a
      (le_trans (norm_nonneg _) haa) (le_trans (norm_nonneg _) had1a) (by simpa using hna) (by simpa using hea)
      (le_trans (norm_nonneg _) hea) (by norm_num) rfl
  have htb2_err : ‖(em4Aq_d1 4 7 sj - (Real.log 7 : ℂ) * em4Aq 4 7 sj) * (7 : ℂ) ^ (-sj) -
        (em4Aq_d1 4 7 sj - ((3891823 / 2000000 : ℝ) : ℂ) * em4Aq 4 7 sj) * (((755929 / 2000000 : ℝ) : ℝ) * uxb)‖ ≤
      (ad1b + (3891823 / 2000000 : ℝ) * ab) * ((1 / 2000000 : ℝ) + (75593 / 200000 : ℝ) * exb) + (9 / 2000000 : ℝ) * ab * (75593 / 200000 : ℝ) := by
    simpa using hterm_x (x := 7) (A := em4Aq 4 7 sj) (Ad1 := em4Aq_d1 4 7 sj)
      (l_m := (3891823 / 2000000 : ℝ)) (l_r := (9 / 2000000 : ℝ)) (r_m := (755929 / 2000000 : ℝ)) (r_h := (75593 / 200000 : ℝ))
      (err_r := (1 / 2000000 : ℝ)) (aa_b := ab) (ad1_b := ad1b) (ax_b := ad1b + (3891823 / 2000000 : ℝ) * ab)
      (e_x := exb) (u_x := uxb) hlxb_d (by norm_num) (by norm_num) hab had1b
      (le_trans (norm_nonneg _) hab) (le_trans (norm_nonneg _) had1b) (by simpa using hnxb) (by simpa using hexb)
      (le_trans (norm_nonneg _) hexb) (by norm_num) rfl
  set Mp_app := ((101485516189 / 160000000000 : ℝ) : ℝ) * ub +
      (em4Aq_d1 4 5 sj - ((804719 / 500000 : ℝ) : ℂ) * em4Aq 4 5 sj) * (((894427 / 2000000 : ℝ) : ℝ) * ua) -
      (em4Aq_d1 4 7 sj - ((3891823 / 2000000 : ℝ) : ℂ) * em4Aq 4 7 sj) * (((755929 / 2000000 : ℝ) : ℝ) * uxb)
  have hMpj : ‖M_alg_d1 4 3 5 7 sj‖ ≤ B +
      ((1732053 / 2000000000000 : ℝ) + (87889 / 80000 : ℝ) * ((1 / 2000000 : ℝ) + (577351 / 1000000 : ℝ) * eb)) +
      ((ad1a + (804719 / 500000 : ℝ) * aa) * ((1 / 2000000 : ℝ) + (223607 / 500000 : ℝ) * ea) + (3 / 1000000 : ℝ) * aa * (223607 / 500000 : ℝ)) +
      ((ad1b + (3891823 / 2000000 : ℝ) * ab) * ((1 / 2000000 : ℝ) + (75593 / 200000 : ℝ) * exb) + (9 / 2000000 : ℝ) * ab * (75593 / 200000 : ℝ)) := by
    have hdiff : M_alg_d1 4 3 5 7 sj - Mp_app =
        ((Real.log 3 : ℂ) * (3 : ℂ) ^ (-sj) - ((101485516189 / 160000000000 : ℝ) : ℝ) * ub) +
        ((em4Aq_d1 4 5 sj - (Real.log 5 : ℂ) * em4Aq 4 5 sj) * (5 : ℂ) ^ (-sj) -
          (em4Aq_d1 4 5 sj - ((804719 / 500000 : ℝ) : ℂ) * em4Aq 4 5 sj) * (((894427 / 2000000 : ℝ) : ℝ) * ua)) -
        ((em4Aq_d1 4 7 sj - (Real.log 7 : ℂ) * em4Aq 4 7 sj) * (7 : ℂ) ^ (-sj) -
          (em4Aq_d1 4 7 sj - ((3891823 / 2000000 : ℝ) : ℂ) * em4Aq 4 7 sj) * (((755929 / 2000000 : ℝ) : ℝ) * uxb)) := by
      unfold M_alg_d1; dsimp only [Mp_app]; simp only [Complex.ofReal_ofNat]; ring
    have htri := norm_add_le (M_alg_d1 4 3 5 7 sj - Mp_app) Mp_app
    rw [sub_add_cancel] at htri
    have hsub := norm_sub_le ((Real.log 3 : ℂ) * (3 : ℂ) ^ (-sj) - ((101485516189 / 160000000000 : ℝ) : ℝ) * ub +
        ((em4Aq_d1 4 5 sj - (Real.log 5 : ℂ) * em4Aq 4 5 sj) * (5 : ℂ) ^ (-sj) -
          (em4Aq_d1 4 5 sj - ((804719 / 500000 : ℝ) : ℂ) * em4Aq 4 5 sj) * (((894427 / 2000000 : ℝ) : ℝ) * ua)))
        ((em4Aq_d1 4 7 sj - (Real.log 7 : ℂ) * em4Aq 4 7 sj) * (7 : ℂ) ^ (-sj) -
          (em4Aq_d1 4 7 sj - ((3891823 / 2000000 : ℝ) : ℂ) * em4Aq 4 7 sj) * (((755929 / 2000000 : ℝ) : ℝ) * uxb))
    have hadd := norm_add_le ((Real.log 3 : ℂ) * (3 : ℂ) ^ (-sj) - ((101485516189 / 160000000000 : ℝ) : ℝ) * ub)
        ((em4Aq_d1 4 5 sj - (Real.log 5 : ℂ) * em4Aq 4 5 sj) * (5 : ℂ) ^ (-sj) -
          (em4Aq_d1 4 5 sj - ((804719 / 500000 : ℝ) : ℂ) * em4Aq 4 5 sj) * (((894427 / 2000000 : ℝ) : ℝ) * ua))
    rw [← hdiff] at hsub
    linarith
  have hf1 := norm_add_le (deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I) -
      M_alg_d1 4 3 5 7 (1 / 2 + (t : ℂ) * I))
      (M_alg_d1 4 3 5 7 (1 / 2 + (t : ℂ) * I))
  rw [sub_add_cancel] at hf1
  have hf2 := norm_add_le (M_alg_d1 4 3 5 7 (1 / 2 + (t : ℂ) * I) -
      M_alg_d1 4 3 5 7 sj) (M_alg_d1 4 3 5 7 sj)
  rw [sub_add_cancel] at hf2
  linarith


private lemma cisD4_3_0 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((12483 / 50000 : ℝ) : ℂ) + ((-48413 / 50000 : ℝ) : ℂ) * I))‖ ≤ (147 / 500000 : ℝ) := by
  have hlog := log3_bounds
  have hd : |((6 / 5 : ℝ) * Real.log 3) / 16 - (103 / 1250 : ℝ)| ≤ (21 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (103 / 1250 : ℝ)) (c0 := (4983 / 5000 : ℝ)) (s0 := (-8231 / 100000 : ℝ))
    (c1 := (24661 / 25000 : ℝ)) (s1 := (-8203 / 50000 : ℝ)) (c2 := (18923 / 20000 : ℝ)) (s2 := (-32367 / 100000 : ℝ))
    (c3 := (19761 / 25000 : ℝ)) (s3 := (-1914 / 3125 : ℝ)) (c4 := (12483 / 50000 : ℝ)) (s4 := (-48413 / 50000 : ℝ))
    (ε0 := (151 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cisD4_3_step :
    ‖Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I))‖ ≤ (7 / 25000 : ℝ) := by
  have hlog := log3_bounds
  have hd : |((2 / 5 : ℝ) * Real.log 3) / 16 - (2747 / 100000 : ℝ)| ≤ (3 / 625000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (2747 / 100000 : ℝ)) (c0 := (49981 / 50000 : ℝ)) (s0 := (-2747 / 100000 : ℝ))
    (c1 := (99849 / 100000 : ℝ)) (s1 := (-1373 / 25000 : ℝ)) (c2 := (24849 / 25000 : ℝ)) (s2 := (-10967 / 100000 : ℝ))
    (c3 := (97593 / 100000 : ℝ)) (s3 := (-10901 / 50000 : ℝ)) (c4 := (90491 / 100000 : ℝ)) (s4 := (-21277 / 50000 : ℝ))
    (ε0 := (11 / 1000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cisD4_3_1 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-18611 / 100000 : ℝ) : ℂ) + ((-98243 / 100000 : ℝ) : ℂ) * I))‖ ≤ (29 / 50000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cisD4_3_0 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((12483 / 50000 : ℝ) : ℂ) + ((-48413 / 50000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-18611 / 100000 : ℝ) : ℂ) + ((-98243 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_3_2 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 3 : ℝ) * I) - ((((-7331 / 12500 : ℝ) : ℂ) + ((-80981 / 100000 : ℝ) : ℂ) * I))‖ ≤ (217 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cisD4_3_1 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-18611 / 100000 : ℝ) : ℂ) + ((-98243 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-7331 / 12500 : ℝ) : ℂ) + ((-80981 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_3_3 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-21883 / 25000 : ℝ) : ℂ) + ((-48323 / 100000 : ℝ) : ℂ) * I))‖ ≤ (231 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cisD4_3_2 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-7331 / 12500 : ℝ) : ℂ) + ((-80981 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-21883 / 25000 : ℝ) : ℂ) + ((-48323 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_3_4 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-24943 / 25000 : ℝ) : ℂ) + ((-81 / 1250 : ℝ) : ℂ) * I))‖ ≤ (9 / 6250 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_3_3 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-21883 / 25000 : ℝ) : ℂ) + ((-48323 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-24943 / 25000 : ℝ) : ℂ) + ((-81 / 1250 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_3_5 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-46521 / 50000 : ℝ) : ℂ) + ((36593 / 100000 : ℝ) : ℂ) * I))‖ ≤ (431 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cisD4_3_4 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-24943 / 25000 : ℝ) : ℂ) + ((-81 / 1250 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-46521 / 50000 : ℝ) : ℂ) + ((36593 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_3_6 :
    ‖Complex.exp (-((18 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((-68623 / 100000 : ℝ) : ℂ) + ((36353 / 50000 : ℝ) : ℂ) * I))‖ ≤ (503 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((18 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (7 / 1000000 : ℝ)) cisD4_3_5 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-46521 / 50000 : ℝ) : ℂ) + ((36593 / 100000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-68623 / 100000 : ℝ) : ℂ) + ((36353 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_3_7 :
    ‖Complex.exp (-((4 : ℝ) * Real.log 3 : ℝ) * I) - ((((-15579 / 50000 : ℝ) : ℂ) + ((47497 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1149 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((4 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((18 / 5 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cisD4_3_6 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-68623 / 100000 : ℝ) : ℂ) + ((36353 / 50000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((-15579 / 50000 : ℝ) : ℂ) + ((47497 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_3_8 :
    ‖Complex.exp (-((22 / 5 : ℝ) * Real.log 3 : ℝ) * I) - ((((12229 / 100000 : ℝ) : ℂ) + ((4961 / 5000 : ℝ) : ℂ) * I))‖ ≤ (2583 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((22 / 5 : ℝ) * Real.log 3 : ℝ) * I) =
      Complex.exp (-((4 : ℝ) * Real.log 3 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 3 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_3_7 cisD4_3_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-15579 / 50000 : ℝ) : ℂ) + ((47497 / 50000 : ℝ) : ℂ) * I)) * ((((90491 / 100000 : ℝ) : ℂ) + ((-21277 / 50000 : ℝ) : ℂ) * I)) - ((((12229 / 100000 : ℝ) : ℂ) + ((4961 / 5000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_0 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-8819 / 25000 : ℝ) : ℂ) + ((-46773 / 50000 : ℝ) : ℂ) * I))‖ ≤ (427 / 1000000 : ℝ) := by
  have hlog := log5_bounds
  have hd : |((6 / 5 : ℝ) * Real.log 5) / 16 - (12071 / 100000 : ℝ)| ≤ (3 / 1250000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (12071 / 100000 : ℝ)) (c0 := (99271 / 100000 : ℝ)) (s0 := (-6021 / 50000 : ℝ))
    (c1 := (97097 / 100000 : ℝ)) (s1 := (-5977 / 25000 : ℝ)) (c2 := (44281 / 50000 : ℝ)) (s2 := (-11607 / 25000 : ℝ))
    (c3 := (56877 / 100000 : ℝ)) (s3 := (-16447 / 20000 : ℝ)) (c4 := (-8819 / 25000 : ℝ)) (s4 := (-46773 / 50000 : ℝ))
    (ε0 := (43 / 2000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cisD4_5_step :
    ‖Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I))‖ ≤ (9 / 50000 : ℝ) := by
  have hlog := log5_bounds
  have hd : |((2 / 5 : ℝ) * Real.log 5) / 16 - (503 / 12500 : ℝ)| ≤ (21 / 5000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (503 / 12500 : ℝ)) (c0 := (99919 / 100000 : ℝ)) (s0 := (-4023 / 100000 : ℝ))
    (c1 := (24919 / 25000 : ℝ)) (s1 := (-8039 / 100000 : ℝ)) (c2 := (98707 / 100000 : ℝ)) (s2 := (-8013 / 50000 : ℝ))
    (c3 := (47431 / 50000 : ℝ)) (s3 := (-15819 / 50000 : ℝ)) (c4 := (39989 / 50000 : ℝ)) (s4 := (-2401 / 4000 : ℝ))
    (ε0 := (7 / 1250000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cisD4_5_1 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-21091 / 25000 : ℝ) : ℂ) + ((-26821 / 50000 : ℝ) : ℂ) * I))‖ ≤ (61 / 100000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 1000000 : ℝ)) cisD4_5_0 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-8819 / 25000 : ℝ) : ℂ) + ((-46773 / 50000 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((-21091 / 25000 : ℝ) : ℂ) + ((-26821 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_2 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 5 : ℝ) * I) - ((((-99671 / 100000 : ℝ) : ℂ) + ((3869 / 50000 : ℝ) : ℂ) * I))‖ ≤ (199 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cisD4_5_1 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-21091 / 25000 : ℝ) : ℂ) + ((-26821 / 50000 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((-99671 / 100000 : ℝ) : ℂ) + ((3869 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_3 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-7507 / 10000 : ℝ) : ℂ) + ((2063 / 3125 : ℝ) : ℂ) * I))‖ ≤ (49 / 50000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cisD4_5_2 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-99671 / 100000 : ℝ) : ℂ) + ((3869 / 50000 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((-7507 / 10000 : ℝ) : ℂ) + ((2063 / 3125 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_4 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((-20413 / 100000 : ℝ) : ℂ) + ((97859 / 100000 : ℝ) : ℂ) * I))‖ ≤ (233 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_5_3 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-7507 / 10000 : ℝ) : ℂ) + ((2063 / 3125 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((-20413 / 100000 : ℝ) : ℂ) + ((97859 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_5 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((21207 / 50000 : ℝ) : ℂ) + ((90519 / 100000 : ℝ) : ℂ) * I))‖ ≤ (27 / 20000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_5_4 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-20413 / 100000 : ℝ) : ℂ) + ((97859 / 100000 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((21207 / 50000 : ℝ) : ℂ) + ((90519 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_6 :
    ‖Complex.exp (-((18 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((2758 / 3125 : ℝ) : ℂ) + ((5867 / 12500 : ℝ) : ℂ) * I))‖ ≤ (767 / 500000 : ℝ) := by
  have hexp : Complex.exp (-((18 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cisD4_5_5 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((21207 / 50000 : ℝ) : ℂ) + ((90519 / 100000 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((2758 / 3125 : ℝ) : ℂ) + ((5867 / 12500 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_7 :
    ‖Complex.exp (-((4 : ℝ) * Real.log 5 : ℝ) * I) - ((((98759 / 100000 : ℝ) : ℂ) + ((-15437 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1719 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((4 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((18 / 5 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_5_6 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((2758 / 3125 : ℝ) : ℂ) + ((5867 / 12500 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((98759 / 100000 : ℝ) : ℂ) + ((-15437 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_5_8 :
    ‖Complex.exp (-((22 / 5 : ℝ) * Real.log 5 : ℝ) * I) - ((((69719 / 100000 : ℝ) : ℂ) + ((-35813 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1907 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((22 / 5 : ℝ) * Real.log 5 : ℝ) * I) =
      Complex.exp (-((4 : ℝ) * Real.log 5 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 5 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cisD4_5_7 cisD4_5_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((98759 / 100000 : ℝ) : ℂ) + ((-15437 / 100000 : ℝ) : ℂ) * I)) * ((((39989 / 50000 : ℝ) : ℂ) + ((-2401 / 4000 : ℝ) : ℂ) * I)) - ((((69719 / 100000 : ℝ) : ℂ) + ((-35813 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_0 :
    ‖Complex.exp (-((6 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-69177 / 100000 : ℝ) : ℂ) + ((-18043 / 25000 : ℝ) : ℂ) * I))‖ ≤ (141 / 250000 : ℝ) := by
  have hlog := log7_bounds
  have hd : |((6 / 5 : ℝ) * Real.log 7) / 16 - (7297 / 50000 : ℝ)| ≤ (37 / 10000000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (7297 / 50000 : ℝ)) (c0 := (19787 / 20000 : ℝ)) (s0 := (-7271 / 50000 : ℝ))
    (c1 := (95767 / 100000 : ℝ)) (s1 := (-14387 / 50000 : ℝ)) (c2 := (41717 / 50000 : ℝ)) (s2 := (-6889 / 12500 : ℝ))
    (c3 := (39239 / 100000 : ℝ)) (s3 := (-22991 / 25000 : ℝ)) (c4 := (-69177 / 100000 : ℝ)) (s4 := (-18043 / 25000 : ℝ))
    (ε0 := (307 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cisD4_7_step :
    ‖Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I))‖ ≤ (131 / 500000 : ℝ) := by
  have hlog := log7_bounds
  have hd : |((2 / 5 : ℝ) * Real.log 7) / 16 - (973 / 20000 : ℝ)| ≤ (3 / 1250000 : ℝ) :=
    abs_le.mpr ⟨by linarith [hlog.1], by linarith [hlog.2]⟩
  exact cis_16_approx (q := (973 / 20000 : ℝ)) (c0 := (99881 / 100000 : ℝ)) (s0 := (-4863 / 100000 : ℝ))
    (c1 := (49763 / 50000 : ℝ)) (s1 := (-4857 / 50000 : ℝ)) (c2 := (98111 / 100000 : ℝ)) (s2 := (-2417 / 12500 : ℝ))
    (c3 := (92519 / 100000 : ℝ)) (s3 := (-37941 / 100000 : ℝ)) (c4 := (35601 / 50000 : ℝ)) (s4 := (-14041 / 20000 : ℝ))
    (ε0 := (101 / 10000000 : ℝ)) (by norm_num) (by norm_num at hd ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cisD4_7_1 :
    ‖Complex.exp (-((8 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-24981 / 25000 : ℝ) : ℂ) + ((-1411 / 50000 : ℝ) : ℂ) * I))‖ ≤ (831 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((8 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((6 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_7_0 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-69177 / 100000 : ℝ) : ℂ) + ((-18043 / 25000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((-24981 / 25000 : ℝ) : ℂ) + ((-1411 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_2 :
    ‖Complex.exp (-((2 : ℝ) * Real.log 7 : ℝ) * I) - ((((-73129 / 100000 : ℝ) : ℂ) + ((34071 / 50000 : ℝ) : ℂ) * I))‖ ≤ (1097 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((2 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((8 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 250000 : ℝ)) cisD4_7_1 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-24981 / 25000 : ℝ) : ℂ) + ((-1411 / 50000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((-73129 / 100000 : ℝ) : ℂ) + ((34071 / 50000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_3 :
    ‖Complex.exp (-((12 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-423 / 10000 : ℝ) : ℂ) + ((99859 / 100000 : ℝ) : ℂ) * I))‖ ≤ (273 / 200000 : ℝ) := by
  have hexp : Complex.exp (-((12 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((2 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (3 / 500000 : ℝ)) cisD4_7_2 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-73129 / 100000 : ℝ) : ℂ) + ((34071 / 50000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((-423 / 10000 : ℝ) : ℂ) + ((99859 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_4 :
    ‖Complex.exp (-((14 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((33547 / 50000 : ℝ) : ℂ) + ((74071 / 100000 : ℝ) : ℂ) * I))‖ ≤ (51 / 31250 : ℝ) := by
  have hexp : Complex.exp (-((14 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((12 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_7_3 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((-423 / 10000 : ℝ) : ℂ) + ((99859 / 100000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((33547 / 50000 : ℝ) : ℂ) + ((74071 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_5 :
    ‖Complex.exp (-((16 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((49887 / 50000 : ℝ) : ℂ) + ((5637 / 100000 : ℝ) : ℂ) * I))‖ ≤ (1899 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((16 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((14 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_7_4 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((33547 / 50000 : ℝ) : ℂ) + ((74071 / 100000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((49887 / 50000 : ℝ) : ℂ) + ((5637 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_6 :
    ‖Complex.exp (-((18 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((74999 / 100000 : ℝ) : ℂ) + ((-66033 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2169 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((18 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((16 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 125000 : ℝ)) cisD4_7_5 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((49887 / 50000 : ℝ) : ℂ) + ((5637 / 100000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((74999 / 100000 : ℝ) : ℂ) + ((-66033 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_7 :
    ‖Complex.exp (-((4 : ℝ) * Real.log 7 : ℝ) * I) - ((((3521 / 50000 : ℝ) : ℂ) + ((-9967 / 10000 : ℝ) : ℂ) * I))‖ ≤ (609 / 250000 : ℝ) := by
  have hexp : Complex.exp (-((4 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((18 / 5 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_7_6 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((74999 / 100000 : ℝ) : ℂ) + ((-66033 / 100000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((3521 / 50000 : ℝ) : ℂ) + ((-9967 / 10000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma cisD4_7_8 :
    ‖Complex.exp (-((22 / 5 : ℝ) * Real.log 7 : ℝ) * I) - ((((-64959 / 100000 : ℝ) : ℂ) + ((-75911 / 100000 : ℝ) : ℂ) * I))‖ ≤ (2703 / 1000000 : ℝ) := by
  have hexp : Complex.exp (-((22 / 5 : ℝ) * Real.log 7 : ℝ) * I) =
      Complex.exp (-((4 : ℝ) * Real.log 7 : ℝ) * I) *
        Complex.exp (-((2 / 5 : ℝ) * Real.log 7 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  refine cis_step_mul (δ := (1 / 200000 : ℝ)) cisD4_7_7 cisD4_7_step (norm_exp_neg_I_eq_one _).le
    (norm_le_one_of_sq (by norm_num)) (by norm_num) ?_
  have hcm := norm_complex_le_re_im (((((3521 / 50000 : ℝ) : ℂ) + ((-9967 / 10000 : ℝ) : ℂ) * I)) * ((((35601 / 50000 : ℝ) : ℂ) + ((-14041 / 20000 : ℝ) : ℂ) * I)) - ((((-64959 / 100000 : ℝ) : ℂ) + ((-75911 / 100000 : ℝ) : ℂ) * I)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero] at hcm
  norm_num at hcm ⊢; linarith

private lemma ptD4_0 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (6 / 5 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (6 / 5 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_0 cisD4_5_0 cisD4_7_0
    (B := (1609 / 5000 : ℝ)) (aa := (8283 / 10000 : ℝ)) (ab := (11869 / 10000 : ℝ)) (ad1a := (1981 / 2500 : ℝ)) (ad1b := (10713 / 10000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_1 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (8 / 5 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (8 / 5 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_1 cisD4_5_1 cisD4_7_1
    (B := (441 / 1250 : ℝ)) (aa := (6867 / 10000 : ℝ)) (ab := (1183 / 1250 : ℝ)) (ad1a := (1269 / 2500 : ℝ)) (ad1b := (133 / 200 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_2 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (2 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (2 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_2 cisD4_5_2 cisD4_7_2
    (B := (1963 / 5000 : ℝ)) (aa := (3031 / 5000 : ℝ)) (ab := (1993 / 2500 : ℝ)) (ad1a := (909 / 2500 : ℝ)) (ad1b := (4579 / 10000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_3 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (12 / 5 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (12 / 5 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_3 cisD4_5_3 cisD4_7_3
    (B := (4413 / 10000 : ℝ)) (aa := (5607 / 10000 : ℝ)) (ab := (6997 / 10000 : ℝ)) (ad1a := (177 / 625 : ℝ)) (ad1b := (1701 / 5000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_4 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (14 / 5 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (14 / 5 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_4 cisD4_5_4 cisD4_7_4
    (B := (499 / 1000 : ℝ)) (aa := (2687 / 5000 : ℝ)) (ab := (6339 / 10000 : ℝ)) (ad1a := (1177 / 5000 : ℝ)) (ad1b := (2679 / 10000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_5 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (16 / 5 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (16 / 5 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_5 cisD4_5_5 cisD4_7_5
    (B := (5657 / 10000 : ℝ)) (aa := (5293 / 10000 : ℝ)) (ab := (589 / 1000 : ℝ)) (ad1a := (103 / 500 : ℝ)) (ad1b := (2209 / 10000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_6 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (18 / 5 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (18 / 5 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_6 cisD4_5_6 cisD4_7_6
    (B := (3207 / 5000 : ℝ)) (aa := (2663 / 5000 : ℝ)) (ab := (1397 / 2500 : ℝ)) (ad1a := (939 / 5000 : ℝ)) (ad1b := (189 / 1000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_7 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (4 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (4 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_7 cisD4_5_7 cisD4_7_7
    (B := (907 / 1250 : ℝ)) (aa := (5449 / 10000 : ℝ)) (ab := (1079 / 2000 : ℝ)) (ad1a := (177 / 1000 : ℝ)) (ad1b := (1669 / 10000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

private lemma ptD4_8 {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ (22 / 5 : ℝ))
    (hdt : |t - (22 / 5 : ℝ)| ≤ (1 / 5 : ℝ)) (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * I)‖ ≤ 2 := by
  refine mod4_deriv_grid_point_step (tj := (22 / 5 : ℝ)) (by norm_num) (by norm_num)
    cisD4_3_8 cisD4_5_8 cisD4_7_8
    (B := (409 / 500 : ℝ)) (aa := (5649 / 10000 : ℝ)) (ab := (2643 / 5000 : ℝ)) (ad1a := (857 / 5000 : ℝ)) (ad1b := (1513 / 10000 : ℝ))
    ?_ ?_ ?_ ?_ ?_ (by norm_num) ht1 ht hdt χ hχ
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num
  · refine norm_le_of_sq (by norm_num) ?_; simp only [em4Aq_d1, em4Aq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, sq]; norm_num

end LineDeriv4Helpers

variable {q : ℕ} [NeZero q] in
theorem solution (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst hq
  norm_num at ht
  have hpi : 2 * Real.pi * Real.exp 1 < 1708 / 100 := by
    have hp : Real.pi < 3.1416 := Real.pi_lt_d4
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h1 : 2 * Real.pi * Real.exp 1 < 2 * 3.1416 * Real.exp 1 :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos 1)
    have h2 : 2 * 3.1416 * Real.exp 1 < 2 * 3.1416 * 2.7182818286 :=
      mul_lt_mul_of_pos_left he (by norm_num)
    linarith
  have ht_seg : t ≤ (22 / 5 : ℝ) := by linarith
  rcases le_or_gt t (7 / 5 : ℝ) with h0 | h0
  · exact ptD4_0 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  rcases le_or_gt t (9 / 5 : ℝ) with h1 | h1
  · exact ptD4_1 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  rcases le_or_gt t (11 / 5 : ℝ) with h2 | h2
  · exact ptD4_2 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  rcases le_or_gt t (13 / 5 : ℝ) with h3 | h3
  · exact ptD4_3 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  rcases le_or_gt t (3 : ℝ) with h4 | h4
  · exact ptD4_4 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  rcases le_or_gt t (17 / 5 : ℝ) with h5 | h5
  · exact ptD4_5 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  rcases le_or_gt t (19 / 5 : ℝ) with h6 | h6
  · exact ptD4_6 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  rcases le_or_gt t (21 / 5 : ℝ) with h7 | h7
  · exact ptD4_7 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
  · exact ptD4_8 ht1 ht_seg (abs_le.mpr ⟨by linarith, by linarith⟩) χ hχ
