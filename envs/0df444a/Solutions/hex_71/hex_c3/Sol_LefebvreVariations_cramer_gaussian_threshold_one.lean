-- Prove2me | solution 1 for LefebvreVariations.cramer_gaussian_threshold_one
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T16:51:13.864909+00:00
-- url     : https://prove2.me/submissions/13b35851-f9fb-4055-8a65-270d5ea86e1d

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

section CramerGaussianHelpers

private lemma gaussianReal_tail_lower (n : ℕ) (hn : 1 ≤ n) :
    (Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹ * Real.exp (-((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ))) ≤
      (gaussianReal 0 (n : NNReal)).real (Set.Ici (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hvn : (n : NNReal) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hsub : (gaussianReal 0 (n : NNReal)) (Set.Icc (n : ℝ) (n + 1)) ≤
      (gaussianReal 0 (n : NNReal)) (Set.Ici (n : ℝ)) :=
    measure_mono fun _ hx => hx.1
  have hint_eq : (gaussianReal 0 (n : NNReal)) (Set.Icc (n : ℝ) (n + 1)) =
      ENNReal.ofReal (∫ x in Set.Icc (n : ℝ) (n + 1), gaussianPDFReal 0 (n : NNReal) x) :=
    gaussianReal_apply_eq_integral 0 hvn _
  set c : ℝ := (Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹ * Real.exp (-((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ)))
  have hc_pos : 0 < c := by positivity
  have hpdf_cont : Continuous (gaussianPDFReal 0 (n : NNReal)) := by
    unfold gaussianPDFReal; fun_prop
  have hint_ge : c ≤ ∫ x in Set.Icc (n : ℝ) (n + 1), gaussianPDFReal 0 (n : NNReal) x := by
    have hmono := setIntegral_mono_on (f := fun _ => c) (g := gaussianPDFReal 0 (n : NNReal))
      (s := Set.Icc (n : ℝ) (n + 1)) (μ := volume)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hpdf_cont.continuousOn.integrableOn_Icc) measurableSet_Icc fun x hx => by
        dsimp [c, gaussianPDFReal]
        rw [NNReal.coe_natCast]
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        gcongr <;> linarith [hx.1, hx.2, hnn]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)] at hmono
    simpa using hmono
  rw [Measure.real_def]
  calc c = (ENNReal.ofReal c).toReal := (ENNReal.toReal_ofReal hc_pos.le).symm
    _ ≤ (ENNReal.ofReal (∫ x in Set.Icc (n : ℝ) (n + 1), gaussianPDFReal 0 (n : NNReal) x)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hint_ge)
    _ = ((gaussianReal 0 (n : NNReal)) (Set.Icc (n : ℝ) (n + 1))).toReal := by rw [← hint_eq]
    _ ≤ ((gaussianReal 0 (n : NNReal)) (Set.Ici (n : ℝ))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hsub

end CramerGaussianHelpers

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlaw : P.map (X 0) = gaussianReal 0 1) :
    Tendsto
      (fun n : ℕ => (1 / (n : ℝ)) *
        Real.log ((P {ω | (n : ℝ) * (1 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω}).toReal))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have hS_law : ∀ n : ℕ, P.map (∑ j ∈ Finset.range n, X j) = gaussianReal 0 (n : NNReal) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, gaussianReal_zero_var]
      rw [show (0 : Ω → ℝ) = fun _ => (0 : ℝ) from rfl, Measure.map_const, measure_univ, one_smul]
    | succ n ih =>
      have hind := hindep.indepFun_sum_range_succ hmeas n
      have hXn : P.map (X n) = gaussianReal 0 1 := (hident n).map_eq.trans hlaw
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hind ih hXn
      rw [Finset.sum_range_succ, hadd, add_zero, Nat.cast_add, Nat.cast_one]
  have hP_eq : ∀ n : ℕ, (P {ω | (n : ℝ) * (1 : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω}).toReal =
      (gaussianReal 0 (n : NNReal)).real (Set.Ici (n : ℝ)) := by
    intro n
    have hS_meas : Measurable (∑ j ∈ Finset.range n, X j) := by
      rw [show (∑ j ∈ Finset.range n, X j) = fun ω => ∑ i ∈ Finset.range n, X i ω by
        funext ω; simp [Finset.sum_apply]]
      exact Finset.measurable_sum _ fun i _ => hmeas i
    rw [Measure.real_def, ← hS_law n, Measure.map_apply hS_meas measurableSet_Ici]
    congr 2
    ext ω
    simp [Finset.sum_apply]
  have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    refine h.congr fun n => by simp
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_tend : Tendsto (fun n : ℕ =>
      -(1 / 2 : ℝ) - (n : ℝ)⁻¹ - (1 / 2) * (n : ℝ)⁻¹ ^ 2 -
        (1 / 2) * Real.log (2 * Real.pi) * (n : ℝ)⁻¹ - (1 / 2) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
    have h1 := (((tendsto_const_nhds (x := -(1 / 2 : ℝ))).sub hinv).sub
      ((hinv.pow 2).const_mul (1 / 2 : ℝ))).sub
      (hinv.const_mul ((1 / 2 : ℝ) * Real.log (2 * Real.pi)))
    have h2 := h1.sub (hlog_div.const_mul (1 / 2 : ℝ))
    simpa [mul_comm] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hP_eq n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set c : ℝ := (Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹ * Real.exp (-((n : ℝ) + 1) ^ 2 / (2 * (n : ℝ)))
    have hc_pos : 0 < c := by positivity
    have hreal_ge := gaussianReal_tail_lower n hn
    have hlog_ge : Real.log c ≤ Real.log ((gaussianReal 0 (n : NNReal)).real (Set.Ici (n : ℝ))) :=
      Real.log_le_log hc_pos hreal_ge
    have hlog_c : Real.log c = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (n : ℝ) -
        ((n : ℝ) / 2 + 1 + 1 / (2 * (n : ℝ))) := by
      dsimp [c]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) hn_pos.ne', Real.log_exp]
      field_simp [hn_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [hlog_c] at hmul
    have hident_r : (1 / (n : ℝ)) * (-(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (n : ℝ) -
        ((n : ℝ) / 2 + 1 + 1 / (2 * (n : ℝ)))) =
        -(1 / 2 : ℝ) - (n : ℝ)⁻¹ - (1 / 2) * (n : ℝ)⁻¹ ^ 2 -
        (1 / 2) * Real.log (2 * Real.pi) * (n : ℝ)⁻¹ - (1 / 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hP_eq n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (μ := gaussianReal 0 (n : NNReal)) (f := fun x : ℝ => Real.exp (1 * x))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (integrable_exp_mul_gaussianReal 1) (Real.exp (n : ℝ))
    have hset : {x : ℝ | Real.exp (n : ℝ) ≤ Real.exp (1 * x)} = Set.Ici (n : ℝ) := by
      ext x; simp [Real.exp_le_exp]
    rw [hset] at hmk
    have hmgf : ∫ x : ℝ, Real.exp (1 * x) ∂(gaussianReal 0 (n : NNReal)) = Real.exp ((n : ℝ) / 2) := by
      have h := mgf_gaussianReal (p := gaussianReal 0 (n : NNReal)) (X := id) (Measure.map_id) (1 : ℝ)
      dsimp [mgf] at h
      simpa using h
    rw [hmgf] at hmk
    have hreal_le : (gaussianReal 0 (n : NNReal)).real (Set.Ici (n : ℝ)) ≤ Real.exp (-(n : ℝ) / 2) := by
      have h1 : Real.exp (n : ℝ) * (gaussianReal 0 (n : NNReal)).real (Set.Ici (n : ℝ)) ≤
          Real.exp (n : ℝ) * Real.exp (-(n : ℝ) / 2) := by
        rw [← Real.exp_add]; convert hmk using 2; ring
      exact le_of_mul_le_mul_left h1 (Real.exp_pos _)
    have hreal_pos : 0 < (gaussianReal 0 (n : NNReal)).real (Set.Ici (n : ℝ)) :=
      lt_of_lt_of_le (by positivity) (gaussianReal_tail_lower n hn)
    have hlog_le : Real.log ((gaussianReal 0 (n : NNReal)).real (Set.Ici (n : ℝ))) ≤ -(n : ℝ) / 2 := by
      rw [← Real.log_exp (-(n : ℝ) / 2)]
      exact Real.log_le_log hreal_pos hreal_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hsimp : (1 / (n : ℝ)) * (-(n : ℝ) / 2) = -(1 / 2 : ℝ) := by field_simp [hn_pos.ne']
    linarith
