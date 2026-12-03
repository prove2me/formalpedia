-- Prove2me | solution 1 for RoughSurfaceScattering.incData_point_diffquot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T07:24:55.457585+00:00
-- url     : https://prove2.me/submissions/42c15322-328f-4207-a07e-65f61303b6f6

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Filter Topology InnerProductSpace Set
open MeasureTheory Filter Topology Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



noncomputable def Lam (w : R2) : ℝ := ‖w‖ ^ 2 * Real.log (‖w‖ ^ 2)

noncomputable def Lam' (w : R2) : R2 →L[ℝ] ℝ :=
  (Real.log (‖w‖ ^ 2) + 1) • (2 • innerSL ℝ w)

lemma Lam_eq (w : R2) : Lam w = ‖w‖ * (2 * (‖w‖ * Real.log ‖w‖)) := by
  rw [Lam, Real.log_pow]; push_cast; ring

lemma norm_Lam' (w : R2) : ‖Lam' w‖ = 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖| := by
  rw [Lam', two_nsmul, ← two_smul ℝ, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two, Real.log_pow]
  rw [show |(↑(2:ℕ) * Real.log ‖w‖ + 1)| * (2 * ‖w‖) = 2 * (|(↑(2:ℕ) * Real.log ‖w‖ + 1)| * ‖w‖)
    by ring, ← abs_of_nonneg (norm_nonneg w), ← abs_mul, abs_of_nonneg (norm_nonneg w)]
  push_cast; ring_nf

lemma tendsto_mul_log_norm :
    Tendsto (fun w : R2 => ‖w‖ * Real.log ‖w‖) (𝓝 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.comp continuous_norm).tendsto (0 : R2)
  simpa [Function.comp_def] using h

lemma Lam_hasFDerivAt (w : R2) : HasFDerivAt Lam (Lam' w) w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, sub_zero]
    have hL0 : Lam 0 = 0 := by simp [Lam]
    rw [hL0]
    simp only [sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have := tendsto_mul_log_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c / 2))
    filter_upwards [this] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    simp only [ContinuousLinearMap.zero_apply, sub_zero]
    rw [Lam_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg h), abs_mul, abs_two]
    nlinarith [norm_nonneg h]
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    have := (Real.hasDerivAt_mul_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    exact this

lemma Lam'_continuous : Continuous Lam' := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun w => (norm_Lam' w).le) ?_
    have : Tendsto (fun w : R2 => 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖|) (𝓝 0) (𝓝 (2 * |2 * 0 + ‖(0:R2)‖|)) :=
      ((tendsto_mul_log_norm.const_mul 2).add (continuous_norm.tendsto 0)).abs.const_mul 2
    simpa using this
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    unfold Lam'
    refine ContinuousAt.smul (f := fun w : R2 => Real.log (‖w‖ ^ 2) + 1) ?_ ((innerSL ℝ (E := R2)).continuous.const_smul (2:ℕ)).continuousAt
    exact ((Real.continuousAt_log hN).comp (f := fun w : R2 => ‖w‖ ^ 2) (by fun_prop)).add continuousAt_const

lemma Lam_contDiff : ContDiff ℝ 1 Lam :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨Lam', Lam'_continuous, Lam_hasFDerivAt⟩


lemma two_innerSL_norm (w : R2) : ‖2 • innerSL ℝ w‖ = 2 * ‖w‖ := by
  rw [two_nsmul, ← two_smul ℝ, norm_smul, Real.norm_two, innerSL_apply_norm]

lemma Lam'_hasFDerivAt (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt Lam' D w ∧
      ‖D‖ ≤ 2 * |Real.log (‖w‖ ^ 2) + 1| + 4 := by
  have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := (Real.hasDerivAt_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hc : HasFDerivAt (fun z : R2 => Real.log (‖z‖ ^ 2) + 1)
      ((‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ w)) w := h1.add_const 1
  have hT : HasFDerivAt (fun z : R2 => 2 • innerSL ℝ z) (2 • innerSL ℝ (E := R2)) w :=
    (innerSL ℝ (E := R2)).hasFDerivAt.const_smul 2
  have hD := hc.smul hT
  refine ⟨_, hD, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, ContinuousLinearMap.coe_smul', Pi.smul_apply]
  have h1 := abs_real_inner_le_norm u v
  have h2 := abs_real_inner_le_norm w u
  have h3 := abs_real_inner_le_norm w v
  have hNpos : 0 < ‖w‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  calc _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * |inner ℝ u v|) +
        (‖w‖ ^ 2)⁻¹ * (2 * |inner ℝ w u|) * (2 * |inner ℝ w v|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos), abs_two]
        have e : ((innerSL ℝ) u) v = inner ℝ u v := rfl
        rw [e, abs_mul (2:ℝ) (inner ℝ w v), abs_two]
    _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * (‖u‖ * ‖v‖)) +
        (‖w‖ ^ 2)⁻¹ * (2 * (‖w‖ * ‖u‖)) * (2 * (‖w‖ * ‖v‖)) := by gcongr
    _ = (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖ := by
        field_simp
        ring

/-- second derivative of `Q * Lam` away from the origin -/
lemma QLam_second (Q : R2 → ℝ) (hQ : ContDiff ℝ 2 Q) (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ (fun z => Q z * Lam z)) D w ∧
      ‖D‖ ≤ |Q w| * (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) +
        2 * ‖fderiv ℝ Q w‖ * ‖Lam' w‖ + |Lam w| * ‖fderiv ℝ (fderiv ℝ Q) w‖ := by
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hQ1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  have hQ1d : Differentiable ℝ (fderiv ℝ Q) := hQ1.differentiable (by norm_num)
  have hfd : fderiv ℝ (fun z => Q z * Lam z) = fun z => Q z • Lam' z + Lam z • fderiv ℝ Q z := by
    funext z
    exact ((hQd z).hasFDerivAt.mul (Lam_hasFDerivAt z)).fderiv
  obtain ⟨DL, hDL, hDLb⟩ := Lam'_hasFDerivAt w hw
  rw [hfd]
  have hD := ((hQd w).hasFDerivAt.smul hDL).add ((Lam_hasFDerivAt w).smul (hQ1d w).hasFDerivAt)
  refine ⟨_, hD, ?_⟩
  have hb := hDLb
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have a1 := DL.le_opNorm₂ u v
  have a2 := (fderiv ℝ Q w).le_opNorm u
  have a3 := (Lam' w).le_opNorm v
  have a4 := (fderiv ℝ (fderiv ℝ Q) w).le_opNorm₂ u v
  have a5 := (Lam' w).le_opNorm u
  have a6 := (fderiv ℝ Q w).le_opNorm v
  rw [Real.norm_eq_abs] at *
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hQ0 := abs_nonneg (Q w)
  have hL0 := abs_nonneg (Lam w)
  have hn1 := norm_nonneg (fderiv ℝ Q w)
  have hn2 := norm_nonneg (Lam' w)
  have hn3 := norm_nonneg (fderiv ℝ (fderiv ℝ Q) w)
  have hn4 := norm_nonneg DL
  calc _ ≤ |Q w| * |DL u v| + |fderiv ℝ Q w u| * |Lam' w v| +
        (|Lam w| * |fderiv ℝ (fderiv ℝ Q) w u v| + |Lam' w u| * |fderiv ℝ Q w v|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
          ((abs_add_le _ _).trans ?_)) <;> rw [abs_mul, abs_mul]
    _ ≤ |Q w| * ((2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖) +
        (‖fderiv ℝ Q w‖ * ‖u‖) * (‖Lam' w‖ * ‖v‖) +
        (|Lam w| * (‖fderiv ℝ (fderiv ℝ Q) w‖ * ‖u‖ * ‖v‖) +
          (‖Lam' w‖ * ‖u‖) * (‖fderiv ℝ Q w‖ * ‖v‖)) := by
        gcongr
        exact a1.trans (by gcongr)
    _ = _ := by ring


lemma integrableOn_norm_sub_inv (y : R2) :
    IntegrableOn (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) (ball y 1) := by
  have hg : IntegrableOn (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
      (by simp [finrank_euclideanSpace]) (by simp [finrank_euclideanSpace])
      (Eventually.of_forall fun w => ?_) ?_
    · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have h1 := ((integrable_indicator_iff measurableSet_ball).mpr hg).comp_sub_right y
  rw [← integrable_indicator_iff measurableSet_ball]
  have e : (ball y 1).indicator (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) =
      fun t => (ball 0 1).indicator (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (t - y) := by
    funext x
    simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero]
  rw [e]; exact h1

lemma memLp_log_bound (y : R2) (f : R2 → ℂ) (K : ℝ) (p : ENNReal) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict (ball y 1)))
    (hb : ∀ x ∈ ball y 1, x ≠ y → ‖f x‖ ≤ K * (1 + |Real.log ‖x - y‖|)) :
    MemLp f p (volume.restrict (ball y 1)) := by
  set P := p.toReal with hPdef
  have hP : 1 ≤ P := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hP0 : 0 < P := by linarith
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp1; simp at hp1
  rw [← integrable_norm_rpow_iff hf hp0 hp]
  set M := (|K| * (1 + P)) ^ P
  refine Integrable.mono' ((integrableOn_norm_sub_inv y).const_mul M)
    (hf.norm.aemeasurable.pow_const P).aestronglyMeasurable ?_
  have hne : ∀ᵐ x ∂(volume.restrict (ball y 1)), x ≠ y := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton y
  filter_upwards [hne, ae_restrict_mem measurableSet_ball] with x hxy hx
  set r := ‖x - y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr1 : r < 1 := by rw [mem_ball, dist_eq_norm] at hx; exact hx
  have hl := Real.abs_log_mul_self_rpow_lt r (1 / P) hr0 hr1.le (by positivity)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _), one_div_one_div] at hl
  have hinv : r ^ (1 / P) * r ^ (-1 / P) = 1 := by
    rw [← Real.rpow_add hr0]; ring_nf; exact Real.rpow_zero r
  have hpos' : 0 < r ^ (-1 / P) := Real.rpow_pos_of_pos hr0 _
  have hlog : |Real.log r| ≤ P * r ^ (-1 / P) := by
    have := mul_lt_mul_of_pos_right hl hpos'
    rw [mul_assoc, hinv, mul_one] at this
    exact this.le
  have hone : 1 ≤ r ^ (-1 / P) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hfx : ‖f x‖ ≤ |K| * (1 + P) * r ^ (-1 / P) := by
    calc ‖f x‖ ≤ K * (1 + |Real.log r|) := hb x hx hxy
      _ ≤ |K| * (1 + |Real.log r|) := by
          gcongr
          exact le_abs_self K
      _ ≤ |K| * (r ^ (-1 / P) + P * r ^ (-1 / P)) := by gcongr
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖f x‖ ^ P ≤ (|K| * (1 + P) * r ^ (-1 / P)) ^ P :=
        Real.rpow_le_rpow (norm_nonneg _) hfx hP0.le
    _ = M * r ^ (-1 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hpos'.le, ← Real.rpow_mul hr0.le]
        congr 2
        field_simp


lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff
lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)

lemma summable_cJ (x : ℝ) : Summable fun m => cJ m * x ^ m := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_one_div, mul_comm (|x| ^ m)]
  exact mul_le_mul_of_nonneg_right (abs_cJ_le m) (by positivity)

noncomputable def dJ (A B : ℝ) (m : ℕ) : ℝ := cJ (m + 1) * (A ^ (m + 1) - B ^ (m + 1))

noncomputable def qJ (A B : ℝ) (t : ℝ) : ℝ := ∑' m, dJ A B m * t ^ m

lemma contDiff_qJ (A B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (qJ A B) := by
  refine contDiff_powerSeries (dJ A B) (fun r hr => ?_)
  have hs := ((Real.summable_pow_div_factorial (|A| * r)).mul_left |A|).add
    ((Real.summable_pow_div_factorial (|B| * r)).mul_left |B|)
  refine hs.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 : |cJ (m + 1)| ≤ 1 / (m.factorial : ℝ) := by
    refine (abs_cJ_le (m + 1)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hf (by exact_mod_cast Nat.factorial_le (by omega))
  have h2 : |A ^ (m + 1) - B ^ (m + 1)| ≤ |A| * |A| ^ m + |B| * |B| ^ m := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, pow_succ', pow_succ']
  calc |dJ A B m| * r ^ m ≤ (1 / (m.factorial : ℝ)) * (|A| * |A| ^ m + |B| * |B| ^ m) * r ^ m := by
        rw [dJ, abs_mul]; gcongr
    _ = _ := by rw [mul_pow, mul_pow]; field_simp

lemma PJ_sub (A B t : ℝ) : PJ (A * t) - PJ (B * t) = t * qJ A B t := by
  unfold PJ qJ
  rw [← (summable_cJ (A * t)).tsum_sub (summable_cJ (B * t))]
  have hs : Summable fun m => cJ m * (A * t) ^ m - cJ m * (B * t) ^ m :=
    (summable_cJ (A * t)).sub (summable_cJ (B * t))
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, sub_self, zero_add]
  congr 1; funext m
  rw [dJ]; ring

noncomputable def bG (k : ℝ) (w : R2) : ℂ := if k = 0 then 0 else bF k w

lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring

lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]

lemma phi_diff_eq (k k1 : ℝ) (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (x y : R2) (hx : x ≠ y) :
    Phi k1 x y - Phi k x y =
      ((-(1 / (4 * Real.pi)) * (qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) * Lam (x - y)) : ℝ) : ℂ) +
        (bG k1 (x - y) - bG k (x - y)) := by
  rw [phi_decomp' k1 hk1 x y hx, phi_decomp' k hk x y hx, aF_eq, aF_eq, phi0_eq]
  have key := PJ_sub (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2)
  have keyC : (PJ (k1 ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) - (PJ (k ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) =
      ((‖x - y‖ ^ 2 * qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) : ℝ) : ℂ) := by
    rw [← key]; push_cast; ring
  unfold Lam
  push_cast
  push_cast at keyC
  linear_combination (-(1 / (4 * (Real.pi : ℂ))) * (Real.log (‖x - y‖ ^ 2) : ℂ)) * keyC


noncomputable def Pser (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, c m * s ^ m

def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun m => |c m| * r ^ m

def Dco (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def Sh (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c m

lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [_root_.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [_root_.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

/-- Bessel ODE for `P_J`: `(s P_J')' = -P_J`. -/
lemma coeff_J (m : ℕ) : Dco (Sh (Dco cJ)) m = -cJ m := by
  simp only [Dco, Sh, cJ]
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [hfs, pow_succ]
  field_simp

/-- the `Y₀` series part: `(s Q')' + Q = -P_J'` with `Q = Sh cS` -/
lemma coeff_S (m : ℕ) : Dco (Sh (Dco (Sh cS))) m = -(Sh cS m) - Dco cJ m := by
  cases m with
  | zero =>
    simp [Dco, Sh, cS, cJ, harmonic]
  | succ n =>
    simp only [Dco, Sh, cS, cJ]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have hH : (harmonic (n + 1 + 1) : ℝ) = harmonic (n + 1) + 1 / ((n : ℝ) + 2) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH, hf1]
    push_cast
    field_simp
    ring


/-- `Δ (G ∘ |· - z|²) = 4 (t G'(t))'` at `t = |x - z|²`. -/
lemma lap_radial (G G1 : ℝ → ℝ) (z x : R2) (d : ℝ)
    (hG : ∀ᶠ t in 𝓝 (‖x - z‖ ^ 2), HasDerivAt G (G1 t) t)
    (hG1 : DifferentiableAt ℝ G1 (‖x - z‖ ^ 2))
    (hd : HasDerivAt (fun t => t * G1 t) d (‖x - z‖ ^ 2)) :
    Laplacian.laplacian (fun y : R2 => G (‖y - z‖ ^ 2)) x = 4 * d := by
  set N : R2 → ℝ := fun y => ‖y - z‖ ^ 2 with hNdef
  have hN : ∀ y, HasFDerivAt N (2 • innerSL ℝ (y - z)) y := fun y =>
    (((hasFDerivAt_id y).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  set g2 := deriv G1 (N x)
  have hg2 : HasDerivAt G1 g2 (N x) := hG1.hasDerivAt
  have hd' : d = G1 (N x) + N x * g2 := by
    have := (hasDerivAt_id (N x)).mul hg2
    simp only [id, one_mul] at this
    exact hd.unique this
  set T : R2 → (R2 →L[ℝ] ℝ) := fun y => G1 (N y) • (2 • innerSL ℝ (y - z)) with hT
  have hev : ∀ᶠ y in 𝓝 x, HasDerivAt G (G1 (N y)) (N y) :=
    ((hN x).continuousAt.eventually hG)
  have hfd : fderiv ℝ (fun y => G (N y)) =ᶠ[𝓝 x] T := by
    filter_upwards [hev] with y hy
    exact (hy.comp_hasFDerivAt y (hN y)).fderiv
  have hc : HasFDerivAt (fun y => G1 (N y)) (g2 • (2 • innerSL ℝ (x - z))) x :=
    hg2.comp_hasFDerivAt x (hN x)
  have hlin := (((innerSL ℝ (E := R2)).hasFDerivAt (x := x - z)).comp x
    ((hasFDerivAt_id x).sub_const z)).const_smul 2
  have hTd := hc.smul hlin
  have hTd' : HasFDerivAt T (G1 (N x) • (2 • (innerSL ℝ (E := R2)).comp (ContinuousLinearMap.id ℝ R2)) +
      (g2 • (2 • innerSL ℝ (x - z))).smulRight (2 • innerSL ℝ (x - z))) x := hTd
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply]
  rw [show (fun y : R2 => G (‖y - z‖ ^ 2)) = fun y => G (N y) from rfl, hfd.fderiv_eq, hTd'.fderiv]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply]
  have hNx : N x = (x - z) 0 ^ 2 + (x - z) 1 ^ 2 := by
    simp only [hNdef, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] 
  rw [hd', hNx]
  simp only [PiLp.sub_apply]
  ring


noncomputable def PJ1 : ℝ → ℝ := Pser (Dco cJ)
noncomputable def Qs : ℝ → ℝ := Pser (Sh cS)
noncomputable def Q1 : ℝ → ℝ := Pser (Dco (Sh cS))

lemma Pser_neg (c : ℕ → ℝ) (s : ℝ) : Pser (fun m => -c m) s = -Pser c s := by
  unfold Pser; rw [← tsum_neg]; congr 1; funext m; ring

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_PJ1 (s : ℝ) : HasDerivAt PJ1 (Pser (Dco (Dco cJ)) s) s :=
  hasDerivAt_Pser entire_cJ.dco s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s
lemma hasDerivAt_Q1 (s : ℝ) : HasDerivAt Q1 (Pser (Dco (Dco (Sh cS))) s) s :=
  hasDerivAt_Pser entire_cS.sh.dco s

lemma thetaJ (s : ℝ) : HasDerivAt (fun s => s * PJ1 s) (-PJ s) s := by
  have e : (fun s => s * PJ1 s) = Pser (Sh (Dco cJ)) := funext fun s => mul_Pser entire_cJ.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cJ.dco.sh s
  have e2 : Pser (Dco (Sh (Dco cJ))) s = -PJ s := by
    rw [show Dco (Sh (Dco cJ)) = fun m => -cJ m from funext coeff_J, Pser_neg]; rfl
  rwa [e2] at h

lemma thetaQ (s : ℝ) : HasDerivAt (fun s => s * Q1 s) (-Qs s - PJ1 s) s := by
  have e : (fun s => s * Q1 s) = Pser (Sh (Dco (Sh cS))) :=
    funext fun s => mul_Pser entire_cS.sh.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cS.sh.dco.sh s
  have e2 : Pser (Dco (Sh (Dco (Sh cS)))) s = -Qs s - PJ1 s := by
    rw [show Dco (Sh (Dco (Sh cS))) = fun m => -(Sh cS m) - Dco cJ m from funext coeff_S]
    unfold Pser Qs PJ1 Pser
    rw [← tsum_neg, ← (entire_cS.sh.summable s).neg.tsum_sub (entire_cJ.dco.summable s)]
    congr 1; funext m; ring
  rwa [e2] at h

lemma Qs_eq (s : ℝ) : s * PS s = Qs s := mul_Pser entire_cS s

lemma diff_PJ1 : Differentiable ℝ PJ1 := fun s => (hasDerivAt_PJ1 s).differentiableAt
lemma diff_Q1 : Differentiable ℝ Q1 := fun s => (hasDerivAt_Q1 s).differentiableAt

/-- the real radial profiles -/
noncomputable def ell (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log t
noncomputable def ell1 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * t⁻¹
noncomputable def Jt (A t : ℝ) : ℝ := PJ (A * t)
noncomputable def J1t (A t : ℝ) : ℝ := A * PJ1 (A * t)
noncomputable def Rt (A t : ℝ) : ℝ := Jt A t * ell t + -(1 / (2 * Real.pi)) * Qs (A * t)
noncomputable def R1t (A t : ℝ) : ℝ :=
  J1t A t * ell t + Jt A t * ell1 t + -(1 / (2 * Real.pi)) * (A * Q1 (A * t))

lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

lemma ode_Jt (A t : ℝ) : HasDerivAt (fun t => t * J1t A t) (-A * Jt A t) t := by
  have h := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have e : (fun t => t * J1t A t) = (fun s => s * PJ1 s) ∘ fun t => A * id t := by
    funext t; simp [J1t]; ring
  rw [e]; exact h.congr_deriv (by simp only [Jt]; ring)

lemma ode_Rt (A t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * R1t A t) (-A * Rt A t) t := by
  set F : ℝ → ℝ := fun t => ((A * t) * PJ1 (A * t)) * ell t + Jt A t * (-(1 / (4 * Real.pi))) +
    -(1 / (2 * Real.pi)) * ((A * t) * Q1 (A * t))
  have hev : F =ᶠ[𝓝 t] fun t => t * R1t A t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp only [F, R1t, J1t, ell1]
    field_simp
  have hθJ := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hθQ := (thetaQ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hF : HasDerivAt F ((-PJ (A * t) * (A * 1)) * ell t + ((A * t) * PJ1 (A * t)) * ell1 t +
      J1t A t * (-(1 / (4 * Real.pi))) +
      -(1 / (2 * Real.pi)) * ((-Qs (A * t) - PJ1 (A * t)) * (A * 1))) t := by
    have := ((hθJ.mul (hasDerivAt_ell t ht.ne')).add
      ((hasDerivAt_Jt A t).mul_const (-(1 / (4 * Real.pi))))).add
      (hθQ.const_mul (-(1 / (2 * Real.pi))))
    simp only [Function.comp_def, id] at this
    exact this
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Rt, Jt, J1t, ell, ell1]
  field_simp
  ring

lemma ode_ell (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * ell1 t) 0 t := by
  refine (hasDerivAt_const t (-(1 / (4 * Real.pi)))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [ell1]; field_simp

lemma contDiff_Qs {n : WithTop ℕ∞} : ContDiff ℝ n Qs := by
  have : Qs = fun s => s * PS s := funext fun s => (Qs_eq s).symm
  rw [this]; exact contDiff_id.mul contDiff_PS


lemma contDiffAt_radial (G : ℝ → ℝ) (z x : R2) (hG : ContDiffAt ℝ 2 G (‖x - z‖ ^ 2)) :
    ContDiffAt ℝ 2 (fun y : R2 => G (‖y - z‖ ^ 2)) x :=
  hG.comp x ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt

lemma lap_ofReal (u : R2 → ℝ) (x : R2) (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian (fun y => ((u y : ℝ) : ℂ)) x = ((Laplacian.laplacian u x : ℝ) : ℂ) := by
  have := hu.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  simpa [Function.comp_def] using this

theorem phh (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    IsHelmholtzOn {x | x ≠ z} k (fun x => Phi k x z) := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  set T := ‖x - z‖ ^ 2 with hT
  have hTpos : 0 < T := by positivity
  have hlogc : ContDiffAt ℝ 2 ell T :=
    contDiffAt_const.mul (Real.contDiffAt_log.mpr hTpos.ne')
  have hell_ev : ∀ᶠ t in 𝓝 T, HasDerivAt ell (ell1 t) t := by
    filter_upwards [lt_mem_nhds hTpos] with t ht
    exact hasDerivAt_ell t ht.ne'
  have hell1d : DifferentiableAt ℝ ell1 T :=
    (differentiableAt_const _).mul (differentiableAt_inv hTpos.ne')
  rcases hk.lt_or_eq with hk | hk
  · -- `k > 0`
    set A : ℝ := k ^ 2 / 4
    set β : ℂ := Complex.I / 4 -
      (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
    have hloc : (fun y => Phi k y z) =ᶠ[𝓝 x]
        fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
      simp only [bF, Rt, Jt, ell, β, A]
      have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
      rw [htq, ← Qs_eq]
      push_cast
      ring
    rw [(laplacian_congr_nhds hloc).eq_of_nhds, show (fun x => Phi k x z) x = _ from hloc.eq_of_nhds]
    have hJc : ContDiffAt ℝ 2 (Jt A) T :=
      (contDiff_PJ.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hRc : ContDiffAt ℝ 2 (Rt A) T :=
      (hJc.mul hlogc).add (contDiffAt_const.mul
        (contDiff_Qs.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    have h1 := contDiffAt_radial (Rt A) z x hRc
    have h2 := contDiffAt_radial (Jt A) z x hJc
    have hc1 : ContDiffAt ℝ 2 (fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x h1
    have hc2 : ContDiffAt ℝ 2 (fun y => ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x h2
    have hadd := hc1.laplacian_add (hc2.const_smul β)
    simp only [Pi.add_def, smul_eq_mul] at hadd
    rw [hadd]
    have hsm := laplacian_smul (f := fun y => ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) β hc2
    simp only [Pi.smul_def, smul_eq_mul] at hsm
    rw [hsm, lap_ofReal _ x h1, lap_ofReal _ x h2]
    have hR := lap_radial (Rt A) (R1t A) z x (-A * Rt A T)
      (by filter_upwards [lt_mem_nhds hTpos] with t ht; exact hasDerivAt_Rt A t ht.ne')
      (by
        have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) T :=
          (differentiableAt_const A).mul differentiableAt_id
        have hP := (diff_PJ1 (A * T)).comp T hlin
        have hQ := (diff_Q1 (A * T)).comp T hlin
        have hl := (hasDerivAt_ell T hTpos.ne').differentiableAt
        have hJd := (hasDerivAt_Jt A T).differentiableAt
        exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hell1d)).add
          ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ)))
      (ode_Rt A T hTpos)
    have hJ := lap_radial (Jt A) (J1t A) z x (-A * Jt A T)
      (Eventually.of_forall fun t => hasDerivAt_Jt A t)
      ((differentiableAt_const A).mul ((diff_PJ1 (A * T)).comp T
        ((differentiableAt_const A).mul differentiableAt_id)))
      (ode_Jt A T)
    rw [hR, hJ]
    simp only [A]
    push_cast
    ring
  · -- `k = 0`
    subst hk
    have hloc : (fun y => Phi 0 y z) = fun y => ((ell (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
      funext y; rw [phi0_eq]; rfl
    rw [hloc, lap_ofReal _ x (contDiffAt_radial ell z x hlogc),
      lap_radial ell ell1 z x 0 hell_ev hell1d (ode_ell T hTpos)]
    simp


lemma energy_bound (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A) (t0 : ℝ) (ht0 : 0 < t0)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t) (hG1 : ∀ t, 0 < t → DifferentiableAt ℝ G1 t)
    (hode : ∀ t, 0 < t → HasDerivAt (fun t => t * G1 t) (-A * G t) t) :
    ∃ M, ∀ t, t0 ≤ t → |G t| ≤ M ∧ |G1 t| * Real.sqrt t ≤ M := by
  set E : ℝ → ℝ := fun t => A * G t ^ 2 + t * G1 t ^ 2 with hE
  have hEd : ∀ t, 0 < t → HasDerivAt E (-(G1 t) ^ 2) t := by
    intro t ht
    have hg2 := (hG1 t ht).hasDerivAt
    have hrel : -A * G t = G1 t + t * deriv G1 t := by
      have := (hasDerivAt_id t).mul hg2
      simp only [id, one_mul] at this
      exact (hode t ht).unique this
    have h := (((hG t ht).pow 2).const_mul A).add ((hasDerivAt_id t).mul (hg2.pow 2))
    refine h.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    linear_combination (-2 * G1 t) * hrel
  have hanti : AntitoneOn E (Set.Ici t0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t0) ?_ ?_ ?_
    · exact fun t ht => (hEd t (lt_of_lt_of_le ht0 ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hEd t (lt_trans ht0 ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hEd t (lt_trans ht0 ht)).deriv]
      nlinarith [sq_nonneg (G1 t)]
  refine ⟨Real.sqrt (E t0 / A) + Real.sqrt (E t0), fun t ht => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le ht0 ht
  have hEt : E t ≤ E t0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h1 : A * G t ^ 2 ≤ E t0 := by
    have : 0 ≤ t * G1 t ^ 2 := by positivity
    simp only [hE] at hEt ⊢; linarith
  have h2 : t * G1 t ^ 2 ≤ E t0 := by
    have : 0 ≤ A * G t ^ 2 := by positivity
    simp only [hE] at hEt ⊢; linarith
  constructor
  · have : |G t| ≤ Real.sqrt (E t0 / A) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hA]; linarith)
    linarith [Real.sqrt_nonneg (E t0)]
  · have : |G1 t| * Real.sqrt t ≤ Real.sqrt (E t0) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [Real.sqrt_nonneg (E t0 / A)]

lemma R1t_diff (A t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (R1t A) t := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) t :=
    (differentiableAt_const A).mul differentiableAt_id
  have hP := (diff_PJ1 (A * t)).comp t hlin
  have hQ := (diff_Q1 (A * t)).comp t hlin
  have hl := (hasDerivAt_ell t ht.ne').differentiableAt
  have hJd := (hasDerivAt_Jt A t).differentiableAt
  have hl1 : DifferentiableAt ℝ ell1 t := (differentiableAt_const _).mul (differentiableAt_inv ht.ne')
  exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hl1)).add
    ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ))

lemma J1t_diff (A t : ℝ) : DifferentiableAt ℝ (J1t A) t :=
  (differentiableAt_const A).mul ((diff_PJ1 (A * t)).comp t
    ((differentiableAt_const A).mul differentiableAt_id))

theorem pba (k : ℝ) (hk : 0 < k) (z : R2) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ x : R2, d ≤ ‖x - z‖ →
      ‖Phi k x z‖ ≤ C ∧ ‖fderiv ℝ (fun x' => Phi k x' z) x‖ ≤ C := by
  set A : ℝ := k ^ 2 / 4
  have hA : 0 < A := by positivity
  set β : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  obtain ⟨MR, hMR⟩ := energy_bound (Rt A) (R1t A) A hA (d ^ 2) (by positivity)
    (fun t ht => hasDerivAt_Rt A t ht.ne') (fun t ht => R1t_diff A t ht) (fun t ht => ode_Rt A t ht)
  obtain ⟨MJ, hMJ⟩ := energy_bound (Jt A) (J1t A) A hA (d ^ 2) (by positivity)
    (fun t _ => hasDerivAt_Jt A t) (fun t _ => J1t_diff A t) (fun t _ => ode_Jt A t)
  have hMR0 : 0 ≤ MR := (abs_nonneg _).trans (hMR (d ^ 2) le_rfl).1
  have hMJ0 : 0 ≤ MJ := (abs_nonneg _).trans (hMJ (d ^ 2) le_rfl).1
  refine ⟨3 * (MR + ‖β‖ * MJ), fun x hx => ?_⟩
  have hxz : x ≠ z := by
    intro h; rw [h, sub_self, norm_zero] at hx; linarith
  set t := ‖x - z‖ ^ 2 with htdef
  have htpos : 0 < t := by have : 0 < ‖x - z‖ := by linarith
                           positivity
  have ht0 : d ^ 2 ≤ t := by rw [htdef]; gcongr
  have hsq : Real.sqrt t = ‖x - z‖ := by rw [htdef, Real.sqrt_sq (norm_nonneg _)]
  have hloc : (fun y => Phi k y z) =ᶠ[𝓝 x]
      fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hxz] with y hy
    rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
    simp only [bF, Rt, Jt, ell, β, A]
    have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
    rw [htq, ← Qs_eq]
    push_cast
    ring
  obtain ⟨hR1, hR2⟩ := hMR t ht0
  obtain ⟨hJ1, hJ2⟩ := hMJ t ht0
  have hβ := norm_nonneg β
  constructor
  · rw [hloc.eq_of_nhds]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left hJ1 hβ
    nlinarith
  · have hN : ∀ y, HasFDerivAt (fun y : R2 => ‖y - z‖ ^ 2) (2 • innerSL ℝ (y - z)) y := fun y =>
      (((hasFDerivAt_id y).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
    have hRx := (hasDerivAt_Rt A t htpos.ne').comp_hasFDerivAt x (hN x)
    have hJx := (hasDerivAt_Jt A t).comp_hasFDerivAt x (hN x)
    have hsum := (Complex.ofRealCLM.hasFDerivAt.comp x hRx).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hJx).const_mul β)
    rw [hloc.fderiv_eq]
    have hsum' : HasFDerivAt (fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (R1t A t • (2 • innerSL ℝ (x - z))) +
          β • Complex.ofRealCLM.comp (J1t A t • (2 • innerSL ℝ (x - z)))) x := hsum
    rw [hsum'.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul,
      innerSL_apply_apply, Nat.cast_ofNat]
    have hin := abs_real_inner_le_norm (x - z) v
    have hv := norm_nonneg v
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_two]
    rw [hsq] at hR2 hJ2
    have e1 : |R1t A t| * (2 * |@inner ℝ R2 _ (x - z) v|) ≤ 2 * MR * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hin (abs_nonneg (R1t A t))
      nlinarith
    have e2 : |J1t A t| * (2 * |@inner ℝ R2 _ (x - z) v|) ≤ 2 * MJ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hin (abs_nonneg (J1t A t))
      nlinarith
    have := mul_le_mul_of_nonneg_left e2 hβ
    rw [show |2 * @inner ℝ R2 _ (x - z) v| = 2 * |@inner ℝ R2 _ (x - z) v| by
      rw [abs_mul, abs_two]]
    nlinarith [mul_nonneg hMR0 hv, mul_nonneg (mul_nonneg hβ hMJ0) hv]


lemma decay_profile (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t)
    (hG1 : ∀ t, 0 < t → HasDerivAt G1 ((-A * G t - G1 t) / t) t) :
    ∃ M, ∀ t, 1 ≤ t → |G t| ≤ M * t ^ (-(1 / 4 : ℝ)) ∧
      |G1 t| * Real.sqrt t ≤ M * t ^ (-(1 / 4 : ℝ)) := by
  set g : ℝ → ℝ := fun r => G (r ^ 2)
  set g1 : ℝ → ℝ := fun r => 2 * r * G1 (r ^ 2)
  have hg : ∀ r, 0 < r → HasDerivAt g (g1 r) r := by
    intro r hr
    have := (hG (r ^ 2) (by positivity)).comp r (hasDerivAt_pow 2 r)
    refine this.congr_deriv ?_
    simp only [g1, Nat.cast_ofNat, pow_one]; ring
  have hg1 : ∀ r, 0 < r → HasDerivAt g1 (-(g1 r) / r - 4 * A * g r) r := by
    intro r hr
    have h1 := (hG1 (r ^ 2) (by positivity)).comp r (hasDerivAt_pow 2 r)
    have h2 := ((hasDerivAt_id r).const_mul 2).mul h1
    refine h2.congr_deriv ?_
    simp only [g1, g, id, Nat.cast_ofNat, pow_one, Function.comp_def]
    field_simp
    ring
  set u : ℝ → ℝ := fun r => Real.sqrt r * g r
  set u1 : ℝ → ℝ := fun r => g r / (2 * Real.sqrt r) + Real.sqrt r * g1 r
  have hsq : ∀ r, 0 < r → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := fun r hr => by
    simpa using Real.hasDerivAt_sqrt hr.ne'
  have hu : ∀ r, 0 < r → HasDerivAt u (u1 r) r := by
    intro r hr
    have := (hsq r hr).mul (hg r hr)
    refine this.congr_deriv ?_
    simp only [u1]; ring
  have hu1 : ∀ r, 0 < r → HasDerivAt u1 (-(4 * A + 1 / (4 * r ^ 2)) * u r) r := by
    intro r hr
    have hs := Real.sqrt_pos.mpr hr
    have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have h1 := (hg r hr).div ((hsq r hr).const_mul 2) (by positivity)
    have h2 := (hsq r hr).mul (hg1 r hr)
    refine (h1.add h2).congr_deriv ?_
    simp only [u, u1]
    field_simp
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    have h4 : Real.sqrt r ^ 4 = r ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]
    rw [h4, h2]
    ring
  set E : ℝ → ℝ := fun r => u1 r ^ 2 + (4 * A + 1 / (4 * r ^ 2)) * u r ^ 2
  have hE : ∀ r, 0 < r → HasDerivAt E (-(u r ^ 2) / (2 * r ^ 3)) r := by
    intro r hr
    have hc : HasDerivAt (fun r : ℝ => 4 * A + 1 / (4 * r ^ 2)) (-(1 / (2 * r ^ 3))) r := by
      have := ((hasDerivAt_pow 2 r).const_mul 4).inv (by positivity)
      have h := this.const_add (4 * A)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
      · field_simp; ring
      · filter_upwards with s; simp [one_div]
    have := ((hu1 r hr).pow 2).add (hc.mul ((hu r hr).pow 2))
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  have hanti : AntitoneOn E (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact fun r hr => (hE r (lt_of_lt_of_le one_pos hr)).continuousAt.continuousWithinAt
    · intro r hr; rw [interior_Ici] at hr
      exact (hE r (lt_trans one_pos hr)).differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Ici] at hr
      have hr0 : 0 < r := lt_trans one_pos hr
      rw [(hE r hr0).deriv]
      have : 0 ≤ u r ^ 2 / (2 * r ^ 3) := by positivity
      rw [neg_div]; linarith
  set E1 := E 1
  have hE1 : 0 ≤ E1 := by simp only [E1, E]; positivity
  set Mu := Real.sqrt (E1 / (4 * A))
  refine ⟨Mu + (Real.sqrt E1 + Mu / 2) / 2, fun t ht => ?_⟩
  set r := Real.sqrt t with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef, Real.one_le_sqrt]; exact ht
  have hr0 : 0 < r := by linarith
  have hrr : r * r = t := Real.mul_self_sqrt (by linarith)
  have hEr : E r ≤ E1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr1) hr1
  have hb1 : 4 * A * u r ^ 2 ≤ E1 := by
    have : 0 ≤ u1 r ^ 2 + 1 / (4 * r ^ 2) * u r ^ 2 := by positivity
    simp only [E] at hEr; nlinarith
  have hb2 : u1 r ^ 2 ≤ E1 := by
    have : 0 ≤ (4 * A + 1 / (4 * r ^ 2)) * u r ^ 2 := by positivity
    simp only [E] at hEr; linarith
  have hu_b : |u r| ≤ Mu := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hu1_b : |u1 r| ≤ Real.sqrt E1 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb2
  have hsr : Real.sqrt r = t ^ (1 / 4 : ℝ) := by
    rw [hrdef, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
  have hsrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have htm : t ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt r := by
    rw [Real.rpow_neg (by linarith), hsr]; exact (one_div _).symm
  have hgt : G t = g r := by simp only [g]; rw [hrdef, Real.sq_sqrt (by linarith)]
  have hg1t : G1 t * Real.sqrt t = g1 r / 2 := by
    simp only [g1]; rw [hrdef, Real.sq_sqrt (by linarith)]; ring
  have hgr : |g r| ≤ Mu / Real.sqrt r := by
    rw [le_div_iff₀ hsrp]
    have : |u r| = Real.sqrt r * |g r| := by
      simp only [u]; rw [abs_mul, abs_of_pos hsrp]
    linarith
  have hMu : 0 ≤ Mu := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; exact hr1
  rw [htm, hgt]
  constructor
  · calc |g r| ≤ Mu / Real.sqrt r := hgr
      _ ≤ (Mu + (Real.sqrt E1 + Mu / 2) / 2) * (1 / Real.sqrt r) := by
          rw [div_eq_mul_one_div]
          gcongr
          have : 0 ≤ (Real.sqrt E1 + Mu / 2) / 2 := by positivity
          linarith
  · rw [show |G1 t| * Real.sqrt t = |G1 t * Real.sqrt t| by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)], hg1t]
    have hu1e : g1 r = (u1 r - g r / (2 * Real.sqrt r)) / Real.sqrt r := by
      simp only [u1]; field_simp; ring
    have h2 : |g r / (2 * Real.sqrt r)| ≤ Mu / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt r), div_le_div_iff₀
        (by positivity) (by norm_num)]
      have := hgr; rw [le_div_iff₀ hsrp] at this
      nlinarith [mul_le_mul_of_nonneg_left hs1 (abs_nonneg (g r)), mul_le_mul_of_nonneg_left hs1 hMu]
    rw [hu1e, abs_div, abs_div, abs_of_pos hsrp, abs_two]
    have h3 : |u1 r - g r / (2 * Real.sqrt r)| ≤ Real.sqrt E1 + Mu / 2 :=
      (abs_sub _ _).trans (add_le_add hu1_b h2)
    calc |u1 r - g r / (2 * Real.sqrt r)| / Real.sqrt r / 2 ≤
        (Real.sqrt E1 + Mu / 2) / Real.sqrt r / 2 := by gcongr
      _ ≤ (Mu + (Real.sqrt E1 + Mu / 2) / 2) * (1 / Real.sqrt r) := by
          rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) hsrp]
          nlinarith [Real.sqrt_nonneg E1]


noncomputable def Qp (k : ℝ) (t : ℝ) : ℂ :=
  (Rt (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (Jt (k ^ 2 / 4) t : ℂ)

noncomputable def Qp1 (k : ℝ) (t : ℝ) : ℂ :=
  (R1t (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (J1t (k ^ 2 / 4) t : ℂ)

lemma phi_eq_Qp (k : ℝ) (hk : 0 < k) (y z : R2) (hy : y ≠ z) :
    Phi k y z = Qp k (‖y - z‖ ^ 2) := by
  rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
  simp only [Qp, bF, Rt, Jt, ell]
  have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
  rw [htq, ← Qs_eq]
  push_cast
  ring

lemma hasDerivAt_Qp (k t : ℝ) (ht : t ≠ 0) : HasDerivAt (Qp k) (Qp1 k t) t := by
  have h := ((hasDerivAt_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((hasDerivAt_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)))
  exact h


/-- the kernel of the radiation condition, explicitly -/
lemma dPhi_dy2_eq (k : ℝ) (hk : 0 < k) (x : R2) (h t : ℝ) (hx : x 1 < h) :
    dPhi_dy2 k x (pt t h) = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + (x 1 - h) ^ 2) := by
  unfold dPhi_dy2
  have hpt0 : (pt t h) 0 = t := by simp [pt]
  have hpt1 : (pt t h) 1 = h := by simp [pt]
  rw [hpt0, hpt1]
  set ρ : ℝ → ℝ := fun s => (x 0 - t) ^ 2 + (x 1 - s) ^ 2
  have hρ : ∀ s, ‖x - pt t s‖ ^ 2 = ρ s := fun s => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [pt, ρ, sq_abs]
  have hρpos : 0 < ρ h := by simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx)]
  have hne : ∀ s, x 1 < s → x ≠ pt t s := fun s hs heq => by
    have := congrArg (fun y : R2 => y 1) heq
    simp [pt] at this; linarith
  have hev : (fun s => Phi k x (pt t s)) =ᶠ[𝓝 h] fun s => Qp k (ρ s) := by
    filter_upwards [lt_mem_nhds hx] with s hs
    rw [phi_eq_Qp k hk x (pt t s) (hne s hs), hρ]
  rw [hev.deriv_eq]
  have hρd : HasDerivAt ρ (2 * (h - x 1)) h := by
    have := ((hasDerivAt_const h (x 1)).sub (hasDerivAt_id h)).pow 2 |>.const_add ((x 0 - t) ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hc := (hasDerivAt_Qp k (ρ h) hρpos.ne').scomp h hρd
  have e : (fun s => Qp k (ρ s)) = Qp k ∘ ρ := rfl
  rw [e, hc.deriv, Complex.real_smul]
  push_cast
  ring

lemma Qp1_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ‖Qp1 k ρ‖ ≤ C * ρ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  refine ⟨C0 / 2, fun ρ hρ => ?_⟩
  set r := Real.sqrt ρ with hrdef
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hρ
  have hr0 : 0 < r := by linarith
  have hrr : r ^ 2 = ρ := Real.sq_sqrt (by linarith)
  set y : R2 := EuclideanSpace.single 0 r
  have hy : ‖y - 0‖ = r := by
    rw [sub_zero, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hr0]
  have hy0 : y ≠ 0 := fun h => by rw [h, sub_zero, norm_zero] at hy; linarith
  obtain ⟨-, hgrad⟩ := hC0 0 y (by rw [hy]; exact hr1)
  rw [hy] at hgrad
  -- the derivative in the radial direction
  have hloc : (fun y' => Phi k y' 0) =ᶠ[𝓝 y] fun y' => Qp k (‖y' - 0‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
    exact phi_eq_Qp k hk w 0 hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - 0‖ ^ 2) (2 • innerSL ℝ (y - 0)) y :=
    (((hasFDerivAt_id y).sub_const 0).norm_sq).congr_fderiv (by ext v; simp)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖y - 0‖ ^ 2)) ((fun y' : R2 => ‖y' - 0‖ ^ 2) y) :=
    hasDerivAt_Qp k _ (by rw [hy]; positivity)
  have hF := hPx.hasFDerivAt.comp y hN
  have hF' : HasFDerivAt (fun y' => Qp k (‖y' - 0‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖y - 0‖ ^ 2))).comp
        (2 • innerSL ℝ (y - 0))) y := hF
  set u : R2 := r⁻¹ • (y - 0)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, hy, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]; field_simp
  have hval : fderiv ℝ (fun y' => Phi k y' 0) y u = ((2 * r : ℝ) : ℂ) * Qp1 k ρ := by
    rw [hloc.fderiv_eq, hF'.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, u]
    rw [hy, hrr]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hy, nsmul_eq_mul]
    rw [Complex.real_smul]
    congr 1
    push_cast
    field_simp
  have hle : ‖fderiv ℝ (fun y' => Phi k y' 0) y u‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hu, mul_one]; exact hgrad
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have hr32 : r ^ (-(1 / 2 : ℝ)) / (2 * r) = ρ ^ (-(3 / 4 : ℝ)) / 2 := by
    rw [hrdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    have hρ0 : 0 < ρ := by linarith
    rw [show (1 / 2 : ℝ) * -(1 / 2) = -(3 / 4) + 1 / 2 by norm_num, Real.rpow_add hρ0]
    have : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
    field_simp
  have : ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := this
    _ = C0 * (r ^ (-(1 / 2 : ℝ)) / (2 * r)) := by ring
    _ = C0 / 2 * ρ ^ (-(3 / 4 : ℝ)) := by rw [hr32]; ring

theorem hki (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, MeasureTheory.Integrable (fun t : ℝ => dPhi_dy2 k x (pt t h) * v (pt t h)) := by
  intro x hx
  have hx1 : x 1 < h := hx
  obtain ⟨Cv, hCv⟩ := hdec
  obtain ⟨CQ, hCQ⟩ := Qp1_bound k hk
  set ρ : ℝ → ℝ := fun t => (x 0 - t) ^ 2 + (x 1 - h) ^ 2 with hρdef
  have hρpos : ∀ t, 0 < ρ t := fun t => by
    simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx1)]
  set F : ℝ → ℂ := fun t => dPhi_dy2 k x (pt t h) * v (pt t h)
  have hFe : ∀ t, F t = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k (ρ t) * v (pt t h) := fun t => by
    simp only [F]; rw [dPhi_dy2_eq k hk x h t hx1]
  -- continuity
  have hQc : ContinuousOn (Qp1 k) (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    have h1 := (R1t_diff (k ^ 2 / 4) t ht0).continuousAt
    have h2 := (J1t_diff (k ^ 2 / 4) t).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp h1).add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))
  have hptc : Continuous fun t : ℝ => pt t h := by
    unfold pt; fun_prop
  have hvc : Continuous fun t : ℝ => v (pt t h) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hmem : pt t h ∈ {y : R2 | y 1 < z 1} := by simp [pt]; exact hz
    have hca : ContinuousAt v (pt t h) := hv.continuousOn.continuousAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hmem)
    exact hca.comp (f := fun t : ℝ => pt t h) hptc.continuousAt
  have hρc : Continuous ρ := by simp only [ρ]; fun_prop
  have hFc : Continuous F := by
    have : Continuous fun t => 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k (ρ t) * v (pt t h) :=
      ((continuous_const.mul (hQc.comp_continuous hρc hρpos)).mul hvc)
    exact this.congr fun t => (hFe t).symm
  set T : ℝ := 2 * (|x 0| + |z 0| + 1) with hTdef
  have hT2 : 2 ≤ T := by have := abs_nonneg (x 0); have := abs_nonneg (z 0); linarith
  set CQ' := max CQ 0
  set Cv' := max Cv 0
  set K : ℝ := 2 * |h - x 1| * CQ' * Cv'
  have hfar : ∀ t : ℝ, T ≤ |t| → ‖F t‖ ≤ K * 4 / t ^ 2 := by
    intro t ht
    set s := |t| / 2 with hsdef
    have hs1 : 1 ≤ s := by rw [hsdef]; linarith
    have hs0 : 0 < s := by linarith
    have ha0 : |x 0| ≤ s := by rw [hsdef]; linarith [abs_nonneg (z 0)]
    have hb0 : |z 0| ≤ s := by rw [hsdef]; linarith [abs_nonneg (x 0)]
    have hts : |t| = 2 * s := by rw [hsdef]; ring
    -- `ρ t ≥ s²`
    have hρs : s ^ 2 ≤ ρ t := by
      have h1 : s ≤ |x 0 - t| := by
        have := abs_sub_abs_le_abs_sub t (x 0)
        rw [abs_sub_comm] at this; linarith
      simp only [ρ]
      nlinarith [sq_abs (x 0 - t), sq_nonneg (x 1 - h), mul_self_le_mul_self hs0.le h1]
    have hρ1 : 1 ≤ ρ t := le_trans (by nlinarith) hρs
    -- `‖pt t h - z‖ ≥ s`
    have hds : s ≤ ‖pt t h - z‖ := by
      have h1 : |(pt t h - z) 0| ≤ ‖pt t h - z‖ := by
        have := EuclideanSpace.norm_eq (pt t h - z)
        rw [this, Fin.sum_univ_two]
        refine Real.abs_le_sqrt ?_
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ‖(pt t h - z) 1‖]
      have h2 : (pt t h - z) 0 = t - z 0 := by simp [pt]
      rw [h2] at h1
      have := abs_sub_abs_le_abs_sub t (z 0)
      linarith
    have hd1 : 1 ≤ ‖pt t h - z‖ := hs1.trans hds
    obtain ⟨hv1, -, -⟩ := hCv (pt t h) (by simp [pt]) hd1
    have hQ := hCQ (ρ t) hρ1
    -- powers
    have p1 : ρ t ^ (-(3 / 4 : ℝ)) ≤ s ^ (-(3 / 2 : ℝ)) := by
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hρs (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have p2 : ‖pt t h - z‖ ^ (-(1 / 2 : ℝ)) ≤ s ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs0 hds (by norm_num)
    have p3 : s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) = 4 / t ^ 2 := by
      rw [← Real.rpow_add hs0, show -(3 / 2 : ℝ) + -(1 / 2) = -2 by norm_num, Real.rpow_neg hs0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← sq_abs t, hts]
      field_simp; ring
    have hQ' : ‖Qp1 k (ρ t)‖ ≤ CQ' * s ^ (-(3 / 2 : ℝ)) :=
      hQ.trans (mul_le_mul (le_max_left _ _) p1 (by positivity) (le_max_right _ _))
    have hv' : ‖v (pt t h)‖ ≤ Cv' * s ^ (-(1 / 2 : ℝ)) :=
      hv1.trans (mul_le_mul (le_max_left _ _) p2 (by positivity) (le_max_right _ _))
    rw [hFe t, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc 2 * |h - x 1| * ‖Qp1 k (ρ t)‖ * ‖v (pt t h)‖
        ≤ 2 * |h - x 1| * (CQ' * s ^ (-(3 / 2 : ℝ))) * (Cv' * s ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = K * (s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by simp only [K]; ring
      _ = K * 4 / t ^ 2 := by rw [p3]; ring
  -- near bound
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hFc.continuousOn
  set M : ℝ := max (max B 0 * (1 + T ^ 2)) (K * 8)
  have hK0 : 0 ≤ K := by positivity
  have hglob : ∀ t : ℝ, ‖F t‖ ≤ M * (1 + t ^ 2)⁻¹ := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rcases le_or_gt |t| T with h1 | h1
    · have hmem : t ∈ Set.Icc (-T) T := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have := (hB t hmem).trans (le_max_left B 0)
      have hT : 1 + t ^ 2 ≤ 1 + T ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖F t‖ * (1 + t ^ 2) ≤ max B 0 * (1 + T ^ 2) :=
            mul_le_mul this hT hpos.le (le_max_right _ _)
        _ ≤ M := le_max_left _ _
    · have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      have := hfar t h1.le
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      have ht0 : 0 < t ^ 2 := by linarith
      calc ‖F t‖ * (1 + t ^ 2) ≤ K * 4 / t ^ 2 * (1 + t ^ 2) := by gcongr
        _ ≤ K * 8 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ ht0]; nlinarith
        _ ≤ M := le_max_right _ _
  exact (integrable_inv_one_add_sq.const_mul M).mono' hFc.aestronglyMeasurable
    (ae_of_all _ hglob)


lemma phi0_contDiffOn2 (z : R2) :
    ContDiffOn ℝ 2 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 2 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 2 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 2 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 2
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn2 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 2 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 2 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 2 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 2 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn2 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx

theorem dcd (k : ℝ) (hk : 0 ≤ k) (z ν : R2) :
    ContDiffOn ℝ 1 (dipoleSource k z ν) {x | x ≠ z} := by
  have hU : IsOpen {x : R2 | x ≠ z} := isOpen_ne
  have h := (phi_contDiffOn2 k hk z).fderiv_of_isOpen hU (m := 1) (by norm_num)
  exact h.clm_apply contDiffOn_const


lemma phi0_contDiffOn3 (z : R2) :
    ContDiffOn ℝ 3 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 3 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 3 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 3 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 3
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 3
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn3 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 3 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 3 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 3 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 3 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn3 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx

/-- derivative of a CLM-valued function evaluated at a fixed vector -/
lemma fderiv_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (v x a : R2) (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun y => F y v) x a = fderiv ℝ F x a v := by
  have h := ((ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have e : (fun y => F y v) = (ContinuousLinearMap.apply ℝ G v) ∘ F := by
    funext y; rfl
  rw [e, h]
  rfl

lemma diff_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (v x : R2) (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y => F y v) x :=
  hF.clm_apply (differentiableAt_const v)

lemma hasFDerivAt_apply_vec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : R2 → (R2 →L[ℝ] G)) (F' : R2 →L[ℝ] (R2 →L[ℝ] G)) (v x : R2) (hF : HasFDerivAt F F' x) :
    HasFDerivAt (fun y => F y v) ((ContinuousLinearMap.apply ℝ G v).comp F') x := by
  have := (ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x hF
  exact this

lemma lap_formula (g : R2 → ℂ) (y : R2) :
    Laplacian.laplacian g y = ∑ i, fderiv ℝ (fderiv ℝ g) y (stdOrthonormalBasis ℝ R2 i)
      (stdOrthonormalBasis ℝ R2 i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

lemma helmholtz_dir (f : R2 → ℂ) (U : Set R2) (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    (κ : ℂ) (hH : ∀ y ∈ U, Laplacian.laplacian f y + κ * f y = 0) (ν : R2) :
    ∀ x ∈ U, Laplacian.laplacian (fun y => fderiv ℝ f y ν) x + κ * fderiv ℝ f x ν = 0 := by
  intro x hx
  set D := fderiv ℝ f
  set D2 := fderiv ℝ D
  set D3 := fderiv ℝ D2
  set b := stdOrthonormalBasis ℝ R2
  have hc : ∀ y ∈ U, ContDiffAt ℝ 3 f y := fun y hy => (hf y hy).contDiffAt (hU.mem_nhds hy)
  have hD2c : ∀ y ∈ U, ContDiffAt ℝ 2 D y := fun y hy => (hc y hy).fderiv_right (by norm_num)
  have hDd : ∀ y ∈ U, DifferentiableAt ℝ D y := fun y hy =>
    (hD2c y hy).differentiableAt (by norm_num)
  have hD2d : ∀ y ∈ U, DifferentiableAt ℝ D2 y := fun y hy =>
    ((hD2c y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  -- symmetry of `D3`
  have sym1 : ∀ a c e : R2, D3 x a c e = D3 x c a e := fun a c e => by
    have := ((hD2c x hx).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])) a c
    exact congrArg (fun L => L e) this
  have sym2 : ∀ a c e : R2, D3 x a c e = D3 x a e c := fun a c e => by
    have hfun : (fun y => D2 y c e) =ᶠ[𝓝 x] fun y => D2 y e c := by
      filter_upwards [hev] with y hy
      exact ((hc y hy).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)) c e
    have h1 := fderiv_apply_vec (fun y => D2 y c) e x a
      (diff_apply_vec D2 c x (hD2d x hx))
    have h2 := fderiv_apply_vec (fun y => D2 y e) c x a
      (diff_apply_vec D2 e x (hD2d x hx))
    have h3 := fderiv_apply_vec D2 c x a (hD2d x hx)
    have h4 := fderiv_apply_vec D2 e x a (hD2d x hx)
    rw [hfun.fderiv_eq, h2, h4] at h1
    rw [h3] at h1
    exact h1.symm
  -- the Laplacian of the directional derivative
  set g : R2 → ℂ := fun y => D y ν
  have hgD : ∀ y ∈ U, ∀ c, fderiv ℝ g y c = D2 y c ν := fun y hy c =>
    fderiv_apply_vec D ν y c (hDd y hy)
  set H : R2 → (R2 →L[ℝ] ℂ) := fun y => (ContinuousLinearMap.apply ℝ ℂ ν).comp (D2 y)
  have hgH : fderiv ℝ g =ᶠ[𝓝 x] H := by
    filter_upwards [hev] with y hy
    ext c
    rw [hgD y hy c]
    rfl
  have hHd : DifferentiableAt ℝ H x :=
    (differentiableAt_const _).clm_comp (hD2d x hx)
  have hlap : Laplacian.laplacian g x = ∑ i, D3 x (b i) (b i) ν := by
    rw [lap_formula, hgH.fderiv_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← fderiv_apply_vec H (b i) x (b i) hHd]
    have e : (fun y => H y (b i)) = fun y => D2 y (b i) ν := by funext y; rfl
    rw [e, fderiv_apply_vec (fun y => D2 y (b i)) ν x (b i)
      (diff_apply_vec D2 (b i) x (hD2d x hx)),
      fderiv_apply_vec D2 (b i) x (b i) (hD2d x hx)]
  -- the derivative of the Laplacian of `f`
  have hLf : ∀ y, Laplacian.laplacian f y = ∑ i, D2 y (b i) (b i) := fun y => lap_formula f y
  have hderL : HasFDerivAt (fun y => ∑ i, D2 y (b i) (b i))
      (∑ i, (ContinuousLinearMap.apply ℝ ℂ (b i)).comp
        ((ContinuousLinearMap.apply ℝ (R2 →L[ℝ] ℂ) (b i)).comp (D3 x))) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact hasFDerivAt_apply_vec (fun y => D2 y (b i)) _ (b i) x
      (hasFDerivAt_apply_vec D2 (D3 x) (b i) x (hD2d x hx).hasFDerivAt)
  have hderK : HasFDerivAt (fun y => ∑ i, D2 y (b i) (b i)) (-κ • D x) x := by
    have h0 : HasFDerivAt (fun y => -κ * f y) (-κ • D x) x :=
      ((hc x hx).differentiableAt (by norm_num)).hasFDerivAt.const_mul (-κ)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    rw [← hLf y]
    linear_combination hH y hy
  have hval := congrArg (fun L => L ν) (hderL.unique hderK)
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hval
  show Laplacian.laplacian g x + κ * D x ν = 0
  rw [hlap]
  have hs : ∑ i, D3 x (b i) (b i) ν = ∑ i, D3 x ν (b i) (b i) :=
    Finset.sum_congr rfl fun i _ => by rw [sym2, sym1, sym2]
  rw [hs, hval]
  ring

theorem dh (k : ℝ) (hk : 0 ≤ k) (z ν : R2) :
    IsHelmholtzOn {x | x ≠ z} k (dipoleSource k z ν) := by
  intro x hx
  exact helmholtz_dir (fun x => Phi k x z) {x | x ≠ z} isOpen_ne (phi_contDiffOn3 k hk z)
    ((k : ℂ) ^ 2) (fun y hy => phi_helmholtz k hk z y hy) ν x hx


noncomputable def Qp2 (k : ℝ) (t : ℝ) : ℂ := deriv (Qp1 k) t

lemma hasDerivAt_Qp1 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Qp1 k) (Qp2 k t) t := by
  have h1 := (R1t_diff (k ^ 2 / 4) t ht)
  have h2 := (J1t_diff (k ^ 2 / 4) t)
  have : DifferentiableAt ℝ (Qp1 k) t := by
    unfold Qp1
    exact (Complex.ofRealCLM.differentiableAt.comp t h1).add
      ((differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.comp t h2))
  exact this.hasDerivAt

lemma ode_Qp (k t : ℝ) (ht : 0 < t) : Qp1 k t + t * Qp2 k t = -((k ^ 2 / 4 : ℝ) : ℂ) * Qp k t := by
  have hR := (ode_Rt (k ^ 2 / 4) t ht).ofReal_comp
  have hJ := (ode_Jt (k ^ 2 / 4) t).ofReal_comp
  set c : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t)
      (((-(k ^ 2 / 4) * Rt (k ^ 2 / 4) t : ℝ) : ℂ) + c * ((-(k ^ 2 / 4) * Jt (k ^ 2 / 4) t : ℝ) : ℂ)) t := by
    have := hR.add (hJ.const_mul c)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Qp1, c, Pi.add_apply]; push_cast; ring
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t) (1 * Qp1 k t + (t : ℂ) * Qp2 k t) t :=
    ((hasDerivAt_id t).ofReal_comp).mul (hasDerivAt_Qp1 k t ht) |>.congr_deriv (by simp)
  have := h2.unique h1
  rw [one_mul] at this
  rw [this]
  simp only [Qp, c]; push_cast; ring

/-- the gradient of `Φ(·,z)` through the profile -/
lemma hasFDerivAt_phi_Qp (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) :
    HasFDerivAt (fun y => Phi k y z)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖x - z‖ ^ 2))).comp
        (2 • innerSL ℝ (x - z))) x := by
  have hloc : (fun y' => Phi k y' z) =ᶠ[𝓝 x] fun y' => Qp k (‖y' - z‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with w hw
    exact phi_eq_Qp k hk w z hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x :=
    (((hasFDerivAt_id x).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖x - z‖ ^ 2)) ((fun y' : R2 => ‖y' - z‖ ^ 2) x) :=
    hasDerivAt_Qp k _ (by positivity)
  have hF0 := hPx.hasFDerivAt.comp x hN
  have hF : HasFDerivAt (fun y' => Qp k (‖y' - z‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖x - z‖ ^ 2))).comp
        (2 • innerSL ℝ (x - z))) x := hF0
  exact hF.congr_of_eventuallyEq hloc

lemma fderiv_phi_apply (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) (u : R2) :
    fderiv ℝ (fun y => Phi k y z) x u = ((2 * inner ℝ (x - z) u : ℝ) : ℂ) * Qp1 k (‖x - z‖ ^ 2) := by
  rw [(hasFDerivAt_phi_Qp k hk z x hx).fderiv]
  simp [inner_sub_left]; ring

lemma dip_eq (k : ℝ) (hk : 0 < k) (z y : R2) (hy : y ≠ z) :
    dipoleSource k z (pt 0 1) y = (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2) := by
  unfold dipoleSource
  rw [fderiv_phi_apply k hk z y hy, real_inner_comm, Complex.real_smul]

lemma hasFDerivAt_dipD (k : ℝ) (z x : R2) (hx : x ≠ z) :
    HasFDerivAt (fun y => (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2))
      ((2 * inner ℝ (pt 0 1) (x - z)) •
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp2 k (‖x - z‖ ^ 2))).comp
            (2 • innerSL ℝ (x - z))) +
        ((2 : ℝ) • (innerSL ℝ (pt 0 1 : R2))).smulRight (Qp1 k (‖x - z‖ ^ 2))) x := by
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x :=
    (((hasFDerivAt_id x).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  have hP := (hasDerivAt_Qp1 k _ (by positivity : (0 : ℝ) < ‖x - z‖ ^ 2)).hasFDerivAt.comp x hN
  have hc : HasFDerivAt (fun y : R2 => 2 * inner ℝ (pt 0 1 : R2) (y - z))
      ((2 : ℝ) • (innerSL ℝ (pt 0 1 : R2))) x := by
    exact (((innerSL ℝ (pt 0 1 : R2)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z)).const_mul 2).congr_fderiv (by ext u; simp)
  exact hc.smul hP

lemma fderiv_dip_apply (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) (u : R2) :
    fderiv ℝ (dipoleSource k z (pt 0 1)) x u =
      (2 * inner ℝ (pt 0 1) (x - z)) • (Qp2 k (‖x - z‖ ^ 2) * ((2 * inner ℝ (x - z) u : ℝ) : ℂ)) +
        (2 * inner ℝ (pt 0 1 : R2) u) • Qp1 k (‖x - z‖ ^ 2) := by
  have hev : dipoleSource k z (pt 0 1) =ᶠ[𝓝 x]
      fun y => (2 * inner ℝ (pt 0 1) (y - z)) • Qp1 k (‖y - z‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using dip_eq k hk z y hy
  rw [hev.fderiv_eq, (hasFDerivAt_dipD k z x hx).fderiv]
  simp
  left; rw [inner_sub_left]; push_cast; ring

lemma inner_e2_le (w : R2) : |inner ℝ (pt 0 1 : R2) w| ≤ ‖w‖ := by
  have h1 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]
  have := abs_real_inner_le_norm (pt 0 1 : R2) w
  rwa [h1, one_mul] at this

theorem dip_sommerfeld (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z x : R2, 1 ≤ ‖x - z‖ →
      ‖dipoleSource k z (pt 0 1) x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (dipoleSource k z (pt 0 1)) x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (dipoleSource k z (pt 0 1)) x (‖x - z‖⁻¹ • (x - z)) -
          Complex.I * k * dipoleSource k z (pt 0 1) x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  obtain ⟨Cs, hCs⟩ := phi_sommerfeld k hk
  refine ⟨6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1, fun z x hx => ?_⟩
  set r := ‖x - z‖ with hr
  have hr0 : 0 < r := by linarith
  have hxz : x ≠ z := fun h => by rw [hr, h, sub_self, norm_zero] at hx; linarith
  set a := r ^ (-(1 / 2 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hr0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have ha2 : a ^ 2 * r = 1 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    rw [Real.rpow_neg_one]; field_simp
  have ha3 : r ^ (-(3 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hρ3 : (r ^ 2) ^ (-(3 / 4 : ℝ)) = a ^ 3 := by
    rw [← ha3, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  -- profile bounds
  have hQ1 : ‖Qp1 k (r ^ 2)‖ ≤ |C1| * a ^ 3 := by
    have := hC1 (r ^ 2) hr2; rw [hρ3] at this
    exact this.trans (by gcongr; exact le_abs_self C1)
  have hQ0 : ‖Qp k (r ^ 2)‖ ≤ |C0| * a := by
    have := (hC0 z x hx).1
    rw [phi_eq_Qp k hk x z hxz] at this
    exact this.trans (by gcongr; exact le_abs_self C0)
  have hode := ode_Qp k (r ^ 2) (by positivity)
  have hQ2 : r ^ 2 * ‖Qp2 k (r ^ 2)‖ ≤ k ^ 2 / 4 * (|C0| * a) + |C1| * a ^ 3 := by
    have e : ((r ^ 2 : ℝ) : ℂ) * Qp2 k (r ^ 2) = -((k ^ 2 / 4 : ℝ) : ℂ) * Qp k (r ^ 2) - Qp1 k (r ^ 2) := by
      linear_combination hode
    have := congrArg norm e
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  have hcz := inner_e2_le (x - z)
  have hdip : dipoleSource k z (pt 0 1) x = (2 * inner ℝ (pt 0 1) (x - z)) • Qp1 k (r ^ 2) :=
    dip_eq k hk z x hxz
  have hC1a : 0 ≤ |C1| := abs_nonneg _
  have hC0a : 0 ≤ |C0| := abs_nonneg _
  have hCsa : 0 ≤ |Cs| := abs_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hdip, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |inner ℝ (pt 0 1) (x - z)| * ‖Qp1 k (r ^ 2)‖ ≤ 2 * r * (|C1| * a ^ 3) := by gcongr
      _ = 2 * |C1| * a * (a ^ 2 * r) := by ring
      _ ≤ (6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a := by
          rw [ha2]
          have : 0 ≤ (4 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a := by positivity
          nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [fderiv_dip_apply k hk z x hxz u]
    have hu := inner_e2_le u
    have hxu : |inner ℝ (x - z) u| ≤ r * ‖u‖ := by
      have := abs_real_inner_le_norm (x - z) u; rwa [← hr] at this
    have hu0 := norm_nonneg u
    rw [show ‖x - z‖ = r from rfl]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(2 * inner ℝ (pt 0 1 : R2) (x - z)) • (Qp2 k (r ^ 2) * ((2 * inner ℝ (x - z) u : ℝ) : ℂ))‖
        = 2 * |inner ℝ (pt 0 1 : R2) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|)) := by
      simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_two]
    have t2 : ‖(2 * inner ℝ (pt 0 1 : R2) u) • Qp1 k (r ^ 2)‖
        = 2 * |inner ℝ (pt 0 1 : R2) u| * ‖Qp1 k (r ^ 2)‖ := by
      simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_two]
    rw [t1, t2]
    have e1 : 2 * |inner ℝ (pt 0 1) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|)) ≤
        4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ := by
      have := norm_nonneg (Qp2 k (r ^ 2))
      calc 2 * |inner ℝ (pt 0 1) (x - z)| * (‖Qp2 k (r ^ 2)‖ * (2 * |inner ℝ (x - z) u|))
          ≤ 2 * r * (‖Qp2 k (r ^ 2)‖ * (2 * (r * ‖u‖))) := by gcongr
        _ = 4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ := by ring
    have e2 : 2 * |inner ℝ (pt 0 1) u| * ‖Qp1 k (r ^ 2)‖ ≤ 2 * ‖u‖ * (|C1| * a ^ 3) := by gcongr
    have ha3a : a ^ 3 ≤ a := by nlinarith
    have : 4 * (r ^ 2 * ‖Qp2 k (r ^ 2)‖) * ‖u‖ ≤ 4 * (k ^ 2 / 4 * (|C0| * a) + |C1| * a ^ 3) * ‖u‖ := by
      gcongr
    nlinarith [mul_nonneg hC1a hu0, mul_nonneg (mul_nonneg hC1a hu0) ha0.le, mul_nonneg hCsa hu0,
      mul_nonneg (mul_nonneg hCsa hu0) ha0.le, mul_nonneg hu0 ha0.le, sq_nonneg k,
      mul_nonneg (mul_nonneg hC0a hu0) ha0.le, mul_nonneg hk.le hCsa]
  · set u : R2 := r⁻¹ • (x - z) with hu
    set p : ℝ := inner ℝ (pt 0 1 : R2) (x - z) with hp
    have hxu : inner ℝ (x - z) u = r := by
      rw [hu, inner_smul_right, real_inner_self_eq_norm_sq, ← hr]; field_simp
    have hpu : inner ℝ (pt 0 1 : R2) u = p / r := by
      rw [hu, inner_smul_right, ← hp]; field_simp
    have hS := hCs z x hx
    rw [show ‖x - z‖ = r from rfl, ← hu, ha3] at hS
    have hSv : fderiv ℝ (fun x' => Phi k x' z) x u - Complex.I * k * Phi k x z =
        ((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2) := by
      rw [fderiv_phi_apply k hk z x hxz u, phi_eq_Qp k hk x z hxz, show ‖x - z‖ = r from rfl, hxu]
    rw [hSv] at hS
    rw [ha3, fderiv_dip_apply k hk z x hxz u, hdip, show ‖x - z‖ = r from rfl, hxu, hpu]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hode' : Qp1 k (r ^ 2) + ((r : ℂ)) ^ 2 * Qp2 k (r ^ 2) = -((k : ℂ) ^ 2 / 4) * Qp k (r ^ 2) := by
      have := hode; push_cast at this ⊢; exact this
    have hid : (2 * p) • (Qp2 k (r ^ 2) * ((2 * r : ℝ) : ℂ)) + (2 * (p / r)) • Qp1 k (r ^ 2) -
        Complex.I * k * ((2 * p) • Qp1 k (r ^ 2)) =
        -(((2 * (p / r)) : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * (((p / r) : ℝ) : ℂ) *
          (((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)) := by
      have hRinv : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrc
      simp only [Complex.real_smul]
      push_cast
      simp only [div_eq_mul_inv]
      linear_combination (4 * (p : ℂ) * (r : ℂ)⁻¹) * hode' +
        (2 * Complex.I * k * (p : ℂ) * Qp1 k (r ^ 2) - 4 * (p : ℂ) * Qp2 k (r ^ 2) * (r : ℂ)) * hRinv +
        (-(k : ℂ) ^ 2 * (p : ℂ) * (r : ℂ)⁻¹ * Qp k (r ^ 2)) * Complex.I_sq
    rw [hid]
    have hc1 : |p / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hcz
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos hk,
      one_mul, abs_mul, abs_two]
    have hS' : ‖((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖ ≤ |Cs| * a ^ 3 :=
      hS.trans (by gcongr; exact le_abs_self Cs)
    have h3 : 0 ≤ a ^ 3 := by positivity
    calc 2 * |p / r| * ‖Qp1 k (r ^ 2)‖ + k * |p / r| *
          ‖((2 * r : ℝ) : ℂ) * Qp1 k (r ^ 2) - Complex.I * k * Qp k (r ^ 2)‖
        ≤ 2 * 1 * (|C1| * a ^ 3) + k * 1 * (|Cs| * a ^ 3) := by gcongr
      _ ≤ (6 * |C1| + k ^ 2 * |C0| + k * |Cs| + 1) * a ^ 3 := by
          have : 0 ≤ (4 * |C1| + k ^ 2 * |C0| + 1) * a ^ 3 := by positivity
          nlinarith

/-- `Φ` depends only on the distance -/
lemma phi_congr_norm (k : ℝ) (a b c d : R2) (h : ‖a - b‖ = ‖c - d‖) : Phi k a b = Phi k c d := by
  unfold Phi; rw [h]

lemma norm_two_coords (a b c d : R2) (h0 : (a - b) 0 ^ 2 = (c - d) 0 ^ 2)
    (h1 : (a - b) 1 ^ 2 = (c - d) 1 ^ 2) : ‖a - b‖ = ‖c - d‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h0, h1]

/-- reflected dipole equals the upper dipole kernel -/
lemma dip_reflect (k : ℝ) (hk : 0 < k) (t h0 : ℝ) (y : R2) (hy : y ≠ pt t h0) :
    dipoleSource k (pt t (-h0)) (pt 0 1) (pt (y 0) (-(y 1))) = dPhi_dy2 k y (pt t h0) := by
  set z : R2 := pt t (-h0)
  set yr : R2 := pt (y 0) (-(y 1))
  have hyr : yr ≠ z := by
    intro he; apply hy
    have e0 := congrArg (fun w : R2 => w 0) he
    have e1 := congrArg (fun w : R2 => w 1) he
    simp [yr, z, pt] at e0 e1
    ext i; fin_cases i <;> simp [pt] <;> linarith
  have hD : DifferentiableAt ℝ (fun y' => Phi k y' z) yr := by
    have e1 : (fun y' => Phi k y' z) = fun y' => Phi k y' z := rfl
    exact ((phi_contDiffOn2 k hk.le z).differentiableOn (by norm_num) _ hyr).differentiableAt
      (isOpen_ne.mem_nhds hyr)
  have hL : HasDerivAt (fun s : ℝ => yr + s • (pt 0 1 : R2)) (pt 0 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (pt 0 1 : R2)).const_add yr
    simpa using this
  have h1 := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL (by simp)
  -- the same function along the line
  have hfun : ((fun y' => Phi k y' z) ∘ fun s : ℝ => yr + s • (pt 0 1 : R2)) =
      fun s => Phi k y (pt t (h0 + s)) := by
    funext s
    simp only [Function.comp_apply]
    apply phi_congr_norm
    apply norm_two_coords <;> simp [yr, z, pt] <;> ring
  rw [hfun] at h1
  have h2 : HasDerivAt (fun r => Phi k y (pt t r)) (fderiv ℝ (fun y' => Phi k y' z) yr (pt 0 1)) h0 := by
    have h1' : HasDerivAt (fun s => Phi k y (pt t (h0 + s)))
        (fderiv ℝ (fun y' => Phi k y' z) yr (pt 0 1)) (h0 - h0) := by rw [sub_self]; exact h1
    have := h1'.comp_sub_const h0 h0
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp
  unfold dPhi_dy2 dipoleSource
  have e0 : (pt t h0 : R2) 0 = t := by simp [pt]
  have e1 : (pt t h0 : R2) 1 = h0 := by simp [pt]
  rw [e0, e1, h2.deriv]

lemma dPhi_reflect (k : ℝ) (x : R2) (s h : ℝ) :
    dPhi_dy2 k (pt (x 0) (-(x 1))) (pt s (-h)) = -dPhi_dy2 k x (pt s h) := by
  unfold dPhi_dy2
  have e0 : (pt s (-h) : R2) 0 = s := by simp [pt]
  have e1 : (pt s (-h) : R2) 1 = -h := by simp [pt]
  have e0' : (pt s h : R2) 0 = s := by simp [pt]
  have e1' : (pt s h : R2) 1 = h := by simp [pt]
  rw [e0, e1, e0', e1']
  have hfun : (fun r => Phi k (pt (x 0) (-(x 1))) (pt s r)) = fun r => Phi k x (pt s (-r)) := by
    funext r; apply phi_congr_norm; apply norm_two_coords <;> simp [pt] <;> ring
  have hc := deriv_comp_neg (f := fun t => Phi k x (pt s t)) (x := -h)
  simp only [neg_neg] at hc
  rw [hfun, hc]

/-- the reproducing identity of the upward kernel -/
theorem kernel_upper (k : ℝ) (hk : 0 < k) (t h0 h : ℝ) (hh : h0 < h) (x : R2) (hx : h < x 1) :
    dPhi_dy2 k x (pt t h0) = 2 * ∫ s, dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0) := by
  set z : R2 := pt t (-h0) with hz
  set w := dipoleSource k z (pt 0 1) with hw
  have hz1 : z 1 = -h0 := by simp [z, pt]
  have hsub : {y : R2 | y 1 < z 1} ⊆ {y | y ≠ z} := fun y hy he => by
    simp only [mem_setOf_eq] at hy; rw [he] at hy; exact lt_irrefl _ hy
  have hv : ContDiffOn ℝ 2 w {y | y 1 < z 1} :=
    (((phi_contDiffOn3 k hk.le z).fderiv_of_isOpen isOpen_ne (m := 2) (by norm_num)).clm_apply
      contDiffOn_const).mono hsub
  have hH : IsHelmholtzOn {y | y 1 < z 1} k w := fun y hy => dh k hk.le z (pt 0 1) y (hsub hy)
  obtain ⟨C, hC⟩ := dip_sommerfeld k hk
  have hrep := halfplane_dprc_of_sommerfeld k hk (-h) z (by rw [hz1]; linarith) w hv hH
    ⟨C, fun y _ hy => hC z y hy⟩ (pt (x 0) (-(x 1))) (by show (pt (x 0) (-(x 1))) 1 < -h; simp [pt]; linarith)
  have hxy : x ≠ pt t h0 := fun he => by
    have := congrArg (fun w : R2 => w 1) he; simp [pt] at this; linarith
  rw [← dip_reflect k hk t h0 x hxy]
  rw [show dipoleSource k (pt t (-h0)) (pt 0 1) (pt (x 0) (-(x 1))) = w (pt (x 0) (-(x 1))) from rfl, hrep]
  have hint : ∀ s, dPhi_dy2 k (pt (x 0) (-(x 1))) (pt s (-h)) * w (pt s (-h)) =
      -(dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0)) := fun s => by
    rw [dPhi_reflect]
    have hs : pt s h ≠ pt t h0 := fun he => by
      have := congrArg (fun w : R2 => w 1) he; simp [pt] at this; linarith
    have := dip_reflect k hk t h0 (pt s h) hs
    have e : pt ((pt s h : R2) 0) (-((pt s h : R2) 1)) = pt s (-h) := by simp [pt]
    rw [e] at this
    rw [hw, this]; ring
  simp_rw [hint, integral_neg]; ring

lemma Qp1_contOn (k : ℝ) : ContinuousOn (Qp1 k) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := (R1t_diff (k ^ 2 / 4) t ht0).continuousAt
  have h2 := (J1t_diff (k ^ 2 / 4) t).continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp h1).add
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))

/-- the upward kernel, explicitly -/
lemma Kup_eq (k : ℝ) (hk : 0 < k) (y : R2) (t h0 : ℝ) (hy : h0 < y 1) :
    dPhi_dy2 k y (pt t h0) = -(2 * ((y 1 - h0 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (y 1 - h0) ^ 2)) := by
  have h1 := dPhi_reflect k y t h0
  have h2 := dPhi_dy2_eq k hk (pt (y 0) (-(y 1))) (-h0) t (by simp [pt]; linarith)
  rw [h1] at h2
  have e0 : (pt (y 0) (-(y 1)) : R2) 0 = y 0 := by simp [pt]
  have e1 : (pt (y 0) (-(y 1)) : R2) 1 = -(y 1) := by simp [pt]
  rw [e0, e1] at h2
  have : dPhi_dy2 k y (pt t h0) = -(2 * ((-h0 - -y 1 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (-y 1 - -h0) ^ 2)) := by
    linear_combination -h2
  rw [this]; congr 3
  · push_cast; ring
  · ring

lemma Qp1_integrable (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) (c : ℝ) :
    Integrable (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) := by
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  have hcont : Continuous (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) :=
    (Qp1_contOn k).comp_continuous (by fun_prop) (fun s => by
      show (0 : ℝ) < (c - s) ^ 2 + d ^ 2; positivity)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := c - 1) (b := c + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hg : Integrable (fun s : ℝ => (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)).comp_sub_right c
  refine (hg.const_mul (|M0| * 4 + |C1| * 4)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hb0 : 0 < 1 + ‖s - c‖ := by positivity
  have hp : 0 < (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hb0 _
  by_cases hs : |s - c| ≤ 1
  · have hmem : s ∈ Icc (c - 1) (c + 1) := by
      rw [abs_le] at hs; exact ⟨by linarith, by linarith⟩
    have h1 := hM0 s hmem
    have h2 : (1 / 4 : ℝ) ≤ (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      refine le_trans ?_ this
      rw [show (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 ^ (3 / 2 : ℝ)) by
        rw [Real.rpow_neg (by norm_num), one_div]]
      have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ |M0| := h1.trans (le_abs_self _)
      _ ≤ |M0| * 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by nlinarith [abs_nonneg M0]
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          gcongr; linarith [abs_nonneg C1]
  · push_neg at hs
    have hρ : 1 ≤ (c - s) ^ 2 + d ^ 2 := by
      have : 1 ≤ (s - c) ^ 2 := by nlinarith [abs_nonneg (s - c), sq_abs (s - c)]
      nlinarith [sq_nonneg d]
    have h1 := hC1 _ hρ
    -- `ρ^{-3/4} ≤ |s-c|^{-3/2} ≤ 4 (1+|s-c|)^{-3/2}`
    have hsc : 0 < |s - c| := by linarith
    have hA : ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) ≤ |s - c| ^ (-(3 / 2 : ℝ)) := by
      have hle : |s - c| ^ 2 ≤ (c - s) ^ 2 + d ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg d]
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsc.le]; norm_num
    have hB : |s - c| ^ (-(3 / 2 : ℝ)) ≤ 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 * |s - c| := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      rw [Real.mul_rpow (by norm_num) hsc.le] at this
      have h2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * 4 ≥ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      have hq : 0 ≤ |s - c| ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := h1
      _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by
          have h0 : 0 ≤ ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
          calc C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ))
              ≤ |C1| * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := by gcongr; exact le_abs_self C1
            _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by gcongr; exact hA.trans hB
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          nlinarith [abs_nonneg M0, abs_nonneg C1]

lemma memLp_top_ae_bound {φ : ℝ → ℂ} (hφ : MemLp φ ⊤ volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume, ‖φ t‖ ≤ M := by
  refine ⟨(eLpNormEssSup φ volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNormEssSup φ volume ≠ ⊤ := by
    have := hφ.2; rw [eLpNorm_exponent_top] at this; exact this.ne
  filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with t ht
  rw [← ofReal_norm_eq_enorm] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp ht

set_option maxHeartbeats 1000000 in
/-- raising the height of the UPRC representation: (iii) ⇒ (iv) of Lemma 2.4 -/
theorem uprc_raise (k : ℝ) (hk : 0 < k) (h0 : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume) (v : R2 → ℂ)
    (hrep : ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) (h : ℝ) (hh : h0 < h) :
    ∀ x ∈ Uplus h, v x = 2 * ∫ s, dPhi_dy2 k x (pt s h) * v (pt s h) := by
  intro x hx
  have hx1 : h < x 1 := hx
  set d := h - h0 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set A : ℝ → ℂ := fun s => dPhi_dy2 k x (pt s h) with hA
  set B : ℝ → ℝ → ℂ := fun s t => dPhi_dy2 k (pt s h) (pt t h0) with hB
  have hAe : ∀ s, A s = -(2 * ((x 1 - h : ℝ) : ℂ) * Qp1 k ((x 0 - s) ^ 2 + (x 1 - h) ^ 2)) := fun s =>
    Kup_eq k hk x s h hx1
  have hBe : ∀ s t, B s t = -(2 * ((d : ℝ) : ℂ) * Qp1 k ((s - t) ^ 2 + d ^ 2)) := fun s t => by
    have := Kup_eq k hk (pt s h) t h0 (by simp [pt]; linarith)
    simp only [hB]; rw [this]; simp [pt, hd]
  have hQc := Qp1_contOn k
  have hAc : Continuous A := by
    have : Continuous fun s : ℝ => -(2 * ((x 1 - h : ℝ) : ℂ) * Qp1 k ((x 0 - s) ^ 2 + (x 1 - h) ^ 2)) :=
      (continuous_const.mul (hQc.comp_continuous (by fun_prop) fun s => by
        show (0 : ℝ) < _; nlinarith [sq_nonneg (x 0 - s), sq_pos_of_pos (sub_pos.mpr hx1)])).neg
    exact this.congr fun s => (hAe s).symm
  have hBc : Continuous fun p : ℝ × ℝ => B p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => -(2 * ((d : ℝ) : ℂ) * Qp1 k ((p.1 - p.2) ^ 2 + d ^ 2)) :=
      (continuous_const.mul (hQc.comp_continuous (by fun_prop) fun p => by
        show (0 : ℝ) < _; positivity)).neg
    exact this.congr fun p => (hBe p.1 p.2).symm
  have hAi : Integrable A := by
    have := (Qp1_integrable k hk (x 1 - h) (by linarith) (x 0)).const_mul (-(2 * ((x 1 - h : ℝ) : ℂ)))
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [hAe]; ring
  set g : ℝ → ℝ := fun u => ‖-(2 * ((d : ℝ) : ℂ) * Qp1 k (u ^ 2 + d ^ 2))‖ with hg
  have hgi : Integrable g := by
    have := ((Qp1_integrable k hk d hd0 0).const_mul (-(2 * ((d : ℝ) : ℂ)))).norm
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp [hg]
  have hBi : ∀ s, Integrable (fun t => B s t) := fun s => by
    have := (Qp1_integrable k hk d hd0 s).const_mul (-(2 * ((d : ℝ) : ℂ)))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [hBe]; ring
  set I0 := ∫ u, g u with hI0
  have hBint : ∀ s, ∫ t, ‖B s t‖ = I0 := fun s => by
    have : (fun t => ‖B s t‖) = fun t => g (s - t) := by funext t; simp only [hBe, hg]
    rw [this, integral_sub_left_eq_self (fun u => g u) volume s]
  obtain ⟨M, hM0, hM⟩ := memLp_top_ae_bound hφ
  -- integrability on the product
  set G : ℝ × ℝ → ℂ := fun p => A p.1 * B p.1 p.2 * φ p.2 with hG
  set H : ℝ × ℝ → ℝ := fun p => M * ‖A p.1‖ * ‖B p.1 p.2‖ with hH
  have hHm : AEStronglyMeasurable H (volume.prod volume) :=
    ((continuous_const.mul (hAc.comp continuous_fst).norm).mul hBc.norm).aestronglyMeasurable
  have hHi : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff hHm]
    refine ⟨Eventually.of_forall fun s => ((hBi s).norm.const_mul (M * ‖A s‖)), ?_⟩
    have : (fun s => ∫ t, ‖H (s, t)‖) = fun s => M * ‖A s‖ * I0 := by
      funext s
      have e : (fun t => ‖H (s, t)‖) = fun t => M * ‖A s‖ * ‖B s t‖ := by
        funext t; simp only [hH, norm_mul, Real.norm_eq_abs, abs_norm, abs_of_nonneg hM0]
      rw [e, integral_const_mul, hBint]
    rw [this]
    exact (hAi.norm.const_mul M).mul_const I0
  have hGm : AEStronglyMeasurable G (volume.prod volume) :=
    ((hAc.comp continuous_fst).aestronglyMeasurable.mul hBc.aestronglyMeasurable).mul
      (hφ.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hGi : Integrable G (volume.prod volume) := by
    refine hHi.mono' hGm ?_
    have := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).ae hM
    filter_upwards [this] with p hp
    simp only [hG, hH, norm_mul]
    have := norm_nonneg (A p.1); have := norm_nonneg (B p.1 p.2)
    nlinarith [mul_nonneg (norm_nonneg (A p.1)) (norm_nonneg (B p.1 p.2))]
  -- the computation
  rw [hrep x (show h0 < x 1 by linarith)]
  have hker : ∀ t, dPhi_dy2 k x (pt t h0) * φ t = ∫ s, 2 * G (s, t) := fun t => by
    rw [kernel_upper k hk t h0 h hh x hx1]
    have e : (fun s => 2 * G (s, t)) =
        fun s => (2 * φ t) * (dPhi_dy2 k x (pt s h) * dPhi_dy2 k (pt s h) (pt t h0)) := by
      funext s; simp only [hG, hA, hB]; ring
    rw [e, integral_const_mul]; ring
  simp_rw [hker, integral_const_mul]
  have hswap := integral_integral_swap (f := fun s t => G (s, t)) hGi
  rw [← hswap, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  show 2 * ∫ t, G (s, t) = A s * v (pt s h)
  rw [hrep (pt s h) (by show h0 < (pt s h : R2) 1; simp [pt]; exact hh)]
  have e : (fun t => G (s, t)) = fun t => A s * (dPhi_dy2 k (pt s h) (pt t h0) * φ t) := by
    funext t; simp only [hG, hB]; ring
  rw [e, integral_const_mul]; ring


lemma Qp2_eq (k t : ℝ) (ht : 0 < t) :
    Qp2 k t = (-((k ^ 2 / 4 : ℝ) : ℂ) * Qp k t - Qp1 k t) / (t : ℂ) := by
  have h := ode_Qp k t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp; linear_combination h

lemma Qp_contOn (k : ℝ) : ContinuousOn (Qp k) (Ioi 0) := fun t ht =>
  (hasDerivAt_Qp k t (ne_of_gt ht)).continuousAt.continuousWithinAt

lemma Qp2_contOn (k : ℝ) : ContinuousOn (Qp2 k) (Ioi 0) := by
  have : EqOn (Qp2 k) (fun t => (-((k ^ 2 / 4 : ℝ) : ℂ) * Qp k t - Qp1 k t) / (t : ℂ)) (Ioi 0) :=
    fun t ht => Qp2_eq k t ht
  refine ContinuousOn.congr ?_ this
  refine ((continuousOn_const.mul (Qp_contOn k)).sub (Qp1_contOn k)).div
    (Complex.continuous_ofReal.continuousOn) fun t ht => by exact_mod_cast (ne_of_gt ht)

/-- uniform bounds for the radial profile away from the pole -/
lemma prof_bounds (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, d ^ 2 ≤ t →
      ‖Qp k t‖ ≤ B ∧ Real.sqrt t * ‖Qp1 k t‖ ≤ B ∧ ‖Qp1 k t‖ ≤ B ∧ t * ‖Qp2 k t‖ ≤ B := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  have hd2 : 0 < d ^ 2 := by positivity
  set K := Icc (d ^ 2) (max (d ^ 2) 1) with hK
  have hKpos : K ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hd2 ht.1
  obtain ⟨M0, hM0⟩ := (isCompact_Icc).exists_bound_of_continuousOn ((Qp_contOn k).mono hKpos)
  obtain ⟨M1, hM1⟩ := (isCompact_Icc).exists_bound_of_continuousOn ((Qp1_contOn k).mono hKpos)
  obtain ⟨M2, hM2⟩ := (isCompact_Icc).exists_bound_of_continuousOn ((Qp2_contOn k).mono hKpos)
  set R := max (d ^ 2) 1 with hR
  set B := |C0| + |C1| + |M0| + |M1| * (Real.sqrt R + 1) + |M2| * R + k ^ 2 / 4 * |C0| + 1 with hB
  refine ⟨B, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hd2 ht
  have hBs : |C0| + |C1| + k ^ 2 / 4 * |C0| ≤ B := by
    have : 0 ≤ |M0| + |M1| * (Real.sqrt R + 1) + |M2| * R + 1 := by positivity
    rw [hB]; linarith
  by_cases h1 : 1 ≤ t
  · -- far field
    set r := Real.sqrt t with hr
    have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr h1
    have hr0 : 0 < r := by linarith
    have hrr : r ^ 2 = t := Real.sq_sqrt ht0.le
    set y : R2 := EuclideanSpace.single 0 r
    have hy : ‖y - 0‖ = r := by
      rw [sub_zero, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hr0]
    have hy0 : y ≠ 0 := fun h => by rw [h, sub_zero, norm_zero] at hy; linarith
    have hQ : ‖Qp k t‖ ≤ |C0| := by
      have := (hC0 0 y (by rw [hy]; exact hr1)).1
      rw [phi_eq_Qp k hk y 0 hy0, hy, hrr] at this
      refine this.trans ?_
      have : r ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
      calc C0 * r ^ (-(1 / 2 : ℝ)) ≤ |C0| * r ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact le_abs_self C0
        _ ≤ |C0| * 1 := by gcongr
        _ = |C0| := mul_one _
    have hQ1 : ‖Qp1 k t‖ ≤ |C1| * t ^ (-(3 / 4 : ℝ)) :=
      (hC1 t h1).trans (by gcongr; exact le_abs_self C1)
    have htp : t ^ (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hsq : Real.sqrt t * t ^ (-(3 / 4 : ℝ)) ≤ 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; norm_num
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hsq0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
    have p1 : 0 ≤ k ^ 2 / 4 * |C0| := by positivity
    have pa := abs_nonneg C0
    have pb := abs_nonneg C1
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · calc Real.sqrt t * ‖Qp1 k t‖ ≤ Real.sqrt t * (|C1| * t ^ (-(3 / 4 : ℝ))) := by gcongr
        _ = |C1| * (Real.sqrt t * t ^ (-(3 / 4 : ℝ))) := by ring
        _ ≤ |C1| * 1 := by gcongr
        _ ≤ B := by linarith
    · calc ‖Qp1 k t‖ ≤ |C1| * t ^ (-(3 / 4 : ℝ)) := hQ1
        _ ≤ |C1| * 1 := by gcongr
        _ ≤ B := by linarith
    · have e := Qp2_eq k t ht0
      have : t * ‖Qp2 k t‖ ≤ k ^ 2 / 4 * ‖Qp k t‖ + ‖Qp1 k t‖ := by
        rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_div_cancel₀ _ ht0.ne']
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h3 : ‖Qp1 k t‖ ≤ |C1| := by
        calc ‖Qp1 k t‖ ≤ |C1| * t ^ (-(3 / 4 : ℝ)) := hQ1
          _ ≤ |C1| * 1 := by gcongr
          _ = |C1| := mul_one _
      have : k ^ 2 / 4 * ‖Qp k t‖ ≤ k ^ 2 / 4 * |C0| := by gcongr
      linarith
  · push_neg at h1
    have htK : t ∈ K := ⟨ht, le_max_of_le_right h1.le⟩
    have hRt : t ≤ R := htK.2
    have hsR : Real.sqrt t ≤ Real.sqrt R := Real.sqrt_le_sqrt hRt
    have a0 := (hM0 t htK).trans (le_abs_self M0)
    have a1 := (hM1 t htK).trans (le_abs_self M1)
    have a2 := (hM2 t htK).trans (le_abs_self M2)
    have hsq0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
    have hR0 : 0 ≤ R := le_trans (by positivity) (le_max_left (d ^ 2) 1)
    have e1 : 0 ≤ |C0| + |C1| + k ^ 2 / 4 * |C0| + 1 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 0 ≤ |M1| * (Real.sqrt R + 1) + |M2| * R := by positivity
      rw [hB]; linarith
    · calc Real.sqrt t * ‖Qp1 k t‖ ≤ Real.sqrt R * |M1| := by
            exact mul_le_mul hsR a1 (norm_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ |M1| * (Real.sqrt R + 1) := by nlinarith [abs_nonneg M1]
        _ ≤ B := by
            have : 0 ≤ |M0| + |M2| * R := by positivity
            rw [hB]; linarith
    · calc ‖Qp1 k t‖ ≤ |M1| := a1
        _ ≤ |M1| * (Real.sqrt R + 1) := by nlinarith [abs_nonneg M1, Real.sqrt_nonneg R]
        _ ≤ B := by
            have : 0 ≤ |M0| + |M2| * R := by positivity
            rw [hB]; linarith
    · calc t * ‖Qp2 k t‖ ≤ R * |M2| := mul_le_mul hRt a2 (norm_nonneg _) hR0
        _ = |M2| * R := by ring
        _ ≤ B := by
            have : 0 ≤ |M0| + |M1| * (Real.sqrt R + 1) := by positivity
            rw [hB]; linarith

lemma hasDerivAt_normsq {w : ℝ → R2} {w' : R2} {x : ℝ} (hw : HasDerivAt w w' x) :
    HasDerivAt (fun l => ‖w l‖ ^ 2) (2 * inner ℝ (w x) w') x := by
  have := hw.inner (𝕜 := ℝ) hw
  have e : (fun l => ‖w l‖ ^ 2) = fun l => inner ℝ (w l) (w l) := by
    funext l; rw [real_inner_self_eq_norm_sq]
  rw [e]
  refine this.congr_deriv ?_
  rw [real_inner_comm w' (w x)]; ring

set_option maxHeartbeats 1000000 in
/-- the variation of the profile pieces along a path staying away from the pole -/
lemma path_bound (k d B : ℝ) (hd : 0 < d) (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, d ^ 2 ≤ t →
      ‖Qp k t‖ ≤ B ∧ Real.sqrt t * ‖Qp1 k t‖ ≤ B ∧ ‖Qp1 k t‖ ≤ B ∧ t * ‖Qp2 k t‖ ≤ B)
    (w w' : ℝ → R2) (a b M : ℝ) (hab : a ≤ b)
    (hw : ∀ l ∈ Icc a b, HasDerivAt w (w' l) l) (hdist : ∀ l ∈ Icc a b, d ≤ ‖w l‖)
    (hM : ∀ l ∈ Icc a b, ‖w' l‖ ≤ M) :
    ‖Qp k (‖w b‖ ^ 2) - Qp k (‖w a‖ ^ 2)‖ ≤ 2 * B * M * (b - a) ∧
      ∀ i : Fin 2, ‖Qp1 k (‖w b‖ ^ 2) * ((w b i : ℝ) : ℂ) - Qp1 k (‖w a‖ ^ 2) * ((w a i : ℝ) : ℂ)‖ ≤
        3 * B * M * (b - a) := by
  have ht : ∀ l ∈ Icc a b, d ^ 2 ≤ ‖w l‖ ^ 2 := fun l hl => by
    have := hdist l hl; nlinarith [hd]
  have htp : ∀ l ∈ Icc a b, 0 < ‖w l‖ ^ 2 := fun l hl => lt_of_lt_of_le (by positivity) (ht l hl)
  have hsq : ∀ l ∈ Icc a b, Real.sqrt (‖w l‖ ^ 2) = ‖w l‖ := fun l _ => Real.sqrt_sq (norm_nonneg _)
  have hin : ∀ l ∈ Icc a b, |inner ℝ (w l) (w' l)| ≤ ‖w l‖ * M := fun l hl =>
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact hM l hl)
  have hM0 : ∀ l ∈ Icc a b, 0 ≤ M := fun l hl => (norm_nonneg _).trans (hM l hl)
  constructor
  · have hd' : ∀ l ∈ Icc a b, HasDerivWithinAt (fun l => Qp k (‖w l‖ ^ 2))
        ((2 * inner ℝ (w l) (w' l)) • Qp1 k (‖w l‖ ^ 2)) (Icc a b) l := fun l hl =>
      (HasDerivAt.scomp (h := fun l => ‖w l‖ ^ 2) l (hasDerivAt_Qp k (‖w l‖ ^ 2) (htp l hl).ne')
        (hasDerivAt_normsq (hw l hl))).hasDerivWithinAt
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd' (C := 2 * B * M)
      (fun l hl => by
        obtain ⟨-, h2, -, -⟩ := hB _ (ht l hl)
        rw [hsq l hl] at h2
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
        have := hin l hl
        have hm := hM0 l hl
        calc 2 * |inner ℝ (w l) (w' l)| * ‖Qp1 k (‖w l‖ ^ 2)‖
            ≤ 2 * (‖w l‖ * M) * ‖Qp1 k (‖w l‖ ^ 2)‖ := by gcongr
          _ = 2 * M * (‖w l‖ * ‖Qp1 k (‖w l‖ ^ 2)‖) := by ring
          _ ≤ 2 * M * B := by gcongr
          _ = 2 * B * M := by ring) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using this
  · intro i
    have hd' : ∀ l ∈ Icc a b, HasDerivWithinAt (fun l => Qp1 k (‖w l‖ ^ 2) * ((w l i : ℝ) : ℂ))
        ((2 * inner ℝ (w l) (w' l)) • Qp2 k (‖w l‖ ^ 2) * ((w l i : ℝ) : ℂ) +
          Qp1 k (‖w l‖ ^ 2) * ((w' l i : ℝ) : ℂ)) (Icc a b) l := fun l hl => by
      have h1 := HasDerivAt.scomp (h := fun l => ‖w l‖ ^ 2) l (hasDerivAt_Qp1 k (‖w l‖ ^ 2) (htp l hl))
        (hasDerivAt_normsq (hw l hl))
      have h2 : HasDerivAt (fun l => ((w l i : ℝ) : ℂ)) ((w' l i : ℝ) : ℂ) l := by
        have := ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt l (hw l hl))
        exact this.ofReal_comp
      exact (h1.mul h2).hasDerivWithinAt
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd' (C := 3 * B * M)
      (fun l hl => by
        obtain ⟨-, -, h3, h4⟩ := hB _ (ht l hl)
        have hwi : |w l i| ≤ ‖w l‖ := by
          have := EuclideanSpace.norm_eq (w l)
          rw [this, ← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
          rw [Fin.sum_univ_two]; fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;> positivity
        have hwi' : |w' l i| ≤ ‖w' l‖ := by
          have := EuclideanSpace.norm_eq (w' l)
          rw [this, ← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
          rw [Fin.sum_univ_two]; fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;> positivity
        have hm := hM0 l hl
        have hinl := hin l hl
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
        have e1 : 2 * |inner ℝ (w l) (w' l)| * ‖Qp2 k (‖w l‖ ^ 2)‖ * |w l i| ≤ 2 * M * B := by
          calc 2 * |inner ℝ (w l) (w' l)| * ‖Qp2 k (‖w l‖ ^ 2)‖ * |w l i|
              ≤ 2 * (‖w l‖ * M) * ‖Qp2 k (‖w l‖ ^ 2)‖ * ‖w l‖ := by gcongr
            _ = 2 * M * (‖w l‖ ^ 2 * ‖Qp2 k (‖w l‖ ^ 2)‖) := by ring
            _ ≤ 2 * M * B := by gcongr
        have e2 : ‖Qp1 k (‖w l‖ ^ 2)‖ * |w' l i| ≤ B * M :=
          mul_le_mul h3 (hwi'.trans (hM l hl)) (abs_nonneg _) hB0
        linarith) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using this


/-- bounded by `S` and `L`-Lipschitz -/
def LB {E : Type*} [NormedAddCommGroup E] (S L : ℝ) (ψ : ℝ → E) : Prop :=
  (∀ s, ‖ψ s‖ ≤ S) ∧ ∀ s t, ‖ψ s - ψ t‖ ≤ L * |s - t|

lemma LB.mul {S1 L1 S2 L2 : ℝ} {a b : ℝ → ℂ} (ha : LB S1 L1 a) (hb : LB S2 L2 b) (hS1 : 0 ≤ S1)
    (hS2 : 0 ≤ S2) : LB (S1 * S2) (S1 * L2 + S2 * L1) (fun s => a s * b s) := by
  refine ⟨fun s => by rw [norm_mul]; exact mul_le_mul (ha.1 s) (hb.1 s) (norm_nonneg _) hS1, fun s t => ?_⟩
  have e : a s * b s - a t * b t = a s * (b s - b t) + b t * (a s - a t) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul (ha.1 s) (hb.2 s t) (norm_nonneg _) hS1
  have h2 := mul_le_mul (hb.1 t) (ha.2 s t) (norm_nonneg _) hS2
  nlinarith [abs_nonneg (s - t)]

lemma LB.add {E : Type*} [NormedAddCommGroup E] {S1 L1 S2 L2 : ℝ} {a b : ℝ → E} (ha : LB S1 L1 a)
    (hb : LB S2 L2 b) : LB (S1 + S2) (L1 + L2) (fun s => a s + b s) := by
  refine ⟨fun s => (norm_add_le _ _).trans (add_le_add (ha.1 s) (hb.1 s)), fun s t => ?_⟩
  have e : a s + b s - (a t + b t) = (a s - a t) + (b s - b t) := by abel
  rw [e]; refine (norm_add_le _ _).trans ?_
  have := ha.2 s t; have := hb.2 s t; nlinarith [abs_nonneg (s - t)]

lemma LB.sub {E : Type*} [NormedAddCommGroup E] {S1 L1 S2 L2 : ℝ} {a b : ℝ → E} (ha : LB S1 L1 a)
    (hb : LB S2 L2 b) : LB (S1 + S2) (L1 + L2) (fun s => a s - b s) := by
  refine ⟨fun s => (norm_sub_le _ _).trans (add_le_add (ha.1 s) (hb.1 s)), fun s t => ?_⟩
  have e : a s - b s - (a t - b t) = (a s - a t) - (b s - b t) := by abel
  rw [e]; refine (norm_sub_le _ _).trans ?_
  have := ha.2 s t; have := hb.2 s t; nlinarith [abs_nonneg (s - t)]

lemma LB.ofReal {S L : ℝ} {a : ℝ → ℝ} (ha : LB S L a) : LB S L (fun s => ((a s : ℝ) : ℂ)) := by
  refine ⟨fun s => by rw [Complex.norm_real]; exact ha.1 s, fun s t => ?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_real]; exact ha.2 s t

lemma LB.const_mul {S L : ℝ} {a : ℝ → ℂ} (ha : LB S L a) (c : ℂ) :
    LB (‖c‖ * S) (‖c‖ * L) (fun s => c * a s) := by
  refine ⟨fun s => by rw [norm_mul]; gcongr; exact ha.1 s, fun s t => ?_⟩
  rw [← mul_sub, norm_mul, mul_assoc]; gcongr; exact ha.2 s t

lemma LB.mono {E : Type*} [NormedAddCommGroup E] {S L S' L' : ℝ} {a : ℝ → E} (ha : LB S L a)
    (h1 : S ≤ S') (h2 : L ≤ L') : LB S' L' a :=
  ⟨fun s => (ha.1 s).trans h1, fun s t => (ha.2 s t).trans (by gcongr)⟩

lemma min_le_rpow_mix {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 < α) (hα1 : α < 1) :
    min a b ≤ a ^ α * b ^ (1 - α) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    calc a = a ^ α * a ^ (1 - α) := by rw [← Real.rpow_add' ha (by linarith)]; simp
      _ ≤ a ^ α * b ^ (1 - α) := by gcongr
  · rw [min_eq_right h]
    calc b = b ^ α * b ^ (1 - α) := by rw [← Real.rpow_add' hb (by linarith)]; simp
      _ ≤ a ^ α * b ^ (1 - α) := by gcongr

lemma abs_sub_le_gpt' (f : ℝ → ℝ) (s t : ℝ) : |s - t| ≤ ‖gpt f s - gpt f t‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [gpt, pt, Real.norm_eq_abs, sq_abs]; positivity

/-- bounded Lipschitz functions are Hölder in the curve distance -/
lemma holder_of_LB {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) {S L α : ℝ} {ψ : ℝ → E}
    (h : LB S L ψ) (hS : 0 ≤ S) (hL : 0 ≤ L) (hα0 : 0 < α) (hα1 : α < 1) (s t : ℝ) :
    ‖ψ s - ψ t‖ ≤ L ^ α * (2 * S) ^ (1 - α) * ‖gpt f s - gpt f t‖ ^ α := by
  set D := ‖gpt f s - gpt f t‖
  have hD : |s - t| ≤ D := abs_sub_le_gpt' f s t
  have h1 : ‖ψ s - ψ t‖ ≤ min (L * D) (2 * S) := by
    refine le_min ((h.2 s t).trans (by gcongr)) ?_
    refine (norm_sub_le _ _).trans ?_
    linarith [h.1 s, h.1 t]
  refine h1.trans ((min_le_rpow_mix (by positivity) (by positivity) hα0 hα1).trans (le_of_eq ?_))
  rw [Real.mul_rpow hL (by positivity)]; ring

lemma isBC0_of_LB {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) {S L α : ℝ} {ψ : ℝ → E}
    (h : LB S L ψ) (hS : 0 ≤ S) (hL : 0 ≤ L) (hα0 : 0 < α) (hα1 : α < 1) : IsBC0AlphaGam f α ψ := by
  refine ⟨?_, ⟨S, h.1⟩, ⟨L ^ α * (2 * S) ^ (1 - α), holder_of_LB f h hS hL hα0 hα1⟩⟩
  refine LipschitzWith.continuous (K := Real.toNNReal L) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  rw [dist_eq_norm, Real.coe_toNNReal _ hL, Real.dist_eq]; exact h.2 s t

lemma supNorm_le {E : Type*} [NormedAddCommGroup E] {ψ : ℝ → E} {S : ℝ} (h : ∀ s, ‖ψ s‖ ≤ S) :
    supNormGam ψ ≤ S := ciSup_le h

lemma supNorm_nonneg {E : Type*} [NormedAddCommGroup E] (ψ : ℝ → E) : 0 ≤ supNormGam ψ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma holderNorm0_le {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) {S L α : ℝ} {ψ : ℝ → E}
    (h : LB S L ψ) (hS : 0 ≤ S) (hL : 0 ≤ L) (hα0 : 0 < α) (hα1 : α < 1) :
    holderNorm0 f α ψ ≤ S + L ^ α * (2 * S) ^ (1 - α) := by
  unfold holderNorm0
  refine add_le_add (supNorm_le h.1) ?_
  haveI : Nonempty {p : ℝ × ℝ // p.1 ≠ p.2} := ⟨⟨(0, 1), by norm_num⟩⟩
  refine ciSup_le fun p => ?_
  have hD : 0 < ‖gpt f p.1.1 - gpt f p.1.2‖ :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr p.2)) (abs_sub_le_gpt' f _ _)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hD _)]
  exact holder_of_LB f h hS hL hα0 hα1 _ _

lemma holderNorm0_nonneg {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (α : ℝ) (ψ : ℝ → E) :
    0 ≤ holderNorm0 f α ψ := by
  unfold holderNorm0
  exact add_nonneg (supNorm_nonneg ψ) (Real.iSup_nonneg fun p => by positivity)


lemma coord_le_R2 (y : R2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;> positivity

/-- points of `D⁺` keep a positive distance from `Γ` -/
lemma dist_gamma (f : ℝ → ℝ) (Lf : ℝ) (hLf : 0 ≤ Lf) (hlip : ∀ s t, |f s - f t| ≤ Lf * |s - t|)
    (y : R2) (hy : f (y 0) < y 1) : ∀ s, (y 1 - f (y 0)) / (1 + Lf) ≤ ‖gpt f s - y‖ := by
  intro s
  set d := (y 1 - f (y 0)) / (1 + Lf) with hd
  have hd0 : 0 < d := div_pos (by linarith) (by linarith)
  have h0 : |s - y 0| ≤ ‖gpt f s - y‖ := by
    have := coord_le_R2 (gpt f s - y) 0; simpa [gpt, pt] using this
  have h1 : |f s - y 1| ≤ ‖gpt f s - y‖ := by
    have := coord_le_R2 (gpt f s - y) 1; simpa [gpt, pt] using this
  by_cases hs : d ≤ |s - y 0|
  · linarith
  · push_neg at hs
    have := hlip s (y 0)
    have hfd : |f s - f (y 0)| ≤ Lf * d := this.trans (by gcongr)
    have hdd : d * (1 + Lf) = y 1 - f (y 0) := by rw [hd]; field_simp
    rw [abs_le] at hfd
    have : d ≤ |f s - y 1| := by rw [abs_sub_comm, abs_of_pos (by nlinarith)]; nlinarith
    linarith

lemma hasDerivAt_gpt (f : ℝ → ℝ) (hd : Differentiable ℝ f) (s : ℝ) :
    HasDerivAt (gpt f) (pt 1 (deriv f s)) s := by
  have e : gpt f = fun s => s • (pt 1 0 : R2) + f s • (pt 0 1 : R2) := by
    funext s; ext i; fin_cases i <;> simp [gpt, pt]
  rw [e]
  have := ((hasDerivAt_id s).smul_const (pt 1 0 : R2)).add ((hd s).hasDerivAt.smul_const (pt 0 1 : R2))
  refine this.congr_deriv ?_
  ext i; fin_cases i <;> simp [pt]

lemma norm_pt1 (a : ℝ) : ‖(pt 1 a : R2)‖ ≤ 1 + |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [pt, Real.norm_eq_abs, sq_abs]
  simp
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg a, sq_abs a]

/-- Lipschitz composition with a function whose derivative is bounded by one -/
lemma lip_comp_one (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hb : ∀ x, |g' x| ≤ 1)
    (x y : ℝ) : |g x - g y| ≤ |x - y| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (fun z _ => (hg z).hasDerivWithinAt) (C := 1) (fun z _ => by rw [Real.norm_eq_abs]; exact hb z)
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

lemma g1_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => (1 + x ^ 2)⁻¹) (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have := h.inv (by positivity)
  refine this.congr_deriv ?_; ring

lemma g1_bound (x : ℝ) : |-(2 * x) / (1 + x ^ 2) ^ 2| ≤ 1 := by
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2), div_le_one (by positivity)]
  rw [abs_mul, abs_two]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x, sq_nonneg x]

lemma g2_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => x * (1 + x ^ 2)⁻¹) ((1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have := (hasDerivAt_id x).mul (g1_deriv x)
  refine this.congr_deriv ?_
  have : (1 + x ^ 2) ≠ 0 := by positivity
  simp only [id]
  field_simp; ring

lemma g2_bound (x : ℝ) : |(1 - x ^ 2) / (1 + x ^ 2) ^ 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2), div_le_one (by positivity)]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]

lemma sqrt1_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have := h.sqrt (by positivity)
  refine this.congr_deriv ?_
  have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  field_simp

lemma g3_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => x * (Real.sqrt (1 + x ^ 2))⁻¹) ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹ x := by
  have hs : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  have hss : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have := (hasDerivAt_id x).mul ((sqrt1_deriv x).inv hs.ne')
  refine this.congr_deriv ?_
  simp only [id, Pi.inv_apply, one_mul]
  field_simp
  linear_combination hss

lemma g3_bound (x : ℝ) : |((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹| ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hs)

lemma g4_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => -(Real.sqrt (1 + x ^ 2))⁻¹) (x / (Real.sqrt (1 + x ^ 2)) ^ 3) x := by
  have hs : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  have := ((sqrt1_deriv x).inv hs.ne').neg
  refine this.congr_deriv ?_
  field_simp

lemma g4_bound (x : ℝ) : |x / (Real.sqrt (1 + x ^ 2)) ^ 3| ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have hx : |x| ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt (1 + x ^ 2) ^ 3),
    div_le_one (by positivity)]
  calc |x| ≤ Real.sqrt (1 + x ^ 2) := hx
    _ ≤ Real.sqrt (1 + x ^ 2) ^ 3 := by
        calc Real.sqrt (1 + x ^ 2) = Real.sqrt (1 + x ^ 2) ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ hs (by norm_num)


noncomputable def eF (k : ℝ) (f : ℝ → ℝ) (y : R2) (i : Fin 2) (s : ℝ) : ℂ :=
  Qp1 k (‖gpt f s - y‖ ^ 2) * (((gpt f s - y) i : ℝ) : ℂ)

noncomputable def P0F (k : ℝ) (f : ℝ → ℝ) (y : R2) (s : ℝ) : ℂ := Qp k (‖gpt f s - y‖ ^ 2)

lemma LB_vec {S1 L1 S2 L2 : ℝ} {c1 c2 : ℝ → ℂ} (h1 : LB S1 L1 c1) (h2 : LB S2 L2 c2) :
    LB (S1 + S2) (L1 + L2) (fun s => (!₂[c1 s, c2 s] : EuclideanSpace ℂ (Fin 2))) := by
  have key : ∀ a b : ℂ, ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [WithLp.toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg a, norm_nonneg b]
  refine ⟨fun s => (key _ _).trans (add_le_add (h1.1 s) (h2.1 s)), fun s t => ?_⟩
  have e : (!₂[c1 s, c2 s] : EuclideanSpace ℂ (Fin 2)) - !₂[c1 t, c2 t] = !₂[c1 s - c1 t, c2 s - c2 t] := by
    ext i; fin_cases i <;> simp
  rw [e]
  refine (key _ _).trans ?_
  have := h1.2 s t; have := h2.2 s t; nlinarith [abs_nonneg (s - t)]

section pieces
variable (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (Cd : ℝ)
  (hCd : ∀ t, |deriv f t| ≤ Cd) (d B : ℝ) (hd0 : 0 < d) (hB0 : 0 ≤ B)
  (hB : ∀ t : ℝ, d ^ 2 ≤ t →
      ‖Qp k t‖ ≤ B ∧ Real.sqrt t * ‖Qp1 k t‖ ≤ B ∧ ‖Qp1 k t‖ ≤ B ∧ t * ‖Qp2 k t‖ ≤ B)
  (y : R2) (hy : ∀ s, d ≤ ‖gpt f s - y‖)
include hd hCd hd0 hB0 hB hy

lemma eF_LB (i : Fin 2) : LB B (3 * B * (1 + |Cd|)) (eF k f y i) := by
  have hpath : ∀ a b, a ≤ b → ‖eF k f y i b - eF k f y i a‖ ≤ 3 * B * (1 + |Cd|) * (b - a) := by
    intro a b hab
    exact (path_bound k d B hd0 hB0 hB (fun l => gpt f l - y) (fun l => pt 1 (deriv f l)) a b
      (1 + |Cd|) hab (fun l _ => (hasDerivAt_gpt f hd l).sub_const y) (fun l _ => hy l)
      (fun l _ => (norm_pt1 _).trans (by linarith [(hCd l).trans (le_abs_self Cd)]))).2 i
  refine ⟨fun s => ?_, fun s t => ?_⟩
  · unfold eF
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw := coord_le_R2 (gpt f s - y) i
    have h2 := (hB _ (pow_le_pow_left₀ hd0.le (hy s) 2)).2.1
    rw [Real.sqrt_sq (norm_nonneg _)] at h2
    calc ‖Qp1 k (‖gpt f s - y‖ ^ 2)‖ * |(gpt f s - y) i| ≤ ‖Qp1 k (‖gpt f s - y‖ ^ 2)‖ * ‖gpt f s - y‖ := by
          gcongr
      _ ≤ B := by rw [mul_comm]; exact h2
  · rcases le_total t s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h : 0 ≤ s - t)]; exact hpath t s h
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h : s - t ≤ 0)]
      have := hpath s t h; linarith

lemma P0F_LB : LB B (2 * B * (1 + |Cd|)) (P0F k f y) := by
  have hpath : ∀ a b, a ≤ b → ‖P0F k f y b - P0F k f y a‖ ≤ 2 * B * (1 + |Cd|) * (b - a) := by
    intro a b hab
    exact (path_bound k d B hd0 hB0 hB (fun l => gpt f l - y) (fun l => pt 1 (deriv f l)) a b
      (1 + |Cd|) hab (fun l _ => (hasDerivAt_gpt f hd l).sub_const y) (fun l _ => hy l)
      (fun l _ => (norm_pt1 _).trans (by linarith [(hCd l).trans (le_abs_self Cd)]))).1
  refine ⟨fun s => (hB _ (pow_le_pow_left₀ hd0.le (hy s) 2)).1, fun s t => ?_⟩
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h : 0 ≤ s - t)]; exact hpath t s h
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h : s - t ≤ 0)]
    have := hpath s t h; linarith
end pieces

lemma gpt_ne (f : ℝ → ℝ) (y : R2) (d : ℝ) (hd0 : 0 < d) (hy : ∀ s, d ≤ ‖gpt f s - y‖) (s : ℝ) :
    gpt f s ≠ y := fun h => by have := hy s; rw [h, sub_self, norm_zero] at this; linarith

lemma data1_eq (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (y : R2) (d : ℝ) (hd0 : 0 < d)
    (hy : ∀ s, d ≤ ‖gpt f s - y‖) (s : ℝ) :
    (incData f (pointSource k y)).1 s = -P0F k f y s := by
  simp only [incData, pointSource, P0F]
  rw [phi_eq_Qp k hk _ _ (gpt_ne f y d hd0 hy s)]

lemma data1_hasDeriv (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (y : R2) (d : ℝ)
    (hd0 : 0 < d) (hy : ∀ s, d ≤ ‖gpt f s - y‖) (s : ℝ) :
    HasDerivAt (fun s => (incData f (pointSource k y)).1 s)
      (-(2 * (eF k f y 0 s + ((deriv f s : ℝ) : ℂ) * eF k f y 1 s))) s := by
  have hne := gpt_ne f y d hd0 hy s
  have hD := (hasFDerivAt_phi_Qp k hk y (gpt f s) hne).comp_hasDerivAt s (hasDerivAt_gpt f hd s)
  have h2 := hD.neg
  simp only [incData, pointSource]
  refine h2.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, innerSL_apply_apply, eF]
  simp [pt, gpt, inner, Fin.sum_univ_two]
  push_cast; ring

lemma data2_eq (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (y : R2) (d : ℝ) (hd0 : 0 < d)
    (hy : ∀ s, d ≤ ‖gpt f s - y‖) (s : ℝ) :
    (incData f (pointSource k y)).2 s =
      -(2 * (((normal f s) 0 : ℝ) * eF k f y 0 s + ((normal f s) 1 : ℝ) * eF k f y 1 s)) := by
  have hne := gpt_ne f y d hd0 hy s
  simp only [incData]
  rw [show pointSource k y = fun x => Phi k x y from rfl, fderiv_phi_apply k hk y (gpt f s) hne]
  simp [eF, inner, Fin.sum_univ_two]
  push_cast; ring


section reals
variable (f : ℝ → ℝ) (Cd H : ℝ) (hCd : ∀ t, |deriv f t| ≤ Cd) (hH : ∀ s t, |deriv f s - deriv f t| ≤ H * |s - t|)
include hCd hH

lemma LB_fd : LB |Cd| |H| (fun s => ((deriv f s : ℝ) : ℂ)) :=
  LB.ofReal ⟨fun s => by rw [Real.norm_eq_abs]; exact (hCd s).trans (le_abs_self _),
    fun s t => by rw [Real.norm_eq_abs]; exact (hH s t).trans (by gcongr; exact le_abs_self H)⟩

lemma LB_comp (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hb : ∀ x, |g' x| ≤ 1)
    (hgb : ∀ x, |g x| ≤ 1) : LB 1 |H| (fun s => ((g (deriv f s) : ℝ) : ℂ)) :=
  LB.ofReal ⟨fun s => by rw [Real.norm_eq_abs]; exact hgb _, fun s t => by
    rw [Real.norm_eq_abs]
    refine (lip_comp_one g g' hg hb _ _).trans ((hH s t).trans (by gcongr; exact le_abs_self H))⟩
end reals

lemma g1_abs (x : ℝ) : |(1 + x ^ 2)⁻¹| ≤ 1 := by
  rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

lemma g2_abs (x : ℝ) : |x * (1 + x ^ 2)⁻¹| ≤ 1 := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + x ^ 2)), ← div_eq_mul_inv,
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x]

lemma g3_abs (x : ℝ) : |x * (Real.sqrt (1 + x ^ 2))⁻¹| ≤ 1 := by
  have hs : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs), ← div_eq_mul_inv, div_le_one hs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

lemma g4_abs (x : ℝ) : |-(Real.sqrt (1 + x ^ 2))⁻¹| ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  rw [abs_neg, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hs

lemma normal0_eq (f : ℝ → ℝ) (s : ℝ) :
    (normal f s) 0 = deriv f s * (Real.sqrt (1 + deriv f s ^ 2))⁻¹ := by
  simp [normal, arcDen, pt]; ring

lemma normal1_eq (f : ℝ → ℝ) (s : ℝ) :
    (normal f s) 1 = -(Real.sqrt (1 + deriv f s ^ 2))⁻¹ := by
  simp [normal, arcDen, pt]

/-- variation of the profile pieces when the source moves -/
lemma piece_vary (k : ℝ) (f : ℝ → ℝ) (d0 B : ℝ) (hd0 : 0 < d0) (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, (d0 / 2) ^ 2 ≤ t →
      ‖Qp k t‖ ≤ B ∧ Real.sqrt t * ‖Qp1 k t‖ ≤ B ∧ ‖Qp1 k t‖ ≤ B ∧ t * ‖Qp2 k t‖ ≤ B)
    (y0 : R2) (hy0 : ∀ s, d0 ≤ ‖gpt f s - y0‖) (y : R2) (hyy : ‖y - y0‖ ≤ d0 / 2) (s : ℝ) :
    ‖P0F k f y0 s - P0F k f y s‖ ≤ 2 * B * ‖y - y0‖ ∧
      ∀ i, ‖eF k f y0 i s - eF k f y i s‖ ≤ 3 * B * ‖y - y0‖ := by
  set w : ℝ → R2 := fun l => gpt f s - (y0 + l • (y - y0))
  have hw : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt w (-(y - y0)) l := fun l _ => by
    have := (((hasDerivAt_id l).smul_const (y - y0)).const_add y0).const_sub (gpt f s)
    simpa using this
  have hdist : ∀ l ∈ Icc (0 : ℝ) 1, d0 / 2 ≤ ‖w l‖ := fun l hl => by
    have e : w l = (gpt f s - y0) - l • (y - y0) := by simp only [w]; abel
    rw [e]
    have h1 := norm_sub_norm_le (gpt f s - y0) (l • (y - y0))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl.1] at h1
    have : l * ‖y - y0‖ ≤ d0 / 2 := by nlinarith [hl.2, norm_nonneg (y - y0)]
    linarith [hy0 s]
  have hP := path_bound k (d0 / 2) B (by positivity) hB0 hB w (fun _ => -(y - y0)) 0 1 ‖y - y0‖
    zero_le_one hw hdist (fun l _ => by rw [norm_neg])
  have hw0 : w 0 = gpt f s - y0 := by simp [w]
  have hw1 : w 1 = gpt f s - y := by simp [w]
  rw [hw0, hw1] at hP
  refine ⟨?_, fun i => ?_⟩
  · have := hP.1; rw [norm_sub_rev] at this; simpa [P0F] using this
  · have := hP.2 i; rw [norm_sub_rev] at this; simpa [eF] using this

lemma combine_LB (Cd H : ℝ) (fd a b n0 n1 D0 D1 : ℝ → ℂ) (S L : ℝ) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hfd : LB |Cd| |H| fd) (ha : LB 1 |H| a) (hb : LB 1 |H| b) (hn0 : LB 1 |H| n0)
    (hn1 : LB 1 |H| n1) (hD0 : LB S L D0) (hD1 : LB S L D1) :
    LB (8 * (1 + |Cd|) * (1 + |H|) * S) (8 * (1 + |Cd|) * (1 + |H|) * (S + L))
      (fun s => (!₂[(2 * (D0 s + fd s * D1 s)) * a s, (2 * (D0 s + fd s * D1 s)) * b s] :
        EuclideanSpace ℂ (Fin 2))) ∧
    LB (8 * (1 + |Cd|) * (1 + |H|) * S) (8 * (1 + |Cd|) * (1 + |H|) * (S + L))
      (fun s => 2 * (n0 s * D0 s + n1 s * D1 s)) := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hc := abs_nonneg Cd; have hh := abs_nonneg H
  have hG := ((hD0.add (hfd.mul hD1 hc hS)).const_mul 2)
  rw [h2] at hG
  have hSG : 0 ≤ 2 * (S + |Cd| * S) := by positivity
  have hv := LB_vec (hG.mul ha hSG zero_le_one) (hG.mul hb hSG zero_le_one)
  have hN := ((hn0.mul hD0 zero_le_one hS).add (hn1.mul hD1 zero_le_one hS)).const_mul 2
  rw [h2] at hN
  have p1 := mul_nonneg hc hS; have p2 := mul_nonneg hh hS; have p3 := mul_nonneg hc hL
  have p4 := mul_nonneg hh hL; have p5 := mul_nonneg (mul_nonneg hc hh) hS
  have p6 := mul_nonneg (mul_nonneg hc hh) hL
  refine ⟨hv.mono ?_ ?_, hN.mono ?_ ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

lemma assemble (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (Cd H : ℝ)
    (hCd : ∀ t, |deriv f t| ≤ Cd) (hH : ∀ s t, |deriv f s - deriv f t| ≤ H * |s - t|)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (y y0 : R2) (d : ℝ) (hd0 : 0 < d)
    (hy : ∀ s, d ≤ ‖gpt f s - y‖) (hy0 : ∀ s, d ≤ ‖gpt f s - y0‖) (S L : ℝ) (hS : 0 ≤ S)
    (hL : 0 ≤ L) (hD : ∀ i, LB S L (fun s => eF k f y0 i s - eF k f y i s))
    (hP : LB S L (fun s => P0F k f y0 s - P0F k f y s)) :
    IsBC1AlphaGam f α (fun s => (incData f (pointSource k y)).1 s - (incData f (pointSource k y0)).1 s) ∧
    IsBC0AlphaGam f α (fun s => (incData f (pointSource k y)).2 s - (incData f (pointSource k y0)).2 s) ∧
    holderNorm1 f α
        (fun s => (incData f (pointSource k y)).1 s - (incData f (pointSource k y0)).1 s) +
      holderNorm0 f α
        (fun s => (incData f (pointSource k y)).2 s - (incData f (pointSource k y0)).2 s) ≤
      S + 2 * (8 * (1 + |Cd|) * (1 + |H|) * S + (8 * (1 + |Cd|) * (1 + |H|) * (S + L)) ^ α *
        (2 * (8 * (1 + |Cd|) * (1 + |H|) * S)) ^ (1 - α)) := by
  set K := 8 * (1 + |Cd|) * (1 + |H|) with hK
  have hK0 : 0 ≤ K := by positivity
  set fd : ℝ → ℂ := fun s => ((deriv f s : ℝ) : ℂ)
  set a : ℝ → ℂ := fun s => (((1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ)
  set b : ℝ → ℂ := fun s => ((deriv f s * (1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ)
  set n0 : ℝ → ℂ := fun s => ((deriv f s * (Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ)
  set n1 : ℝ → ℂ := fun s => ((-(Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ)
  have hfd : LB |Cd| |H| fd := LB_fd f Cd H hCd hH
  have ha : LB 1 |H| a := LB_comp f Cd H hCd hH _ _ g1_deriv g1_bound g1_abs
  have hb : LB 1 |H| b := LB_comp f Cd H hCd hH _ _ g2_deriv g2_bound g2_abs
  have hn0 : LB 1 |H| n0 := LB_comp f Cd H hCd hH _ _ g3_deriv g3_bound g3_abs
  have hn1 : LB 1 |H| n1 := LB_comp f Cd H hCd hH _ _ g4_deriv g4_bound g4_abs
  obtain ⟨hv, hN⟩ := combine_LB Cd H fd a b n0 n1 _ _ S L hS hL hfd ha hb hn0 hn1 (hD 0) (hD 1)
  set φ1 := fun s => (incData f (pointSource k y)).1 s - (incData f (pointSource k y0)).1 s
  set φ2 := fun s => (incData f (pointSource k y)).2 s - (incData f (pointSource k y0)).2 s
  have hφ1 : φ1 = fun s => P0F k f y0 s - P0F k f y s := by
    funext s; simp only [φ1]; rw [data1_eq k hk f y d hd0 hy, data1_eq k hk f y0 d hd0 hy0]; ring
  have hder : ∀ s, HasDerivAt φ1 (2 * ((eF k f y0 0 s - eF k f y 0 s) +
      fd s * (eF k f y0 1 s - eF k f y 1 s))) s := fun s => by
    have := (data1_hasDeriv k hk f hd y d hd0 hy s).sub (data1_hasDeriv k hk f hd y0 d hd0 hy0 s)
    refine this.congr_deriv ?_; simp only [fd]; ring
  have hsg : surfGrad f φ1 = fun s => (!₂[(2 * ((eF k f y0 0 s - eF k f y 0 s) +
      fd s * (eF k f y0 1 s - eF k f y 1 s))) * a s, (2 * ((eF k f y0 0 s - eF k f y 0 s) +
      fd s * (eF k f y0 1 s - eF k f y 1 s))) * b s] : EuclideanSpace ℂ (Fin 2)) := by
    funext s; simp only [surfGrad, (hder s).deriv, a, b, fd]
    push_cast; rw [div_eq_mul_inv, mul_div_assoc, div_eq_mul_inv]
  have hφ2 : φ2 = fun s => 2 * (n0 s * (eF k f y0 0 s - eF k f y 0 s) +
      n1 s * (eF k f y0 1 s - eF k f y 1 s)) := by
    funext s; simp only [φ2, n0, n1]
    rw [data2_eq k hk f y d hd0 hy, data2_eq k hk f y0 d hd0 hy0, normal0_eq, normal1_eq]; ring
  have hdiff : Differentiable ℝ φ1 := fun s => (hder s).differentiableAt
  have hKS : 0 ≤ K * S := mul_nonneg hK0 hS
  have hKL : 0 ≤ K * (S + L) := mul_nonneg hK0 (add_nonneg hS hL)
  refine ⟨⟨⟨hdiff.continuous, S, fun s => by rw [hφ1]; exact hP.1 s⟩, hdiff, ?_⟩, ?_, ?_⟩
  · rw [hsg]; exact isBC0_of_LB f hv hKS hKL hα0 hα1
  · rw [hφ2]; exact isBC0_of_LB f hN hKS hKL hα0 hα1
  · unfold holderNorm1
    have e1 : supNormGam φ1 ≤ S := supNorm_le (fun s => by rw [hφ1]; exact hP.1 s)
    have e2 := holderNorm0_le f hv hKS hKL hα0 hα1
    have e3 := holderNorm0_le f hN hKS hKL hα0 hα1
    rw [← hsg] at e2; rw [← hφ2] at e3
    linarith

lemma dist_shift (f : ℝ → ℝ) (y0 y : R2) (d0 : ℝ) (hy0 : ∀ s, d0 ≤ ‖gpt f s - y0‖)
    (hyy : ‖y - y0‖ ≤ d0 / 2) (s : ℝ) : d0 / 2 ≤ ‖gpt f s - y‖ := by
  have e : gpt f s - y = (gpt f s - y0) - (y - y0) := by abel
  rw [e]; have := norm_sub_norm_le (gpt f s - y0) (y - y0); linarith [hy0 s]

theorem incData_point_continuous_sol (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (y0 : R2) (hy0 : y0 ∈ Dplus f) :
    (∀ y ∈ Dplus f,
      IsBC1AlphaGam f α (fun s => (incData f (pointSource k y)).1 s - (incData f (pointSource k y0)).1 s) ∧
      IsBC0AlphaGam f α (fun s => (incData f (pointSource k y)).2 s - (incData f (pointSource k y0)).2 s)) ∧
    Tendsto (fun y => holderNorm1 f α
        (fun s => (incData f (pointSource k y)).1 s - (incData f (pointSource k y0)).1 s) +
      holderNorm0 f α
        (fun s => (incData f (pointSource k y)).2 s - (incData f (pointSource k y0)).2 s)) (𝓝 y0) (𝓝 0) := by
  obtain ⟨hd, -, -, ⟨Cd, hCd⟩, ⟨H, hH'⟩⟩ := hf
  have hH : ∀ s t, |deriv f s - deriv f t| ≤ H * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hH' s t
  have hlip : ∀ s t, |f s - f t| ≤ |Cd| * |s - t| := fun s t => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
      (fun z _ => (hd z).hasDerivAt.hasDerivWithinAt) (C := |Cd|)
      (fun z _ => by rw [Real.norm_eq_abs]; exact (hCd z).trans (le_abs_self _))
      (mem_univ t) (mem_univ s)
    simpa [Real.norm_eq_abs] using this
  have hc := abs_nonneg Cd
  have dpos : ∀ y ∈ Dplus f, 0 < (y 1 - f (y 0)) / (1 + |Cd|) := fun y hy =>
    div_pos (sub_pos.mpr hy) (by positivity)
  have ddist : ∀ y ∈ Dplus f, ∀ s, (y 1 - f (y 0)) / (1 + |Cd|) ≤ ‖gpt f s - y‖ :=
    fun y hy => dist_gamma f |Cd| hc hlip y hy
  set d0 := (y0 1 - f (y0 0)) / (1 + |Cd|)
  have hd0 : 0 < d0 := dpos y0 hy0
  have hy0d := ddist y0 hy0
  refine ⟨fun y hy => ?_, ?_⟩
  · set dy := (y 1 - f (y 0)) / (1 + |Cd|)
    set d := min dy d0
    have hdp : 0 < d := lt_min (dpos y hy) hd0
    have h1 : ∀ s, d ≤ ‖gpt f s - y‖ := fun s => (min_le_left _ _).trans (ddist y hy s)
    have h2 : ∀ s, d ≤ ‖gpt f s - y0‖ := fun s => (min_le_right _ _).trans (hy0d s)
    obtain ⟨B, hB0, hB⟩ := prof_bounds k hk d hdp
    have hL0 : 0 ≤ 6 * B * (1 + |Cd|) := by positivity
    have A := assemble k hk f hd Cd H hCd hH α hα0 hα1 y y0 d hdp h1 h2 (2 * B)
      (6 * B * (1 + |Cd|)) (by positivity) hL0
      (fun i => ((eF_LB k f hd Cd hCd d B hdp hB0 hB y0 h2 i).sub
        (eF_LB k f hd Cd hCd d B hdp hB0 hB y h1 i)).mono (by linarith) (by linarith))
      (((P0F_LB k f hd Cd hCd d B hdp hB0 hB y0 h2).sub
        (P0F_LB k f hd Cd hCd d B hdp hB0 hB y h1)).mono (by linarith) (by nlinarith))
    exact ⟨A.1, A.2.1⟩
  · obtain ⟨B, hB0, hB⟩ := prof_bounds k hk (d0 / 2) (by positivity)
    set K := 8 * (1 + |Cd|) * (1 + |H|)
    set L := 6 * B * (1 + |Cd|)
    have hL0 : 0 ≤ L := by positivity
    set F : ℝ → ℝ := fun e => 3 * B * e + 2 * (K * (3 * B * e) + (K * (3 * B * e + L)) ^ α *
      (2 * (K * (3 * B * e))) ^ (1 - α))
    have hF : Continuous F := by
      have c1 : Continuous fun x : ℝ => x ^ α := Real.continuous_rpow_const hα0.le
      have c2 : Continuous fun x : ℝ => x ^ (1 - α) := Real.continuous_rpow_const (by linarith)
      simp only [F]; fun_prop
    have hF0 : F 0 = 0 := by
      simp only [F]; rw [show (1 - α) = (1 - α) from rfl]
      simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
    have hT : Tendsto (fun y : R2 => F ‖y - y0‖) (𝓝 y0) (𝓝 0) := by
      rw [← hF0]; exact (hF.tendsto 0).comp (by simpa using tendsto_norm_sub_self y0)
    have hy0' : ∀ s, d0 / 2 ≤ ‖gpt f s - y0‖ := fun s => by linarith [hy0d s]
    have hd2 : (0 : ℝ) < d0 / 2 := by positivity
    refine squeeze_zero' (Eventually.of_forall fun y => ?_) ?_ hT
    · unfold holderNorm1
      exact add_nonneg (add_nonneg (supNorm_nonneg _) (holderNorm0_nonneg _ _ _))
        (holderNorm0_nonneg _ _ _)
    · filter_upwards [Metric.closedBall_mem_nhds y0 hd2] with y hyb
      rw [Metric.mem_closedBall, dist_eq_norm] at hyb
      have h1 : ∀ s, d0 / 2 ≤ ‖gpt f s - y‖ := dist_shift f y0 y d0 hy0d hyb
      have hv := piece_vary k f d0 B hd0 hB0 hB y0 hy0d y hyb
      have hn := norm_nonneg (y - y0)
      have A := assemble k hk f hd Cd H hCd hH α hα0 hα1 y y0 (d0 / 2) hd2 h1 hy0' (3 * B * ‖y - y0‖)
        L (by positivity) hL0
        (fun i => ⟨fun s => (hv s).2 i, fun s t =>
          (((eF_LB k f hd Cd hCd _ B hd2 hB0 hB y0 hy0' i).sub
            (eF_LB k f hd Cd hCd _ B hd2 hB0 hB y h1 i)).2 s t).trans
            (le_of_eq (by simp only [L]; ring))⟩)
        ⟨fun s => (hv s).1.trans (by nlinarith), fun s t =>
          (((P0F_LB k f hd Cd hCd _ B hd2 hB0 hB y0 hy0').sub
            (P0F_LB k f hd Cd hCd _ B hd2 hB0 hB y h1)).2 s t).trans
            (mul_le_mul_of_nonneg_right (by simp only [L]; nlinarith) (abs_nonneg _))⟩
      exact A.2.2


lemma abs_sub_le_gpt (f : ℝ → ℝ) (s t : ℝ) : |s - t| ≤ ‖gpt f s - gpt f t‖ := by
  have h := EuclideanSpace.norm_sq_eq (gpt f s - gpt f t)
  rw [Fin.sum_univ_two] at h
  have e0 : (gpt f s - gpt f t) 0 = s - t := by simp [gpt, pt]
  rw [e0] at h
  have h0 : |s - t| ^ 2 ≤ ‖gpt f s - gpt f t‖ ^ 2 := by
    rw [h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖(gpt f s - gpt f t) 1‖]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp h0

/-- Lipschitz at short range plus bounded gives `1/2`-Hölder in the distance on `Γ`. -/
lemma holder_of_lip {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (φ : ℝ → E)
    (hc : Continuous φ) (B : ℝ) (hB : ∀ s, ‖φ s‖ ≤ B) (ρ L : ℝ) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hlip : ∀ s t, ‖gpt f s - gpt f t‖ < ρ → ‖φ s - φ t‖ ≤ L * ‖gpt f s - gpt f t‖) :
    IsBC0AlphaGam f (1 / 2) φ := by
  refine ⟨hc, ⟨B, hB⟩, L * Real.sqrt ρ + 2 * B / Real.sqrt ρ, fun s t => ?_⟩
  set r := ‖gpt f s - gpt f t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  rw [← Real.sqrt_eq_rpow]
  have hsr := Real.sqrt_nonneg r
  rcases lt_or_ge r ρ with h | h
  · calc ‖φ s - φ t‖ ≤ L * r := hlip s t h
      _ = L * (Real.sqrt r * Real.sqrt r) := by rw [Real.mul_self_sqrt hr0]
      _ ≤ L * (Real.sqrt ρ * Real.sqrt r) := by
          gcongr
      _ ≤ (L * Real.sqrt ρ + 2 * B / Real.sqrt ρ) * Real.sqrt r := by
          have : 0 ≤ 2 * B / Real.sqrt ρ * Real.sqrt r := by positivity
          nlinarith
  · have h1 : ‖φ s - φ t‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hB s, hB t])
    have h2 : Real.sqrt ρ ≤ Real.sqrt r := Real.sqrt_le_sqrt h
    have h3 : 2 * B ≤ 2 * B / Real.sqrt ρ * Real.sqrt r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsρ]; nlinarith
    have : 0 ≤ L * Real.sqrt ρ * Real.sqrt r := by positivity
    nlinarith

/-- Products of bounded Hölder functions are bounded Hölder. -/
lemma IsBC0AlphaGam.mul (f : ℝ → ℝ) (α : ℝ) {φ ψ : ℝ → ℂ} (hφ : IsBC0AlphaGam f α φ)
    (hψ : IsBC0AlphaGam f α ψ) : IsBC0AlphaGam f α (fun s => φ s * ψ s) := by
  obtain ⟨hc1, ⟨B1, hB1⟩, H1, hH1⟩ := hφ
  obtain ⟨hc2, ⟨B2, hB2⟩, H2, hH2⟩ := hψ
  have hB10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have hB20 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  refine ⟨hc1.mul hc2, ⟨B1 * B2, fun s => ?_⟩, B1 * H2 + B2 * H1, fun s t => ?_⟩
  · rw [norm_mul]; exact mul_le_mul (hB1 s) (hB2 s) (norm_nonneg _) hB10
  · have e : φ s * ψ s - φ t * ψ t = φ s * (ψ s - ψ t) + ψ t * (φ s - φ t) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hr := Real.rpow_nonneg (norm_nonneg (gpt f s - gpt f t)) α
    calc ‖φ s‖ * ‖ψ s - ψ t‖ + ‖ψ t‖ * ‖φ s - φ t‖ ≤
        B1 * (H2 * ‖gpt f s - gpt f t‖ ^ α) + B2 * (H1 * ‖gpt f s - gpt f t‖ ^ α) := by
          gcongr
          · exact hB1 s
          · exact hH2 s t
          · exact hB2 t
          · exact hH1 s t
      _ = _ := by ring

lemma IsBC0AlphaGam.add (f : ℝ → ℝ) (α : ℝ) {E : Type*} [NormedAddCommGroup E] {φ ψ : ℝ → E}
    (hφ : IsBC0AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    IsBC0AlphaGam f α (fun s => φ s + ψ s) := by
  obtain ⟨hc1, ⟨B1, hB1⟩, H1, hH1⟩ := hφ
  obtain ⟨hc2, ⟨B2, hB2⟩, H2, hH2⟩ := hψ
  refine ⟨hc1.add hc2, ⟨B1 + B2, fun s => (norm_add_le _ _).trans (add_le_add (hB1 s) (hB2 s))⟩,
    H1 + H2, fun s t => ?_⟩
  have e : φ s + ψ s - (φ t + ψ t) = (φ s - φ t) + (ψ s - ψ t) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [hH1 s t, hH2 s t])

lemma IsBC0AlphaGam.neg (f : ℝ → ℝ) (α : ℝ) {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E}
    (hφ : IsBC0AlphaGam f α φ) : IsBC0AlphaGam f α (fun s => -φ s) := by
  obtain ⟨hc1, ⟨B1, hB1⟩, H1, hH1⟩ := hφ
  refine ⟨hc1.neg, ⟨B1, fun s => by rw [norm_neg]; exact hB1 s⟩, H1, fun s t => ?_⟩
  rw [show -φ s - -φ t = -(φ s - φ t) by abel, norm_neg]; exact hH1 s t


section radial
variable (G1 G2 G3 : ℝ → ℝ) (z ν : R2)

noncomputable def pD (x : R2) : ℝ := 2 * G1 (‖x - z‖ ^ 2) * @inner ℝ R2 _ (x - z) ν

noncomputable def vD (e : R2) (x : R2) : ℝ :=
  4 * G2 (‖x - z‖ ^ 2) * @inner ℝ R2 _ (x - z) ν * @inner ℝ R2 _ (x - z) e +
    2 * G1 (‖x - z‖ ^ 2) * @inner ℝ R2 _ ν e

lemma hasFDerivAt_N (x : R2) :
    HasFDerivAt (fun y : R2 => ‖y - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x :=
  (((hasFDerivAt_id x).sub_const z).norm_sq).congr_fderiv (by ext v; simp)

lemma hasFDerivAt_inner_sub (p x : R2) :
    HasFDerivAt (fun y : R2 => @inner ℝ R2 _ (y - p) ν) (innerSL ℝ ν) x := by
  have h := ((innerSL ℝ ν).hasFDerivAt (x := x - p)).comp x ((hasFDerivAt_id x).sub_const p)
  refine (h.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq ?_
  filter_upwards with y
  simp [real_inner_comm]

lemma pD_hasFDerivAt (hd1 : ∀ t, 0 < t → HasDerivAt G1 (G2 t) t) (x : R2) (hx : x ≠ z) :
    ∃ L : R2 →L[ℝ] ℝ, HasFDerivAt (pD G1 z ν) L x ∧ ∀ e, L e = vD G1 G2 z ν e x := by
  have hN0 : 0 < ‖x - z‖ ^ 2 := by
    have : x - z ≠ 0 := sub_ne_zero.mpr hx
    positivity
  have h1 := (hd1 _ hN0).comp_hasFDerivAt x (hasFDerivAt_N z x)
  have h2 := ((h1.const_mul 2).mul (hasFDerivAt_inner_sub ν z x))
  refine ⟨_, h2, fun e => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, vD, Function.comp_def]
  rw [real_inner_comm e ν]
  ring

lemma vD_hasFDerivAt (hd1 : ∀ t, 0 < t → HasDerivAt G1 (G2 t) t)
    (hd2 : ∀ t, 0 < t → HasDerivAt G2 (G3 t) t) (e x : R2) (hx : x ≠ z) :
    ∃ L : R2 →L[ℝ] ℝ, HasFDerivAt (vD G1 G2 z ν e) L x ∧ ∀ h, L h =
      8 * G3 (‖x - z‖ ^ 2) * @inner ℝ R2 _ (x - z) h * @inner ℝ R2 _ (x - z) ν *
        @inner ℝ R2 _ (x - z) e +
      4 * G2 (‖x - z‖ ^ 2) * (@inner ℝ R2 _ h ν * @inner ℝ R2 _ (x - z) e +
        @inner ℝ R2 _ (x - z) ν * @inner ℝ R2 _ h e) +
      4 * G2 (‖x - z‖ ^ 2) * @inner ℝ R2 _ (x - z) h * @inner ℝ R2 _ ν e := by
  have hN0 : 0 < ‖x - z‖ ^ 2 := by
    have : x - z ≠ 0 := sub_ne_zero.mpr hx
    positivity
  have hg2 := (hd2 _ hN0).comp_hasFDerivAt x (hasFDerivAt_N z x)
  have hg1 := (hd1 _ hN0).comp_hasFDerivAt x (hasFDerivAt_N z x)
  have hA := (((hg2.const_mul 4).mul (hasFDerivAt_inner_sub ν z x)).mul
    (hasFDerivAt_inner_sub e z x))
  have hB := (hg1.const_mul 2).mul_const (@inner ℝ R2 _ ν e)
  refine ⟨_, hA.add hB, fun h => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, Function.comp_def, Pi.mul_apply]
  rw [real_inner_comm h ν, real_inner_comm h e]
  ring

end radial


/-- A real function with bounded derivative on `{|x - z| > d/2}`, restricted to `Γ`, is
`1/2`-Hölder when `Γ` stays at distance `≥ d` from `z`. -/
lemma gamma_holder (f : ℝ → ℝ) (hfc : Continuous f) (z : R2) (d : ℝ) (hd : 0 < d)
    (hΓ : ∀ s, d ≤ ‖gpt f s - z‖) (u : R2 → ℝ) (L : R2 → (R2 →L[ℝ] ℝ)) (B K : ℝ) (hK : 0 ≤ K)
    (hu : ∀ x, d / 2 < ‖x - z‖ → HasFDerivAt u (L x) x ∧ ‖L x‖ ≤ K ∧ |u x| ≤ B) :
    IsBC0AlphaGam f (1 / 2) (fun s => ((u (gpt f s) : ℝ) : ℂ)) := by
  have hgc : Continuous (gpt f) := by
    unfold gpt pt
    fun_prop
  have hO : ∀ s, d / 2 < ‖gpt f s - z‖ := fun s => by linarith [hΓ s]
  refine holder_of_lip f _ ?_ B (fun s => ?_) (d / 2) K (by positivity) hK fun s t hst => ?_
  · refine Complex.continuous_ofReal.comp ?_
    rw [continuous_iff_continuousAt]
    intro s
    exact ((hu _ (hO s)).1.continuousAt).comp hgc.continuousAt
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (hu _ (hO s)).2.2
  · rw [← Complex.ofReal_sub, Complex.norm_real]
    have hball : ∀ y ∈ ball (gpt f s) (d / 2), d / 2 < ‖y - z‖ := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_sub_norm_le (gpt f s - z) (gpt f s - y)
      have e : gpt f s - z - (gpt f s - y) = y - z := by abel
      rw [e] at this
      have h2 : ‖gpt f s - y‖ = ‖y - gpt f s‖ := norm_sub_rev _ _
      linarith [hΓ s]
    have hmv := (convex_ball (gpt f s) (d / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := u) (f' := L) (C := K)
      (fun y hy => (hu y (hball y hy)).1.hasFDerivWithinAt)
      (fun y hy => (hu y (hball y hy)).2.1)
      (mem_ball_self (by positivity : 0 < d / 2))
      (by rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub]; exact hst)
    rw [norm_sub_rev (u (gpt f s)), norm_sub_rev (gpt f s)]
    exact hmv

/-- weighted bounds on the radial factors give bounds for `pD`, `vD` and the derivative of `vD`. -/
lemma radial_dipole_bounds (G1 G2 G3 : ℝ → ℝ) (z ν e : R2) (d : ℝ) (hd : 0 < d)
    (M1 M2 M3 : ℝ) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3)
    (hd1 : ∀ t, 0 < t → HasDerivAt G1 (G2 t) t) (hd2 : ∀ t, 0 < t → HasDerivAt G2 (G3 t) t)
    (B1 : ∀ t, (d / 2) ^ 2 ≤ t → |G1 t| * Real.sqrt t ≤ M1)
    (B2 : ∀ t, (d / 2) ^ 2 ≤ t → |G2 t| * t ≤ M2)
    (B3 : ∀ t, (d / 2) ^ 2 ≤ t → |G3 t| * (t * Real.sqrt t) ≤ M3) :
    ∀ x, d / 2 < ‖x - z‖ →
      |pD G1 z ν x| ≤ 2 * M1 * ‖ν‖ ∧
      |vD G1 G2 z ν e x| ≤ (4 * M2 + 2 * M1 / (d / 2)) * (‖ν‖ * ‖e‖) ∧
      ∃ L : R2 →L[ℝ] ℝ, HasFDerivAt (vD G1 G2 z ν e) L x ∧
        ‖L‖ ≤ (8 * M3 + 12 * M2 / (d / 2)) * (‖ν‖ * ‖e‖) := by
  intro x hx
  set r := ‖x - z‖ with hr
  have hr0 : 0 < r := by linarith
  have hxz : x ≠ z := fun h => by rw [h, sub_self, norm_zero] at hr; linarith
  have ht : (d / 2) ^ 2 ≤ r ^ 2 := by gcongr
  have hsq : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr0.le
  have b1 := B1 _ ht; have b2 := B2 _ ht; have b3 := B3 _ ht
  rw [hsq] at b1 b3
  have hG1 : |G1 (r ^ 2)| ≤ M1 / (d / 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc |G1 (r ^ 2)| * (d / 2) ≤ |G1 (r ^ 2)| * r := by gcongr
      _ ≤ M1 := b1
  have hG2r : |G2 (r ^ 2)| * r ≤ M2 / (d / 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc |G2 (r ^ 2)| * r * (d / 2) ≤ |G2 (r ^ 2)| * r * r := by gcongr
      _ = |G2 (r ^ 2)| * r ^ 2 := by ring
      _ ≤ M2 := b2
  have hin := fun (a : R2) => abs_real_inner_le_norm (x - z) a
  have hνe := abs_real_inner_le_norm ν e
  have hν := norm_nonneg ν
  have he := norm_nonneg e
  refine ⟨?_, ?_, ?_⟩
  · simp only [pD]
    rw [abs_mul, abs_mul, abs_two]
    have := hin ν
    calc 2 * |G1 (‖x - z‖ ^ 2)| * |@inner ℝ R2 _ (x - z) ν| ≤ 2 * |G1 (r ^ 2)| * (r * ‖ν‖) := by
          gcongr
      _ = 2 * (|G1 (r ^ 2)| * r) * ‖ν‖ := by ring
      _ ≤ 2 * M1 * ‖ν‖ := by gcongr
  · simp only [vD]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_two]
    have h1 := hin ν; have h2 := hin e
    calc 4 * |G2 (‖x - z‖ ^ 2)| * |@inner ℝ R2 _ (x - z) ν| * |@inner ℝ R2 _ (x - z) e| +
          2 * |G1 (‖x - z‖ ^ 2)| * |@inner ℝ R2 _ ν e|
        ≤ 4 * |G2 (r ^ 2)| * (r * ‖ν‖) * (r * ‖e‖) + 2 * (M1 / (d / 2)) * (‖ν‖ * ‖e‖) := by
          gcongr
      _ = 4 * (|G2 (r ^ 2)| * r ^ 2) * (‖ν‖ * ‖e‖) + 2 * (M1 / (d / 2)) * (‖ν‖ * ‖e‖) := by ring
      _ ≤ 4 * M2 * (‖ν‖ * ‖e‖) + 2 * (M1 / (d / 2)) * (‖ν‖ * ‖e‖) := by gcongr
      _ = _ := by ring
  · obtain ⟨L, hL, hLf⟩ := vD_hasFDerivAt G1 G2 G3 z ν hd1 hd2 e x hxz
    refine ⟨L, hL, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_⟩
    rw [hLf h, Real.norm_eq_abs]
    have h1 := hin h; have h2 := hin ν; have h3 := hin e
    have h4 := abs_real_inner_le_norm h ν; have h5 := abs_real_inner_le_norm h e
    have hh := norm_nonneg h
    have hsplit : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine (hsplit _ _ _).trans ?_
    rw [show (8 * M3 + 12 * M2 / (d / 2)) * (‖ν‖ * ‖e‖) * ‖h‖ =
      8 * M3 * (‖ν‖ * ‖e‖) * ‖h‖ + 8 * (M2 / (d / 2)) * (‖ν‖ * ‖e‖) * ‖h‖ +
        4 * (M2 / (d / 2)) * (‖ν‖ * ‖e‖) * ‖h‖ by ring]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
      calc 8 * |G3 (‖x - z‖ ^ 2)| * |@inner ℝ R2 _ (x - z) h| * |@inner ℝ R2 _ (x - z) ν| *
            |@inner ℝ R2 _ (x - z) e| ≤ 8 * |G3 (r ^ 2)| * (r * ‖h‖) * (r * ‖ν‖) * (r * ‖e‖) := by
            gcongr
        _ = 8 * (|G3 (r ^ 2)| * (r ^ 2 * r)) * (‖ν‖ * ‖e‖) * ‖h‖ := by ring
        _ ≤ 8 * M3 * (‖ν‖ * ‖e‖) * ‖h‖ := by gcongr
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
      rw [abs_mul, abs_mul]
      calc 4 * |G2 (‖x - z‖ ^ 2)| * (|@inner ℝ R2 _ h ν| * |@inner ℝ R2 _ (x - z) e| +
            |@inner ℝ R2 _ (x - z) ν| * |@inner ℝ R2 _ h e|)
          ≤ 4 * |G2 (r ^ 2)| * ((‖h‖ * ‖ν‖) * (r * ‖e‖) + (r * ‖ν‖) * (‖h‖ * ‖e‖)) := by gcongr
        _ = 8 * (|G2 (r ^ 2)| * r) * (‖ν‖ * ‖e‖) * ‖h‖ := by ring
        _ ≤ 8 * (M2 / (d / 2)) * (‖ν‖ * ‖e‖) * ‖h‖ := by gcongr
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      calc 4 * |G2 (‖x - z‖ ^ 2)| * |@inner ℝ R2 _ (x - z) h| * |@inner ℝ R2 _ ν e|
          ≤ 4 * |G2 (r ^ 2)| * (r * ‖h‖) * (‖ν‖ * ‖e‖) := by gcongr
        _ = 4 * (|G2 (r ^ 2)| * r) * (‖ν‖ * ‖e‖) * ‖h‖ := by ring
        _ ≤ 4 * (M2 / (d / 2)) * (‖ν‖ * ‖e‖) * ‖h‖ := by gcongr


/-- higher radial derivatives from the Bessel ODE, with weighted bounds -/
lemma profile_higher (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A) (t0 : ℝ) (ht0 : 0 < t0)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t) (hG1 : ∀ t, 0 < t → DifferentiableAt ℝ G1 t)
    (hode : ∀ t, 0 < t → HasDerivAt (fun t => t * G1 t) (-A * G t) t) :
    ∃ M1 M2 M3 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧ 0 ≤ M3 ∧
      (∀ t, 0 < t → HasDerivAt G1 ((-A * G t - G1 t) / t) t) ∧
      (∀ t, 0 < t → HasDerivAt (fun t => (-A * G t - G1 t) / t)
        ((-A * G1 t - 2 * ((-A * G t - G1 t) / t)) / t) t) ∧
      (∀ t, t0 ≤ t → |G1 t| * Real.sqrt t ≤ M1) ∧
      (∀ t, t0 ≤ t → |(-A * G t - G1 t) / t| * t ≤ M2) ∧
      (∀ t, t0 ≤ t → |(-A * G1 t - 2 * ((-A * G t - G1 t) / t)) / t| * (t * Real.sqrt t) ≤ M3) := by
  obtain ⟨M, hM⟩ := energy_bound G G1 A hA t0 ht0 hG hG1 hode
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t0 le_rfl).1
  have hs0 : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0
  have hD1 : ∀ t, 0 < t → HasDerivAt G1 ((-A * G t - G1 t) / t) t := by
    intro t ht
    have hg := (hG1 t ht).hasDerivAt
    have hrel : -A * G t = G1 t + t * deriv G1 t := by
      have := (hasDerivAt_id t).mul hg
      simp only [id, one_mul] at this
      exact (hode t ht).unique this
    refine hg.congr_deriv ?_
    field_simp
    linarith
  set M2 := A * M + M / Real.sqrt t0
  refine ⟨M, M2, A * M + 2 * (M2 / Real.sqrt t0), hM0, by positivity, by positivity, hD1, ?_,
    fun t ht => (hM t ht).2, ?_, ?_⟩
  · intro t ht
    have h := (((hG t ht).const_mul (-A)).sub (hD1 t ht)).div (hasDerivAt_id t) ht.ne'
    refine h.congr_deriv ?_
    simp only [id, Pi.sub_apply]
    field_simp
    ring
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ht0 ht
    obtain ⟨h1, h2⟩ := hM t ht
    have hst : Real.sqrt t0 ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have hG1b : |G1 t| ≤ M / Real.sqrt t0 := by
      rw [le_div_iff₀ hs0]
      exact (mul_le_mul_of_nonneg_left hst (abs_nonneg _)).trans h2
    rw [abs_div, abs_of_pos htp, div_mul_cancel₀ _ htp.ne']
    calc |-A * G t - G1 t| ≤ A * |G t| + |G1 t| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_pos hA]
      _ ≤ A * M + M / Real.sqrt t0 := by gcongr
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ht0 ht
    obtain ⟨h1, h2⟩ := hM t ht
    have hst : Real.sqrt t0 ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have hsp : 0 < Real.sqrt t := Real.sqrt_pos.mpr htp
    have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htp.le
    have hG1b : |G1 t| ≤ M / Real.sqrt t0 := by
      rw [le_div_iff₀ hs0]
      exact (mul_le_mul_of_nonneg_left hst (abs_nonneg _)).trans h2
    have hG2t : |(-A * G t - G1 t) / t| * t ≤ M2 := by
      rw [abs_div, abs_of_pos htp, div_mul_cancel₀ _ htp.ne']
      calc |-A * G t - G1 t| ≤ A * |G t| + |G1 t| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_neg, abs_of_pos hA]
        _ ≤ A * M + M / Real.sqrt t0 := by gcongr
    have hG2s : |(-A * G t - G1 t) / t| * Real.sqrt t ≤ M2 / Real.sqrt t0 := by
      rw [le_div_iff₀ hs0]
      calc |(-A * G t - G1 t) / t| * Real.sqrt t * Real.sqrt t0 ≤
          |(-A * G t - G1 t) / t| * Real.sqrt t * Real.sqrt t := by gcongr
        _ = |(-A * G t - G1 t) / t| * t := by rw [mul_assoc, hss]
        _ ≤ M2 := hG2t
    rw [abs_div, abs_of_pos htp]
    calc |-A * G1 t - 2 * ((-A * G t - G1 t) / t)| / t * (t * Real.sqrt t)
        = |-A * G1 t - 2 * ((-A * G t - G1 t) / t)| * Real.sqrt t := by field_simp
      _ ≤ (A * |G1 t| + 2 * |(-A * G t - G1 t) / t|) * Real.sqrt t := by
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hA, abs_two]
      _ = A * (|G1 t| * Real.sqrt t) + 2 * (|(-A * G t - G1 t) / t| * Real.sqrt t) := by ring
      _ ≤ A * M + 2 * (M2 / Real.sqrt t0) := by gcongr


lemma gamma_holder' (f : ℝ → ℝ) (hfc : Continuous f) (z : R2) (d : ℝ) (hd : 0 < d)
    (hΓ : ∀ s, d ≤ ‖gpt f s - z‖) (u : R2 → ℝ) (B K : ℝ) (hK : 0 ≤ K)
    (hu : ∀ x, d / 2 < ‖x - z‖ → |u x| ≤ B ∧ ∃ L : R2 →L[ℝ] ℝ, HasFDerivAt u L x ∧ ‖L‖ ≤ K) :
    IsBC0AlphaGam f (1 / 2) (fun s => ((u (gpt f s) : ℝ) : ℂ)) := by
  classical
  let L : R2 → (R2 →L[ℝ] ℝ) := fun x =>
    if h : d / 2 < ‖x - z‖ then ((hu x h).2).choose else 0
  refine gamma_holder f hfc z d hd hΓ u L B K hK fun x hx => ?_
  have e : L x = ((hu x hx).2).choose := by simp [L, hx]
  rw [e]
  exact ⟨((hu x hx).2).choose_spec.1, ((hu x hx).2).choose_spec.2, (hu x hx).1⟩

lemma holder_const (f : ℝ → ℝ) (α : ℝ) (c : ℂ) : IsBC0AlphaGam f α (fun _ => c) :=
  ⟨continuous_const, ⟨‖c‖, fun _ => le_rfl⟩, 0, fun s t => by simp⟩

lemma holder_vec2 (f : ℝ → ℝ) (α : ℝ) {a b : ℝ → ℂ} (ha : IsBC0AlphaGam f α a)
    (hb : IsBC0AlphaGam f α b) :
    IsBC0AlphaGam f α (fun s => (!₂[a s, b s] : EuclideanSpace ℂ (Fin 2))) := by
  obtain ⟨hc1, ⟨B1, hB1⟩, H1, hH1⟩ := ha
  obtain ⟨hc2, ⟨B2, hB2⟩, H2, hH2⟩ := hb
  have hnorm : ∀ x y : ℂ, ‖(!₂[x, y] : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖x‖ + ‖y‖ := by
    intro x y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, PiLp.toLp_apply]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg x, norm_nonneg y]
  refine ⟨?_, ⟨B1 + B2, fun s => (hnorm _ _).trans (add_le_add (hB1 s) (hB2 s))⟩, H1 + H2,
    fun s t => ?_⟩
  · have : Continuous fun s => (WithLp.toLp 2 ![a s, b s] : EuclideanSpace ℂ (Fin 2)) := by
      refine (PiLp.continuous_toLp 2 _).comp ?_
      refine continuous_pi fun i => ?_
      fin_cases i <;> simpa
    exact this
  · have e : (!₂[a s, b s] : EuclideanSpace ℂ (Fin 2)) - !₂[a t, b t] = !₂[a s - a t, b s - b t] := by
      ext i; fin_cases i <;> simp
    rw [e]
    refine (hnorm _ _).trans ?_
    linarith [hH1 s t, hH2 s t]

lemma inv_sq_lip (a b : ℝ) : |(1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹| ≤ 2 * |a - b| := by
  have ha : 0 < 1 + a ^ 2 := by positivity
  have hb : 0 < 1 + b ^ 2 := by positivity
  rw [inv_sub_inv ha.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha hb),
    div_le_iff₀ (mul_pos ha hb)]
  have e : 1 + b ^ 2 - (1 + a ^ 2) = (b - a) * (b + a) := by ring
  rw [e, abs_mul, abs_sub_comm]
  have h1 : |b + a| ≤ 2 * ((1 + a ^ 2) * (1 + b ^ 2)) := by
    have := abs_add_le b a
    have hb' : |b| ≤ 1 + b ^ 2 := by nlinarith [abs_nonneg b, sq_abs b]
    have ha' : |a| ≤ 1 + a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
    nlinarith [mul_pos ha hb]
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (a - b))
  linarith

lemma inv_sqrt_lip (a b : ℝ) :
    |(Real.sqrt (1 + a ^ 2))⁻¹ - (Real.sqrt (1 + b ^ 2))⁻¹| ≤ |a - b| := by
  set p := Real.sqrt (1 + a ^ 2)
  set q := Real.sqrt (1 + b ^ 2)
  have hp1 : 1 ≤ p := by rw [Real.one_le_sqrt]; nlinarith [sq_nonneg a]
  have hq1 : 1 ≤ q := by rw [Real.one_le_sqrt]; nlinarith [sq_nonneg b]
  have hp2 : p ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hpa : |a| ≤ p := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hqb : |b| ≤ q := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  rw [inv_sub_inv hp0.ne' hq0.ne', abs_div, abs_of_pos (mul_pos hp0 hq0),
    div_le_iff₀ (mul_pos hp0 hq0)]
  have hqp : (q - p) * (q + p) = (b - a) * (b + a) := by nlinarith
  have hsum : |b + a| ≤ q + p := (abs_add_le b a).trans (by linarith)
  have hqp' : |q - p| * (q + p) = |a - b| * |b + a| := by
    rw [← abs_of_pos (by linarith : (0:ℝ) < q + p), ← abs_mul, hqp, abs_mul,
      abs_sub_comm b a]
  have h1 : |q - p| ≤ |a - b| := by
    have := mul_le_mul_of_nonneg_left hsum (abs_nonneg (a - b))
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0:ℝ) < q + p)
    linarith
  have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hp1 hq1) (abs_nonneg (a - b))
  linarith


noncomputable def βk (k : ℝ) : ℂ := Complex.I / 4 -
  (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)

lemma phi_loc (k : ℝ) (hk : 0 < k) (z y : R2) (hy : y ≠ z) :
    Phi k y z = ((Rt (k ^ 2 / 4) (‖y - z‖ ^ 2) : ℝ) : ℂ) +
      βk k * ((Jt (k ^ 2 / 4) (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
  rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
  simp only [bF, Rt, Jt, ell, βk]
  have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
  rw [htq, ← Qs_eq]
  push_cast
  ring

/-- the dipole as a combination of two real radial dipoles -/
lemma dipole_loc (k : ℝ) (hk : 0 < k) (z ν x : R2) (hx : x ≠ z) :
    dipoleSource k z ν x = ((pD (R1t (k ^ 2 / 4)) z ν x : ℝ) : ℂ) +
      βk k * ((pD (J1t (k ^ 2 / 4)) z ν x : ℝ) : ℂ) := by
  set A := k ^ 2 / 4
  have hloc : (fun y => Phi k y z) =ᶠ[𝓝 x]
      fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + βk k * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact phi_loc k hk z y hy
  have hN0 : 0 < ‖x - z‖ ^ 2 := by
    have : x - z ≠ 0 := sub_ne_zero.mpr hx
    positivity
  have hR := (hasDerivAt_Rt A _ hN0.ne').comp_hasFDerivAt x (hasFDerivAt_N z x)
  have hJ := (hasDerivAt_Jt A (‖x - z‖ ^ 2)).comp_hasFDerivAt x (hasFDerivAt_N z x)
  have hs := (Complex.ofRealCLM.hasFDerivAt.comp x hR).add
    ((Complex.ofRealCLM.hasFDerivAt.comp x hJ).const_mul (βk k))
  unfold dipoleSource
  rw [hloc.fderiv_eq, HasFDerivAt.fderiv (f := fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) +
    βk k * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) hs]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul,
    innerSL_apply_apply, Nat.cast_ofNat, pD, Function.comp_def]
  push_cast
  ring

/-- derivative of the dipole away from `z` -/
lemma dipole_hasFDerivAt (k : ℝ) (hk : 0 < k) (z ν x : R2) (hx : x ≠ z) :
    ∃ D : R2 →L[ℝ] ℂ, HasFDerivAt (dipoleSource k z ν) D x ∧ ∀ e, D e =
      ((vD (R1t (k ^ 2 / 4)) (fun t => (-(k ^ 2 / 4) * Rt (k ^ 2 / 4) t - R1t (k ^ 2 / 4) t) / t)
        z ν e x : ℝ) : ℂ) +
      βk k * ((vD (J1t (k ^ 2 / 4)) (fun t => (-(k ^ 2 / 4) * Jt (k ^ 2 / 4) t - J1t (k ^ 2 / 4) t) / t)
        z ν e x : ℝ) : ℂ) := by
  set A := k ^ 2 / 4
  have hA : 0 < A := by positivity
  obtain ⟨-, -, -, -, -, -, hR2, -, -, -, -⟩ := profile_higher (Rt A) (R1t A) A hA 1 one_pos
    (fun t ht => hasDerivAt_Rt A t ht.ne') (fun t ht => R1t_diff A t ht) (fun t ht => ode_Rt A t ht)
  obtain ⟨-, -, -, -, -, -, hJ2, -, -, -, -⟩ := profile_higher (Jt A) (J1t A) A hA 1 one_pos
    (fun t _ => hasDerivAt_Jt A t) (fun t _ => J1t_diff A t) (fun t _ => ode_Jt A t)
  obtain ⟨LR, hLR, hLRe⟩ := pD_hasFDerivAt (R1t A) _ z ν hR2 x hx
  obtain ⟨LJ, hLJ, hLJe⟩ := pD_hasFDerivAt (J1t A) _ z ν hJ2 x hx
  have hs := (Complex.ofRealCLM.hasFDerivAt.comp x hLR).add
    ((Complex.ofRealCLM.hasFDerivAt.comp x hLJ).const_mul (βk k))
  have hev : dipoleSource k z ν =ᶠ[𝓝 x] fun y => ((pD (R1t A) z ν y : ℝ) : ℂ) +
      βk k * ((pD (J1t A) z ν y : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact dipole_loc k hk z ν y hy
  refine ⟨_, hs.congr_of_eventuallyEq hev, fun e => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, hLRe, hLJe]


/-- regularity on the region `‖w‖ ≥ d`: bounded, differentiable, bounded derivative -/
def Reg (d B : ℝ) (φ : R2 → ℂ) : Prop :=
  ∀ w : R2, d ≤ ‖w‖ → ‖φ w‖ ≤ B ∧ DifferentiableAt ℝ φ w ∧ ‖fderiv ℝ φ w‖ ≤ B

lemma Reg.mono {d d' B : ℝ} {φ : R2 → ℂ} (h : Reg d B φ) (hd : d ≤ d') : Reg d' B φ :=
  fun w hw => h w (hd.trans hw)

lemma path_mvt (φ : R2 → ℂ) (d B : ℝ) (hφ : Reg d B φ)
    (w w' : ℝ → R2) (a b M : ℝ) (hab : a ≤ b)
    (hw : ∀ l ∈ Icc a b, HasDerivAt w (w' l) l) (hdist : ∀ l ∈ Icc a b, d ≤ ‖w l‖)
    (hM : ∀ l ∈ Icc a b, ‖w' l‖ ≤ M) :
    ‖φ (w b) - φ (w a)‖ ≤ B * M * (b - a) := by
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun l => φ (w l))
    (f' := fun l => fderiv ℝ φ (w l) (w' l)) (C := B * M)
    (fun l hl => (((hφ _ (hdist l hl)).2.1.hasFDerivAt).comp_hasDerivAt l (hw l hl)).hasDerivWithinAt)
    (fun l hl => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hφ _ (hdist l hl)).2.2
      (hM l hl) (norm_nonneg _) ((norm_nonneg _).trans (hφ _ (hdist l hl)).2.2)))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using this

lemma Reg_LB (f : ℝ → ℝ) (hd : Differentiable ℝ f) (Cd : ℝ) (hCd : ∀ t, |deriv f t| ≤ Cd)
    (φ : R2 → ℂ) (d B : ℝ) (hφ : Reg d B φ) (y : R2) (hy : ∀ s, d ≤ ‖gpt f s - y‖) :
    LB B (B * (1 + |Cd|)) (fun s => φ (gpt f s - y)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hφ _ (hy 0)).1
  have key : ∀ a b, a ≤ b → ‖φ (gpt f b - y) - φ (gpt f a - y)‖ ≤ B * (1 + |Cd|) * (b - a) :=
    fun a b hab => path_mvt φ d B hφ (fun l => gpt f l - y) (fun l => pt 1 (deriv f l)) a b
      (1 + |Cd|) hab (fun l _ => (hasDerivAt_gpt f hd l).sub_const y) (fun l _ => hy l)
      (fun l _ => (norm_pt1 _).trans (by linarith [(hCd l).trans (le_abs_self Cd)]))
  refine ⟨fun s => (hφ _ (hy s)).1, fun s t => ?_⟩
  rcases le_total s t with h | h
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h)]
    exact (key s t h).trans (le_of_eq (by ring))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact key t s h

lemma Reg_vary (f : ℝ → ℝ) (φ : R2 → ℂ) (d0 B : ℝ) (hφ : Reg (d0 / 2) B φ)
    (y0 : R2) (hy0 : ∀ s, d0 ≤ ‖gpt f s - y0‖) (y : R2) (hyy : ‖y - y0‖ ≤ d0 / 2) (s : ℝ) :
    ‖φ (gpt f s - y0) - φ (gpt f s - y)‖ ≤ B * ‖y - y0‖ := by
  have hw : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt (fun l : ℝ => gpt f s - (y0 + l • (y - y0)))
      (-(y - y0)) l := fun l _ => by
    have := (((hasDerivAt_id l).smul_const (y - y0)).const_add y0).const_sub (gpt f s)
    simpa using this
  have hdist : ∀ l ∈ Icc (0 : ℝ) 1, d0 / 2 ≤ ‖gpt f s - (y0 + l • (y - y0))‖ := fun l hl => by
    have e : gpt f s - (y0 + l • (y - y0)) = (gpt f s - y0) - l • (y - y0) := by abel
    rw [e]
    have h1 := norm_sub_norm_le (gpt f s - y0) (l • (y - y0))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl.1] at h1
    have : l * ‖y - y0‖ ≤ d0 / 2 := by nlinarith [hl.2, norm_nonneg (y - y0)]
    linarith [hy0 s]
  have := path_mvt φ (d0 / 2) B hφ _ _ 0 1 ‖y - y0‖ zero_le_one hw hdist (fun l _ => by rw [norm_neg])
  rw [norm_sub_rev] at this; simpa using this

lemma combine_LB1 (Cd H : ℝ) (fd a b n0 n1 D0 D1 : ℝ → ℂ) (S L : ℝ) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hfd : LB |Cd| |H| fd) (ha : LB 1 |H| a) (hb : LB 1 |H| b) (hn0 : LB 1 |H| n0)
    (hn1 : LB 1 |H| n1) (hD0 : LB S L D0) (hD1 : LB S L D1) :
    LB (8 * (1 + |Cd|) * (1 + |H|) * S) (8 * (1 + |Cd|) * (1 + |H|) * (S + L))
      (fun s => (!₂[(D0 s + fd s * D1 s) * a s, (D0 s + fd s * D1 s) * b s] :
        EuclideanSpace ℂ (Fin 2))) ∧
    LB (8 * (1 + |Cd|) * (1 + |H|) * S) (8 * (1 + |Cd|) * (1 + |H|) * (S + L))
      (fun s => n0 s * D0 s + n1 s * D1 s) := by
  have hc := abs_nonneg Cd; have hh := abs_nonneg H
  have hG := hD0.add (hfd.mul hD1 hc hS)
  have hSG : 0 ≤ S + |Cd| * S := by positivity
  have hv := LB_vec (hG.mul ha hSG zero_le_one) (hG.mul hb hSG zero_le_one)
  have hN := (hn0.mul hD0 zero_le_one hS).add (hn1.mul hD1 zero_le_one hS)
  have p1 := mul_nonneg hc hS; have p2 := mul_nonneg hh hS; have p3 := mul_nonneg hc hL
  have p4 := mul_nonneg hh hL; have p5 := mul_nonneg (mul_nonneg hc hh) hS
  have p6 := mul_nonneg (mul_nonneg hc hh) hL
  refine ⟨hv.mono ?_ ?_, hN.mono ?_ ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

noncomputable abbrev ee0 : R2 := pt 1 0
noncomputable abbrev ee1 : R2 := pt 0 1

lemma pt1_decomp (a : ℝ) : pt 1 a = ee0 + a • ee1 := by
  ext i; fin_cases i <;> simp [pt]

lemma normal_decomp (f : ℝ → ℝ) (s : ℝ) :
    normal f s = (normal f s 0) • ee0 + (normal f s 1) • ee1 := by
  ext i; fin_cases i <;> simp [pt]

lemma clm_pt1 (L : R2 →L[ℝ] ℂ) (a : ℝ) : L (pt 1 a) = L ee0 + (a : ℂ) * L ee1 := by
  rw [pt1_decomp, map_add, map_smul, Complex.real_smul]

lemma clm_normal (L : R2 →L[ℝ] ℂ) (f : ℝ → ℝ) (s : ℝ) :
    L (normal f s) = ((normal f s 0 : ℝ) : ℂ) * L ee0 + ((normal f s 1 : ℝ) : ℂ) * L ee1 := by
  conv_lhs => rw [normal_decomp]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]


section generic
variable (f : ℝ → ℝ) (U : R2 → ℂ) (u : R2 → R2 → ℂ)
  (hu1 : ∀ y ∈ Dplus f, ∀ s, u y (gpt f s) = U (gpt f s - y))
  (hu2 : ∀ y ∈ Dplus f, ∀ s, fderiv ℝ (u y) (gpt f s) = fderiv ℝ U (gpt f s - y))

local notation "g0" => fun w => fderiv ℝ U w ee0
local notation "g1" => fun w => fderiv ℝ U w ee1

include hu1 hu2 in
lemma assemble_gen (hd : Differentiable ℝ f) (Cd H : ℝ)
    (hCd : ∀ t, |deriv f t| ≤ Cd) (hH : ∀ s t, |deriv f s - deriv f t| ≤ H * |s - t|)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (y y0 : R2) (hyD : y ∈ Dplus f) (hy0D : y0 ∈ Dplus f)
    (d B : ℝ) (hU : Reg d B U) (hy : ∀ s, d ≤ ‖gpt f s - y‖) (S L : ℝ) (hS : 0 ≤ S)
    (hL : 0 ≤ L) (hD0 : LB S L (fun s => fderiv ℝ U (gpt f s - y0) ee0 - fderiv ℝ U (gpt f s - y) ee0))
    (hD1 : LB S L (fun s => fderiv ℝ U (gpt f s - y0) ee1 - fderiv ℝ U (gpt f s - y) ee1))
    (hP : LB S L (fun s => U (gpt f s - y0) - U (gpt f s - y)))
    (hU0 : ∀ s, DifferentiableAt ℝ U (gpt f s - y0)) :
    IsBC1AlphaGam f α (fun s => (incData f (u y)).1 s - (incData f (u y0)).1 s) ∧
    IsBC0AlphaGam f α (fun s => (incData f (u y)).2 s - (incData f (u y0)).2 s) ∧
    holderNorm1 f α (fun s => (incData f (u y)).1 s - (incData f (u y0)).1 s) +
      holderNorm0 f α (fun s => (incData f (u y)).2 s - (incData f (u y0)).2 s) ≤
      S + 2 * (8 * (1 + |Cd|) * (1 + |H|) * S + (8 * (1 + |Cd|) * (1 + |H|) * (S + L)) ^ α *
        (2 * (8 * (1 + |Cd|) * (1 + |H|) * S)) ^ (1 - α)) := by
  set K := 8 * (1 + |Cd|) * (1 + |H|) with hK
  have hK0 : 0 ≤ K := by positivity
  set fd : ℝ → ℂ := fun s => ((deriv f s : ℝ) : ℂ)
  set a : ℝ → ℂ := fun s => (((1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ)
  set b : ℝ → ℂ := fun s => ((deriv f s * (1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ)
  set n0 : ℝ → ℂ := fun s => ((deriv f s * (Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ)
  set n1 : ℝ → ℂ := fun s => ((-(Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ)
  have hfd : LB |Cd| |H| fd := LB_fd f Cd H hCd hH
  have ha : LB 1 |H| a := LB_comp f Cd H hCd hH _ _ g1_deriv g1_bound g1_abs
  have hb : LB 1 |H| b := LB_comp f Cd H hCd hH _ _ g2_deriv g2_bound g2_abs
  have hn0 : LB 1 |H| n0 := LB_comp f Cd H hCd hH _ _ g3_deriv g3_bound g3_abs
  have hn1 : LB 1 |H| n1 := LB_comp f Cd H hCd hH _ _ g4_deriv g4_bound g4_abs
  obtain ⟨hv, hN⟩ := combine_LB1 Cd H fd a b n0 n1 _ _ S L hS hL hfd ha hb hn0 hn1 hD0 hD1
  set φ1 := fun s => (incData f (u y)).1 s - (incData f (u y0)).1 s
  set φ2 := fun s => (incData f (u y)).2 s - (incData f (u y0)).2 s
  have hφ1 : φ1 = fun s => U (gpt f s - y0) - U (gpt f s - y) := by
    funext s; simp only [φ1, incData]; rw [hu1 y hyD, hu1 y0 hy0D]; ring
  have hder1 : ∀ z : R2, (∀ s, DifferentiableAt ℝ U (gpt f s - z)) → ∀ s,
      HasDerivAt (fun s => U (gpt f s - z))
        (fderiv ℝ U (gpt f s - z) ee0 + fd s * fderiv ℝ U (gpt f s - z) ee1) s := by
    intro z hz s
    have := (hz s).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_gpt f hd s).sub_const z)
    exact this.congr_deriv (clm_pt1 _ _)
  have hUy : ∀ s, DifferentiableAt ℝ U (gpt f s - y) := fun s => (hU _ (hy s)).2.1
  have hder : ∀ s, HasDerivAt φ1 ((fderiv ℝ U (gpt f s - y0) ee0 - fderiv ℝ U (gpt f s - y) ee0) +
      fd s * (fderiv ℝ U (gpt f s - y0) ee1 - fderiv ℝ U (gpt f s - y) ee1)) s := fun s => by
    rw [hφ1]
    exact ((hder1 y0 hU0 s).sub (hder1 y hUy s)).congr_deriv (by ring)
  have hsg : surfGrad f φ1 = fun s => (!₂[((fderiv ℝ U (gpt f s - y0) ee0 - fderiv ℝ U (gpt f s - y) ee0) +
      fd s * (fderiv ℝ U (gpt f s - y0) ee1 - fderiv ℝ U (gpt f s - y) ee1)) * a s,
      ((fderiv ℝ U (gpt f s - y0) ee0 - fderiv ℝ U (gpt f s - y) ee0) +
      fd s * (fderiv ℝ U (gpt f s - y0) ee1 - fderiv ℝ U (gpt f s - y) ee1)) * b s] :
        EuclideanSpace ℂ (Fin 2)) := by
    funext s; simp only [surfGrad, (hder s).deriv, a, b, fd]
    push_cast; rw [div_eq_mul_inv, mul_div_assoc, div_eq_mul_inv]
  have hφ2 : φ2 = fun s => n0 s * (fderiv ℝ U (gpt f s - y0) ee0 - fderiv ℝ U (gpt f s - y) ee0) +
      n1 s * (fderiv ℝ U (gpt f s - y0) ee1 - fderiv ℝ U (gpt f s - y) ee1) := by
    funext s; simp only [φ2, n0, n1, incData]
    rw [hu2 y hyD, hu2 y0 hy0D, clm_normal, clm_normal, normal0_eq, normal1_eq]; ring
  have hdiff : Differentiable ℝ φ1 := fun s => (hder s).differentiableAt
  have hKS : 0 ≤ K * S := mul_nonneg hK0 hS
  have hKL : 0 ≤ K * (S + L) := mul_nonneg hK0 (add_nonneg hS hL)
  refine ⟨⟨⟨hdiff.continuous, S, fun s => by rw [hφ1]; exact hP.1 s⟩, hdiff, ?_⟩, ?_, ?_⟩
  · rw [hsg]; exact isBC0_of_LB f hv hKS hKL hα0 hα1
  · rw [hφ2]; exact isBC0_of_LB f hN hKS hKL hα0 hα1
  · unfold holderNorm1
    have e1 : supNormGam φ1 ≤ S := supNorm_le (fun s => by rw [hφ1]; exact hP.1 s)
    have e2 := holderNorm0_le f hv hKS hKL hα0 hα1
    have e3 := holderNorm0_le f hN hKS hKL hα0 hα1
    rw [← hsg] at e2; rw [← hφ2] at e3
    linarith
end generic

theorem incData_cont_gen (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (U : R2 → ℂ) (u : R2 → R2 → ℂ)
    (hu1 : ∀ y ∈ Dplus f, ∀ s, u y (gpt f s) = U (gpt f s - y))
    (hu2 : ∀ y ∈ Dplus f, ∀ s, fderiv ℝ (u y) (gpt f s) = fderiv ℝ U (gpt f s - y))
    (hReg : ∀ d : ℝ, 0 < d → ∃ B : ℝ, Reg d B U ∧ Reg d B (fun w => fderiv ℝ U w ee0) ∧
      Reg d B (fun w => fderiv ℝ U w ee1))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (y0 : R2) (hy0 : y0 ∈ Dplus f) :
    (∀ y ∈ Dplus f,
      IsBC1AlphaGam f α (fun s => (incData f (u y)).1 s - (incData f (u y0)).1 s) ∧
      IsBC0AlphaGam f α (fun s => (incData f (u y)).2 s - (incData f (u y0)).2 s)) ∧
    Tendsto (fun y => holderNorm1 f α (fun s => (incData f (u y)).1 s - (incData f (u y0)).1 s) +
      holderNorm0 f α (fun s => (incData f (u y)).2 s - (incData f (u y0)).2 s)) (𝓝 y0) (𝓝 0) := by
  obtain ⟨hd, -, -, ⟨Cd, hCd⟩, ⟨H, hH'⟩⟩ := hf
  have hH : ∀ s t, |deriv f s - deriv f t| ≤ H * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hH' s t
  have hlip : ∀ s t, |f s - f t| ≤ |Cd| * |s - t| := fun s t => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
      (fun z _ => (hd z).hasDerivAt.hasDerivWithinAt) (C := |Cd|)
      (fun z _ => by rw [Real.norm_eq_abs]; exact (hCd z).trans (le_abs_self _))
      (mem_univ t) (mem_univ s)
    simpa [Real.norm_eq_abs] using this
  have hc := abs_nonneg Cd
  have dpos : ∀ y ∈ Dplus f, 0 < (y 1 - f (y 0)) / (1 + |Cd|) := fun y hy =>
    div_pos (sub_pos.mpr hy) (by positivity)
  have ddist : ∀ y ∈ Dplus f, ∀ s, (y 1 - f (y 0)) / (1 + |Cd|) ≤ ‖gpt f s - y‖ :=
    fun y hy => dist_gamma f |Cd| hc hlip y hy
  set d0 := (y0 1 - f (y0 0)) / (1 + |Cd|)
  have hd0 : 0 < d0 := dpos y0 hy0
  have hy0d := ddist y0 hy0
  refine ⟨fun y hy => ?_, ?_⟩
  · set d := min ((y 1 - f (y 0)) / (1 + |Cd|)) d0
    have hdp : 0 < d := lt_min (dpos y hy) hd0
    have h1 : ∀ s, d ≤ ‖gpt f s - y‖ := fun s => (min_le_left _ _).trans (ddist y hy s)
    have h2 : ∀ s, d ≤ ‖gpt f s - y0‖ := fun s => (min_le_right _ _).trans (hy0d s)
    obtain ⟨B, hU, hg0, hg1⟩ := hReg d hdp
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hU _ (h1 0)).1
    have A := assemble_gen f U u hu1 hu2 hd Cd H hCd hH α hα0 hα1 y y0 hy hy0 d B hU h1 (2 * B)
      (2 * B * (1 + |Cd|)) (by positivity) (by positivity)
      (((Reg_LB f hd Cd hCd _ d B hg0 y0 h2).sub (Reg_LB f hd Cd hCd _ d B hg0 y h1)).mono
        (by linarith) (by linarith))
      (((Reg_LB f hd Cd hCd _ d B hg1 y0 h2).sub (Reg_LB f hd Cd hCd _ d B hg1 y h1)).mono
        (by linarith) (by linarith))
      (((Reg_LB f hd Cd hCd _ d B hU y0 h2).sub (Reg_LB f hd Cd hCd _ d B hU y h1)).mono
        (by linarith) (by linarith))
      (fun s => (hU _ (h2 s)).2.1)
    exact ⟨A.1, A.2.1⟩
  · have hd2 : (0 : ℝ) < d0 / 2 := by positivity
    obtain ⟨B, hU, hg0, hg1⟩ := hReg (d0 / 2) hd2
    have hy0' : ∀ s, d0 / 2 ≤ ‖gpt f s - y0‖ := fun s => by linarith [hy0d s]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hU _ (hy0' 0)).1
    set K := 8 * (1 + |Cd|) * (1 + |H|)
    set L := 2 * B * (1 + |Cd|)
    have hL0 : 0 ≤ L := by positivity
    set F : ℝ → ℝ := fun e => B * e + 2 * (K * (B * e) + (K * (B * e + L)) ^ α *
      (2 * (K * (B * e))) ^ (1 - α))
    have hF : Continuous F := by
      have c1 : Continuous fun x : ℝ => x ^ α := Real.continuous_rpow_const hα0.le
      have c2 : Continuous fun x : ℝ => x ^ (1 - α) := Real.continuous_rpow_const (by linarith)
      simp only [F]; fun_prop
    have hF0 : F 0 = 0 := by
      simp only [F]
      simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
    have hT : Tendsto (fun y : R2 => F ‖y - y0‖) (𝓝 y0) (𝓝 0) := by
      rw [← hF0]; exact (hF.tendsto 0).comp (by simpa using tendsto_norm_sub_self y0)
    refine squeeze_zero' (Eventually.of_forall fun y => ?_) ?_ hT
    · unfold holderNorm1
      exact add_nonneg (add_nonneg (supNorm_nonneg _) (holderNorm0_nonneg _ _ _))
        (holderNorm0_nonneg _ _ _)
    · have hopen : IsOpen (Dplus f) := by
        have c0 : Continuous fun x : R2 => x 0 := by fun_prop
        have c1 : Continuous fun x : R2 => x 1 := by fun_prop
        exact isOpen_lt (hd.continuous.comp c0) c1
      filter_upwards [Metric.closedBall_mem_nhds y0 hd2, hopen.mem_nhds hy0] with y hyb hyD
      rw [Metric.mem_closedBall, dist_eq_norm] at hyb
      have h1 : ∀ s, d0 / 2 ≤ ‖gpt f s - y‖ := dist_shift f y0 y d0 hy0d hyb
      have mk : ∀ φ : R2 → ℂ, Reg (d0 / 2) B φ →
          LB (B * ‖y - y0‖) L (fun s => φ (gpt f s - y0) - φ (gpt f s - y)) := fun φ hφ =>
        ⟨fun s => Reg_vary f φ d0 B hφ y0 hy0d y hyb s,
          fun s t => (((Reg_LB f hd Cd hCd _ _ B hφ y0 hy0').sub
            (Reg_LB f hd Cd hCd _ _ B hφ y h1)).2 s t).trans (le_of_eq (by simp only [L]; ring))⟩
      have A := assemble_gen f U u hu1 hu2 hd Cd H hCd hH α hα0 hα1 y y0 hyD hy0 (d0 / 2) B hU h1
        (B * ‖y - y0‖) L (by positivity) hL0 (mk _ hg0) (mk _ hg1) (mk _ hU)
        (fun s => (hU _ (hy0' s)).2.1)
      exact A.2.2


lemma dip_translate (k : ℝ) (y ν : R2) :
    dipoleSource k y ν = fun x => dipoleSource k 0 ν (x - y) := by
  funext x
  have e : (fun x' => Phi k x' y) = fun x' => (fun x'' => Phi k x'' 0) (x' - y) := by
    funext x'; simp [Phi]
  unfold dipoleSource
  rw [e]
  have h := fderiv_comp_sub (𝕜 := ℝ) (f := fun x'' => Phi k x'' 0) (x := x) y
  simp only at h ⊢; rw [h]

/-- uniform bounds for one real radial dipole -/
lemma radial_pack (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t) (hG1 : ∀ t, 0 < t → DifferentiableAt ℝ G1 t)
    (hode : ∀ t, 0 < t → HasDerivAt (fun t => t * G1 t) (-A * G t) t) (ν : R2) (d : ℝ)
    (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : R2, d ≤ ‖w‖ → |pD G1 0 ν w| ≤ C ∧ ∀ e : R2,
      |vD G1 (fun t => (-A * G t - G1 t) / t) 0 ν e w| ≤ C * ‖e‖ ∧
      ∃ L : R2 →L[ℝ] ℝ, HasFDerivAt (vD G1 (fun t => (-A * G t - G1 t) / t) 0 ν e) L w ∧
        ‖L‖ ≤ C * ‖e‖ := by
  obtain ⟨M1, M2, M3, hM1, hM2, hM3, hd1, hd2, B1, B2, B3⟩ :=
    profile_higher G G1 A hA ((d / 2) ^ 2) (by positivity) hG hG1 hode
  refine ⟨(2 * M1 + (4 * M2 + 2 * M1 / (d / 2)) + (8 * M3 + 12 * M2 / (d / 2))) * (‖ν‖ + 1),
    by positivity, fun w hw => ?_⟩
  have hw' : d / 2 < ‖w - 0‖ := by rw [sub_zero]; linarith
  have hν := norm_nonneg ν
  have hpos1 : 0 ≤ 4 * M2 + 2 * M1 / (d / 2) := by positivity
  have hpos2 : 0 ≤ 8 * M3 + 12 * M2 / (d / 2) := by positivity
  refine ⟨?_, fun e => ?_⟩
  · have := (radial_dipole_bounds G1 _ _ 0 ν 0 d hd M1 M2 M3 hM1 hM2 hM3 hd1 hd2 B1 B2 B3 w hw').1
    refine this.trans ?_
    nlinarith
  · obtain ⟨-, h2, L, hL, hLb⟩ :=
      radial_dipole_bounds G1 _ _ 0 ν e d hd M1 M2 M3 hM1 hM2 hM3 hd1 hd2 B1 B2 B3 w hw'
    have he := norm_nonneg e
    refine ⟨h2.trans ?_, L, hL, hLb.trans ?_⟩
    · have : (4 * M2 + 2 * M1 / (d / 2)) * (‖ν‖ * ‖e‖) ≤
          (4 * M2 + 2 * M1 / (d / 2)) * ((‖ν‖ + 1) * ‖e‖) := by gcongr; linarith
      refine this.trans ?_
      have : 0 ≤ (‖ν‖ + 1) * ‖e‖ := by positivity
      nlinarith
    · have : (8 * M3 + 12 * M2 / (d / 2)) * (‖ν‖ * ‖e‖) ≤
          (8 * M3 + 12 * M2 / (d / 2)) * ((‖ν‖ + 1) * ‖e‖) := by gcongr; linarith
      refine this.trans ?_
      have : 0 ≤ (‖ν‖ + 1) * ‖e‖ := by positivity
      nlinarith

lemma norm_ee0 : ‖ee0‖ ≤ 1 := by simpa using norm_pt1 0
lemma norm_ee1 : ‖ee1‖ ≤ 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]

lemma clm_combo_bound (LR LJ : R2 →L[ℝ] ℝ) (c : ℂ) (a b : ℝ) (ha : ‖LR‖ ≤ a) (hb : ‖LJ‖ ≤ b) :
    ‖Complex.ofRealCLM.comp LR + c • Complex.ofRealCLM.comp LJ‖ ≤ a + ‖c‖ * b := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := (LR.le_opNorm h).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg h))
  have h2 := (LJ.le_opNorm h).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg h))
  rw [Real.norm_eq_abs] at h1 h2
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
  nlinarith [norm_nonneg h, norm_nonneg c]

lemma dip_reg (k : ℝ) (hk : 0 < k) (ν : R2) (d : ℝ) (hd : 0 < d) :
    ∃ B : ℝ, Reg d B (dipoleSource k 0 ν) ∧
      Reg d B (fun w => fderiv ℝ (dipoleSource k 0 ν) w ee0) ∧
      Reg d B (fun w => fderiv ℝ (dipoleSource k 0 ν) w ee1) := by
  have hA : 0 < k ^ 2 / 4 := by positivity
  obtain ⟨CR, hCR, hR⟩ := radial_pack (Rt (k ^ 2 / 4)) (R1t (k ^ 2 / 4)) (k ^ 2 / 4) hA
    (fun t ht => hasDerivAt_Rt _ t ht.ne') (fun t ht => R1t_diff _ t ht)
    (fun t ht => ode_Rt _ t ht) ν d hd
  obtain ⟨CJ, hCJ, hJ⟩ := radial_pack (Jt (k ^ 2 / 4)) (J1t (k ^ 2 / 4)) (k ^ 2 / 4) hA
    (fun t _ => hasDerivAt_Jt _ t) (fun t _ => J1t_diff _ t) (fun t _ => ode_Jt _ t) ν d hd
  set c := βk k
  set B := CR + ‖c‖ * CJ
  have hB0 : 0 ≤ B := by positivity
  have hne : ∀ w : R2, d ≤ ‖w‖ → w ≠ 0 := fun w hw h => by
    rw [h, norm_zero] at hw; linarith
  -- the derivative of the dipole and its norm
  have hDU : ∀ w : R2, d ≤ ‖w‖ → DifferentiableAt ℝ (dipoleSource k 0 ν) w ∧
      ‖fderiv ℝ (dipoleSource k 0 ν) w‖ ≤ B := fun w hw => by
    obtain ⟨D, hD, hDe⟩ := dipole_hasFDerivAt k hk 0 ν w (hne w hw)
    refine ⟨hD.differentiableAt, ?_⟩
    rw [hD.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun e => ?_
    rw [hDe e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := ((hR w hw).2 e).1; have h2 := ((hJ w hw).2 e).1
    have := mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
    nlinarith [norm_nonneg e, norm_nonneg c]
  have hg : ∀ e : R2, ‖e‖ ≤ 1 → Reg d B (fun w => fderiv ℝ (dipoleSource k 0 ν) w e) := by
    intro e he w hw
    obtain ⟨LR, hLR, hLRb⟩ := ((hR w hw).2 e).2
    obtain ⟨LJ, hLJ, hLJb⟩ := ((hJ w hw).2 e).2
    have hs := (Complex.ofRealCLM.hasFDerivAt.comp w hLR).add
      ((Complex.ofRealCLM.hasFDerivAt.comp w hLJ).const_mul c)
    have hev : (fun w => fderiv ℝ (dipoleSource k 0 ν) w e) =ᶠ[𝓝 w] fun w' =>
        Complex.ofRealCLM (vD (R1t (k ^ 2 / 4)) (fun t => (-(k ^ 2 / 4) * Rt (k ^ 2 / 4) t -
          R1t (k ^ 2 / 4) t) / t) 0 ν e w') +
        c * Complex.ofRealCLM (vD (J1t (k ^ 2 / 4)) (fun t => (-(k ^ 2 / 4) * Jt (k ^ 2 / 4) t -
          J1t (k ^ 2 / 4) t) / t) 0 ν e w') := by
      filter_upwards [isOpen_ne.mem_nhds (hne w hw)] with w' hw'
      obtain ⟨D', hD', hD'e⟩ := dipole_hasFDerivAt k hk 0 ν w' hw'
      rw [hD'.fderiv, hD'e]; rfl
    have hgd := hs.congr_of_eventuallyEq hev
    have hCR' : ‖LR‖ ≤ CR := hLRb.trans (by nlinarith)
    have hCJ' : ‖LJ‖ ≤ CJ := hLJb.trans (by nlinarith)
    refine ⟨?_, hgd.differentiableAt, ?_⟩
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (hDU w hw).2 he (norm_nonneg _) hB0).trans (by simp))
    · rw [hgd.fderiv]; exact clm_combo_bound LR LJ c CR CJ hCR' hCJ'
  refine ⟨B, fun w hw => ⟨?_, (hDU w hw).1, (hDU w hw).2⟩, hg _ norm_ee0, hg _ norm_ee1⟩
  rw [dipole_loc k hk 0 ν w (hne w hw)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := (hR w hw).1; have h2 := (hJ w hw).1
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
  linarith

theorem incData_dipole_continuous_sol (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (ν : R2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (y0 : R2) (hy0 : y0 ∈ Dplus f) :
    (∀ y ∈ Dplus f,
      IsBC1AlphaGam f α (fun s => (incData f (dipoleSource k y ν)).1 s - (incData f (dipoleSource k y0 ν)).1 s) ∧
      IsBC0AlphaGam f α (fun s => (incData f (dipoleSource k y ν)).2 s - (incData f (dipoleSource k y0 ν)).2 s)) ∧
    Tendsto (fun y => holderNorm1 f α
        (fun s => (incData f (dipoleSource k y ν)).1 s - (incData f (dipoleSource k y0 ν)).1 s) +
      holderNorm0 f α
        (fun s => (incData f (dipoleSource k y ν)).2 s - (incData f (dipoleSource k y0 ν)).2 s)) (𝓝 y0) (𝓝 0) := by
  refine incData_cont_gen f hf (dipoleSource k 0 ν) (fun y => dipoleSource k y ν)
    (fun y _ s => by rw [dip_translate k y ν]) (fun y _ s => ?_) (fun d hd => dip_reg k hk ν d hd)
    α hα0 hα1 y0 hy0
  rw [dip_translate k y ν]
  exact fderiv_comp_sub (𝕜 := ℝ) (f := dipoleSource k 0 ν) (x := gpt f s) y


lemma LB.neg {S L : ℝ} {a : ℝ → ℂ} (ha : LB S L a) : LB S L (fun s => -a s) :=
  ⟨fun s => by rw [norm_neg]; exact ha.1 s, fun s t => by
    rw [show -a s - -a t = -(a s - a t) by ring, norm_neg]; exact ha.2 s t⟩

lemma vD_symm (G1 G2 : ℝ → ℝ) (z ν e x : R2) : vD G1 G2 z ν e x = vD G1 G2 z e ν x := by
  unfold vD; rw [real_inner_comm ν e]; ring

lemma dip_symm (k : ℝ) (hk : 0 < k) (v e w : R2) (hw : w ≠ 0) :
    fderiv ℝ (dipoleSource k 0 v) w e = fderiv ℝ (dipoleSource k 0 e) w v := by
  obtain ⟨D1, hD1, hD1e⟩ := dipole_hasFDerivAt k hk 0 v w hw
  obtain ⟨D2, hD2, hD2e⟩ := dipole_hasFDerivAt k hk 0 e w hw
  rw [hD1.fderiv, hD2.fderiv, hD1e, hD2e, vD_symm, vD_symm (J1t _)]

/-- abstract assembly: data given through `P`, `D₀`, `D₁` -/
lemma assemble_abs (f : ℝ → ℝ) (Cd H : ℝ)
    (hCd : ∀ t, |deriv f t| ≤ Cd) (hH : ∀ s t, |deriv f s - deriv f t| ≤ H * |s - t|)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (φ1 φ2 P D0 D1 : ℝ → ℂ) (S L : ℝ) (hS : 0 ≤ S)
    (hL : 0 ≤ L) (hD0 : LB S L D0) (hD1 : LB S L D1) (hP : LB S L P)
    (h1 : ∀ s, φ1 s = -P s)
    (hder : ∀ s, HasDerivAt φ1 (-D0 s + ((deriv f s : ℝ) : ℂ) * -D1 s) s)
    (h2 : ∀ s, φ2 s = ((deriv f s * (Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ) * -D0 s +
      ((-(Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ) * -D1 s) :
    IsBC1AlphaGam f α φ1 ∧ IsBC0AlphaGam f α φ2 ∧
    holderNorm1 f α φ1 + holderNorm0 f α φ2 ≤
      S + 2 * (8 * (1 + |Cd|) * (1 + |H|) * S + (8 * (1 + |Cd|) * (1 + |H|) * (S + L)) ^ α *
        (2 * (8 * (1 + |Cd|) * (1 + |H|) * S)) ^ (1 - α)) := by
  set K := 8 * (1 + |Cd|) * (1 + |H|) with hK
  have hK0 : 0 ≤ K := by positivity
  set fd : ℝ → ℂ := fun s => ((deriv f s : ℝ) : ℂ)
  set a : ℝ → ℂ := fun s => (((1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ)
  set b : ℝ → ℂ := fun s => ((deriv f s * (1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ)
  set n0 : ℝ → ℂ := fun s => ((deriv f s * (Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ)
  set n1 : ℝ → ℂ := fun s => ((-(Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ)
  have hfd : LB |Cd| |H| fd := LB_fd f Cd H hCd hH
  have ha : LB 1 |H| a := LB_comp f Cd H hCd hH _ _ g1_deriv g1_bound g1_abs
  have hb : LB 1 |H| b := LB_comp f Cd H hCd hH _ _ g2_deriv g2_bound g2_abs
  have hn0 : LB 1 |H| n0 := LB_comp f Cd H hCd hH _ _ g3_deriv g3_bound g3_abs
  have hn1 : LB 1 |H| n1 := LB_comp f Cd H hCd hH _ _ g4_deriv g4_bound g4_abs
  obtain ⟨hv, hN⟩ := combine_LB1 Cd H fd a b n0 n1 _ _ S L hS hL hfd ha hb hn0 hn1 hD0.neg hD1.neg
  have hsg : surfGrad f φ1 = fun s => (!₂[(-D0 s + fd s * -D1 s) * a s,
      (-D0 s + fd s * -D1 s) * b s] : EuclideanSpace ℂ (Fin 2)) := by
    funext s; simp only [surfGrad, (hder s).deriv, a, b, fd]
    push_cast; rw [div_eq_mul_inv, mul_div_assoc, div_eq_mul_inv]
  have hφ2 : φ2 = fun s => n0 s * -D0 s + n1 s * -D1 s := funext h2
  have hdiff : Differentiable ℝ φ1 := fun s => (hder s).differentiableAt
  have hKS : 0 ≤ K * S := mul_nonneg hK0 hS
  have hKL : 0 ≤ K * (S + L) := mul_nonneg hK0 (add_nonneg hS hL)
  have hb1 : ∀ s, ‖φ1 s‖ ≤ S := fun s => by rw [h1, norm_neg]; exact hP.1 s
  refine ⟨⟨⟨hdiff.continuous, S, hb1⟩, hdiff, ?_⟩, ?_, ?_⟩
  · rw [hsg]; exact isBC0_of_LB f hv hKS hKL hα0 hα1
  · rw [hφ2]; exact isBC0_of_LB f hN hKS hKL hα0 hα1
  · unfold holderNorm1
    have e1 : supNormGam φ1 ≤ S := supNorm_le hb1
    have e2 := holderNorm0_le f hv hKS hKL hα0 hα1
    have e3 := holderNorm0_le f hN hKS hKL hα0 hα1
    rw [← hsg] at e2; rw [← hφ2] at e3
    linarith


lemma abs_le_of_mem_uIcc {l τ : ℝ} (hl : l ∈ uIcc 0 τ) : |l| ≤ |τ| := by
  rcases Set.mem_uIcc.mp hl with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]

lemma hasDerivAt_line (w ν : R2) (l : ℝ) : HasDerivAt (fun l : ℝ => w + l • ν) ν l := by
  simpa using ((hasDerivAt_id l).smul_const ν).const_add w

lemma seg_mvt (φ : R2 → ℂ) (d B : ℝ) (hφ : Reg d B φ) (w ν : R2) (τ : ℝ)
    (hseg : ∀ l ∈ uIcc 0 τ, d ≤ ‖w + l • ν‖) : ‖φ (w + τ • ν) - φ w‖ ≤ B * ‖ν‖ * |τ| := by
  have := (convex_uIcc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun l => φ (w + l • ν)) (f' := fun l => fderiv ℝ φ (w + l • ν) ν) (C := B * ‖ν‖)
    (fun l hl => (((hφ _ (hseg l hl)).2.1.hasFDerivAt).comp_hasDerivAt l
      (hasDerivAt_line w ν l)).hasDerivWithinAt)
    (fun l hl => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hφ _ (hseg l hl)).2.2 (norm_nonneg _)))
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

lemma taylor2 (φ ψ : R2 → ℂ) (d B : ℝ) (ν : R2)
    (hφd : ∀ x : R2, d ≤ ‖x‖ → DifferentiableAt ℝ φ x)
    (hφψ : ∀ x : R2, d ≤ ‖x‖ → fderiv ℝ φ x ν = ψ x) (hψ : Reg d B ψ) (w : R2) (τ : ℝ)
    (hseg : ∀ l ∈ uIcc 0 τ, d ≤ ‖w + l • ν‖) :
    ‖φ (w + τ • ν) - φ w - (τ : ℂ) * ψ w‖ ≤ B * ‖ν‖ * τ ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hψ _ (hseg 0 left_mem_uIcc)).1
  have hder : ∀ l ∈ uIcc 0 τ, HasDerivWithinAt (fun l : ℝ => φ (w + l • ν) - (l : ℂ) * ψ w)
      (ψ (w + l • ν) - ψ w) (uIcc 0 τ) l := fun l hl => by
    have h1 := ((hφd _ (hseg l hl)).hasFDerivAt).comp_hasDerivAt l (hasDerivAt_line w ν l)
    have h2 := (Complex.ofRealCLM.hasDerivAt (x := l)).mul_const (ψ w)
    have := h1.sub h2
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
    rw [hφψ _ (hseg l hl)]
  have hbd : ∀ l ∈ uIcc 0 τ, ‖ψ (w + l • ν) - ψ w‖ ≤ B * ‖ν‖ * |τ| := fun l hl =>
    (seg_mvt ψ d B hψ w ν l (fun l' hl' => hseg l'
      (Set.uIcc_subset_uIcc left_mem_uIcc hl hl'))).trans
      (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc hl) (by positivity))
  have := (convex_uIcc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    left_mem_uIcc right_mem_uIcc
  simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at this
  rw [show φ (w + τ • ν) - φ w - (τ : ℂ) * ψ w = φ (w + τ • ν) - (τ : ℂ) * ψ w - φ w by ring]
  calc _ ≤ B * ‖ν‖ * |τ| * |τ| := this
    _ = B * ‖ν‖ * τ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]


noncomputable def Phi0 (k : ℝ) : R2 → ℂ := fun x' => Phi k x' 0

lemma ps_translate (k : ℝ) (y : R2) : pointSource k y = fun x => Phi0 k (x - y) := by
  funext x; simp [pointSource, Phi0, Phi]

lemma fderiv_ps (k : ℝ) (y x : R2) : fderiv ℝ (pointSource k y) x = fderiv ℝ (Phi0 k) (x - y) := by
  rw [ps_translate]; exact fderiv_comp_sub (𝕜 := ℝ) (f := Phi0 k) (x := x) y

lemma fderiv_dip (k : ℝ) (y ν x : R2) :
    fderiv ℝ (dipoleSource k y ν) x = fderiv ℝ (dipoleSource k 0 ν) (x - y) := by
  rw [dip_translate]; exact fderiv_comp_sub (𝕜 := ℝ) (f := dipoleSource k 0 ν) (x := x) y

lemma Phi0_diff (k : ℝ) (hk : 0 < k) (x : R2) (hx : x ≠ 0) : DifferentiableAt ℝ (Phi0 k) x :=
  (hasFDerivAt_phi_Qp k hk 0 x hx).differentiableAt

lemma dip_diff (k : ℝ) (hk : 0 < k) (ν x : R2) (hx : x ≠ 0) :
    DifferentiableAt ℝ (dipoleSource k 0 ν) x := by
  obtain ⟨D, hD, -⟩ := dipole_hasFDerivAt k hk 0 ν x hx; exact hD.differentiableAt

lemma Phi0_fderiv_eq (k : ℝ) (v x : R2) : fderiv ℝ (Phi0 k) x v = dipoleSource k 0 v x := rfl

noncomputable def dqP (k : ℝ) (f : ℝ → ℝ) (ν z : R2) (t : ℝ) (s : ℝ) : ℂ :=
  (t⁻¹ : ℂ) * (Phi0 k (gpt f s - z + t • ν) - Phi0 k (gpt f s - z)) -
    dipoleSource k 0 ν (gpt f s - z)

noncomputable def dqD (k : ℝ) (f : ℝ → ℝ) (ν z : R2) (t : ℝ) (e : R2) (s : ℝ) : ℂ :=
  (t⁻¹ : ℂ) * (dipoleSource k 0 e (gpt f s - z + t • ν) - dipoleSource k 0 e (gpt f s - z)) -
    fderiv ℝ (dipoleSource k 0 ν) (gpt f s - z) e

lemma dq_ident (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (ν z : R2) (t : ℝ)
    (d : ℝ) (hd0 : 0 < d) (hA : ∀ s, d ≤ ‖gpt f s - z + t • ν‖) (hB : ∀ s, d ≤ ‖gpt f s - z‖) :
    (∀ s, (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s =
        -dqP k f ν z t s) ∧
    (∀ s, HasDerivAt (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s)
        (-dqD k f ν z t ee0 s + ((deriv f s : ℝ) : ℂ) * -dqD k f ν z t ee1 s) s) ∧
    (∀ s, (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).2 s -
        (incData f (pointSource k z)).2 s) - (incData f (dipoleSource k z ν)).2 s =
        ((deriv f s * (Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ) * -dqD k f ν z t ee0 s +
        ((-(Real.sqrt (1 + deriv f s ^ 2))⁻¹ : ℝ) : ℂ) * -dqD k f ν z t ee1 s) := by
  have e : ∀ s, gpt f s - (z - t • ν) = gpt f s - z + t • ν := fun s => by abel
  have hne : ∀ x : R2, d ≤ ‖x‖ → x ≠ 0 := fun x hx h => by
    rw [h, norm_zero] at hx; linarith
  have h1 : ∀ s, (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s =
        -dqP k f ν z t s := fun s => by
    simp only [incData, dqP]
    rw [ps_translate, ps_translate, dip_translate]
    simp only [e]; ring
  refine ⟨h1, fun s => ?_, fun s => ?_⟩
  · have hfun : (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s) =
        fun s => -dqP k f ν z t s := funext h1
    rw [hfun]
    have hg := (hasDerivAt_gpt f hd s).sub_const z
    have hg2 := hg.add_const (t • ν)
    have a1 := (Phi0_diff k hk _ (hne _ (hA s))).hasFDerivAt.comp_hasDerivAt s hg2
    have a2 := (Phi0_diff k hk _ (hne _ (hB s))).hasFDerivAt.comp_hasDerivAt s hg
    have a3 := (dip_diff k hk ν _ (hne _ (hB s))).hasFDerivAt.comp_hasDerivAt s hg
    have := ((a1.sub a2).const_mul (t⁻¹ : ℂ)).sub a3
    refine this.neg.congr_deriv ?_
    simp only [dqD, Function.comp_def]
    rw [clm_pt1 (fderiv ℝ (Phi0 k) (gpt f s - z + t • ν)) (deriv f s),
      clm_pt1 (fderiv ℝ (Phi0 k) (gpt f s - z)) (deriv f s),
      clm_pt1 (fderiv ℝ (dipoleSource k 0 ν) (gpt f s - z)) (deriv f s)]
    simp only [Phi0_fderiv_eq]
    ring
  · simp only [incData, dqD]
    rw [fderiv_ps, fderiv_ps, fderiv_dip, e, clm_normal, clm_normal, clm_normal, normal0_eq,
      normal1_eq, Phi0_fderiv_eq, Phi0_fderiv_eq, Phi0_fderiv_eq, Phi0_fderiv_eq]
    ring


lemma LB_of_deriv (φ φ' : ℝ → ℂ) (S L : ℝ) (hd : ∀ s, HasDerivAt φ (φ' s) s)
    (hb : ∀ s, ‖φ' s‖ ≤ L) (hS : ∀ s, ‖φ s‖ ≤ S) : LB S L φ :=
  ⟨hS, fun s t => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hb x) (mem_univ t) (mem_univ s)
    simpa [Real.norm_eq_abs] using this⟩

lemma Reg.monoB {d B B' : ℝ} {φ : R2 → ℂ} (h : Reg d B φ) (hB : B ≤ B') : Reg d B' φ :=
  fun w hw => ⟨(h w hw).1.trans hB, (h w hw).2.1, (h w hw).2.2.trans hB⟩

lemma phi0_bound (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : R2, d ≤ ‖w‖ → ‖Phi0 k w‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := prof_bounds k hk d hd
  refine ⟨B, hB0, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
  simp only [Phi0]; rw [phi_eq_Qp k hk w 0 hw0, sub_zero]
  exact (hB _ (by gcongr)).1

lemma norm_ee0_eq : ‖ee0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]

/-- all the regularity needed, with one constant -/
lemma all_reg (k : ℝ) (hk : 0 < k) (ν : R2) (d : ℝ) (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ w : R2, d ≤ ‖w‖ → ‖Phi0 k w‖ ≤ B) ∧
      ∀ v ∈ ({ν, ee0, ee1} : Set R2), Reg d B (dipoleSource k 0 v) ∧
        Reg d B (fun w => fderiv ℝ (dipoleSource k 0 v) w ee0) ∧
        Reg d B (fun w => fderiv ℝ (dipoleSource k 0 v) w ee1) := by
  obtain ⟨B0, hB00, hB0⟩ := phi0_bound k hk d hd
  obtain ⟨B1, h1a, h1b, h1c⟩ := dip_reg k hk ν d hd
  obtain ⟨B2, h2a, h2b, h2c⟩ := dip_reg k hk ee0 d hd
  obtain ⟨B3, h3a, h3b, h3c⟩ := dip_reg k hk ee1 d hd
  have hpt : d ≤ ‖(d • ee0 : R2)‖ := le_of_eq (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, norm_ee0_eq, mul_one])
  have n1 : 0 ≤ B1 := (norm_nonneg _).trans (h1a _ hpt).1
  have n2 : 0 ≤ B2 := (norm_nonneg _).trans (h2a _ hpt).1
  have n3 : 0 ≤ B3 := (norm_nonneg _).trans (h3a _ hpt).1
  set B := B0 + B1 + B2 + B3
  refine ⟨B, by positivity, fun w hw => (hB0 w hw).trans (by linarith), fun v hv => ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact ⟨h1a.monoB (by linarith), h1b.monoB (by linarith), h1c.monoB (by linarith)⟩
  · exact ⟨h2a.monoB (by linarith), h2b.monoB (by linarith), h2c.monoB (by linarith)⟩
  · exact ⟨h3a.monoB (by linarith), h3b.monoB (by linarith), h3c.monoB (by linarith)⟩

lemma R2_decomp (v : R2) : v = (v 0) • ee0 + (v 1) • ee1 := by
  ext i; fin_cases i <;> simp [pt]

lemma Phi0_reg (k : ℝ) (hk : 0 < k) (d B : ℝ) (hd : 0 < d) (hB0 : 0 ≤ B)
    (h0 : ∀ w : R2, d ≤ ‖w‖ → ‖Phi0 k w‖ ≤ B) (h1 : Reg d B (dipoleSource k 0 ee0))
    (h2 : Reg d B (dipoleSource k 0 ee1)) : Reg d (2 * B) (Phi0 k) := by
  intro w hw
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
  refine ⟨(h0 w hw).trans (by linarith), Phi0_diff k hk w hw0, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  conv_lhs => rw [R2_decomp v]
  rw [map_add, map_smul, map_smul, Phi0_fderiv_eq, Phi0_fderiv_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have a0 := coord_le_R2 v 0; have a1 := coord_le_R2 v 1
  have b1 := (h1 w hw).1; have b2 := (h2 w hw).1
  have := mul_le_mul a0 b1 (norm_nonneg _) (norm_nonneg _)
  have := mul_le_mul a1 b2 (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg v]

lemma est_Q (f : ℝ → ℝ) (hd : Differentiable ℝ f) (Cd : ℝ) (hCd : ∀ t, |deriv f t| ≤ Cd)
    (φ ψ : R2 → ℂ) (ν z : R2) (t : ℝ) (ht : t ≠ 0) (d B : ℝ)
    (hφd : ∀ x : R2, d ≤ ‖x‖ → DifferentiableAt ℝ φ x)
    (hφψ : ∀ x : R2, d ≤ ‖x‖ → fderiv ℝ φ x ν = ψ x)
    (hψ : Reg d B ψ) (hφ0 : Reg d B (fun x => fderiv ℝ φ x ee0))
    (hφ1 : Reg d B (fun x => fderiv ℝ φ x ee1))
    (hseg : ∀ s, ∀ l ∈ uIcc 0 t, d ≤ ‖gpt f s - z + l • ν‖) :
    LB (B * ‖ν‖ * |t|) ((1 + |Cd|) * B * ‖ν‖ + B * (1 + |Cd|))
      (fun s => (t⁻¹ : ℂ) * (φ (gpt f s - z + t • ν) - φ (gpt f s - z)) - ψ (gpt f s - z)) := by
  have hw : ∀ s, d ≤ ‖gpt f s - z‖ := fun s => by simpa using hseg s 0 left_mem_uIcc
  have hwt : ∀ s, d ≤ ‖gpt f s - z + t • ν‖ := fun s => hseg s t right_mem_uIcc
  have hB : 0 ≤ B := (norm_nonneg _).trans (hψ _ (hw 0)).1
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hta : 0 < |t| := abs_pos.mpr ht
  have hc := abs_nonneg Cd
  have hν := norm_nonneg ν
  have ninv : ‖(t⁻¹ : ℂ)‖ = |t|⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun s => ?_, fun s s' => ?_⟩
  · have T := taylor2 φ ψ d B ν hφd hφψ hψ (gpt f s - z) t (hseg s)
    beta_reduce
    rw [show (t⁻¹ : ℂ) * (φ (gpt f s - z + t • ν) - φ (gpt f s - z)) - ψ (gpt f s - z) =
      (t⁻¹ : ℂ) * (φ (gpt f s - z + t • ν) - φ (gpt f s - z) - (t : ℂ) * ψ (gpt f s - z)) by
        field_simp, norm_mul, ninv]
    calc |t|⁻¹ * _ ≤ |t|⁻¹ * (B * ‖ν‖ * t ^ 2) := by gcongr
      _ = B * ‖ν‖ * |t| := by rw [← sq_abs t]; field_simp
  · -- Lipschitz bound for the difference part
    set A : ℝ → ℂ := fun s => φ (gpt f s - z + t • ν) - φ (gpt f s - z)
    have hAd : ∀ s, HasDerivAt A (fderiv ℝ φ (gpt f s - z + t • ν) (pt 1 (deriv f s)) -
        fderiv ℝ φ (gpt f s - z) (pt 1 (deriv f s))) s := fun s => by
      have hg := (hasDerivAt_gpt f hd s).sub_const z
      exact ((hφd _ (hwt s)).hasFDerivAt.comp_hasDerivAt s (hg.add_const (t • ν))).sub
        ((hφd _ (hw s)).hasFDerivAt.comp_hasDerivAt s hg)
    have hAb : ∀ s, ‖fderiv ℝ φ (gpt f s - z + t • ν) (pt 1 (deriv f s)) -
        fderiv ℝ φ (gpt f s - z) (pt 1 (deriv f s))‖ ≤ (1 + |Cd|) * (B * ‖ν‖ * |t|) := fun s => by
      rw [clm_pt1 (fderiv ℝ φ (gpt f s - z + t • ν)), clm_pt1 (fderiv ℝ φ (gpt f s - z))]
      have m0 := seg_mvt _ d B hφ0 (gpt f s - z) ν t (hseg s)
      have m1 := seg_mvt _ d B hφ1 (gpt f s - z) ν t (hseg s)
      rw [show fderiv ℝ φ (gpt f s - z + t • ν) ee0 + ((deriv f s : ℝ) : ℂ) *
          fderiv ℝ φ (gpt f s - z + t • ν) ee1 - (fderiv ℝ φ (gpt f s - z) ee0 +
          ((deriv f s : ℝ) : ℂ) * fderiv ℝ φ (gpt f s - z) ee1) =
          (fderiv ℝ φ (gpt f s - z + t • ν) ee0 - fderiv ℝ φ (gpt f s - z) ee0) +
          ((deriv f s : ℝ) : ℂ) * (fderiv ℝ φ (gpt f s - z + t • ν) ee1 -
            fderiv ℝ φ (gpt f s - z) ee1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfd : |deriv f s| ≤ |Cd| := (hCd s).trans (le_abs_self _)
      have := mul_le_mul hfd m1 (norm_nonneg _) hc
      nlinarith [mul_nonneg (mul_nonneg hB hν) hta.le]
    have hA := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hAd x).hasDerivWithinAt) (fun x _ => hAb x) (mem_univ s') (mem_univ s)
    rw [Real.norm_eq_abs] at hA
    have hψL := (Reg_LB f hd Cd hCd ψ d B hψ z hw).2 s s'
    simp only at hψL
    rw [show (t⁻¹ : ℂ) * (φ (gpt f s - z + t • ν) - φ (gpt f s - z)) - ψ (gpt f s - z) -
        ((t⁻¹ : ℂ) * (φ (gpt f s' - z + t • ν) - φ (gpt f s' - z)) - ψ (gpt f s' - z)) =
        (t⁻¹ : ℂ) * (A s - A s') - (ψ (gpt f s - z) - ψ (gpt f s' - z)) by simp only [A]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, ninv]
    have e1 : |t|⁻¹ * ‖A s - A s'‖ ≤ (1 + |Cd|) * B * ‖ν‖ * |s - s'| := by
      calc |t|⁻¹ * ‖A s - A s'‖ ≤ |t|⁻¹ * ((1 + |Cd|) * (B * ‖ν‖ * |t|) * |s - s'|) := by gcongr
        _ = (1 + |Cd|) * B * ‖ν‖ * |s - s'| := by field_simp
    nlinarith


lemma est_crude (f : ℝ → ℝ) (hd : Differentiable ℝ f) (Cd : ℝ) (hCd : ∀ t, |deriv f t| ≤ Cd)
    (φ ψ : R2 → ℂ) (ν z : R2) (t : ℝ) (d B : ℝ) (hφ : Reg d B φ) (hψ : Reg d B ψ)
    (hA : ∀ s, d ≤ ‖gpt f s - z + t • ν‖) (hB : ∀ s, d ≤ ‖gpt f s - z‖) :
    LB ((‖(t⁻¹ : ℂ)‖ * 2 + 1) * B * (1 + |Cd|)) ((‖(t⁻¹ : ℂ)‖ * 2 + 1) * B * (1 + |Cd|))
      (fun s => (t⁻¹ : ℂ) * (φ (gpt f s - z + t • ν) - φ (gpt f s - z)) - ψ (gpt f s - z)) := by
  have e : ∀ s, gpt f s - (z - t • ν) = gpt f s - z + t • ν := fun s => by abel
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hψ _ (hB 0)).1
  have h1 := Reg_LB f hd Cd hCd φ d B hφ (z - t • ν) (fun s => by rw [e]; exact hA s)
  simp only [e] at h1
  have h2 := Reg_LB f hd Cd hCd φ d B hφ z hB
  have h3 := Reg_LB f hd Cd hCd ψ d B hψ z hB
  have := ((h1.sub h2).const_mul (t⁻¹ : ℂ)).sub h3
  have hc := abs_nonneg Cd
  have hn := norm_nonneg (t⁻¹ : ℂ)
  refine this.mono ?_ ?_
  · nlinarith [mul_nonneg hn hB0, mul_nonneg (mul_nonneg hn hB0) hc, mul_nonneg hB0 hc]
  · nlinarith [mul_nonneg hn hB0, mul_nonneg (mul_nonneg hn hB0) hc, mul_nonneg hB0 hc]

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (ν : R2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (z : R2) (hz : z ∈ Dplus f) :
    (∀ t : ℝ, t ≠ 0 → z - t • ν ∈ Dplus f →
      IsBC1AlphaGam f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s) ∧
      IsBC0AlphaGam f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).2 s -
        (incData f (pointSource k z)).2 s) - (incData f (dipoleSource k z ν)).2 s)) ∧
    Tendsto (fun t : ℝ => holderNorm1 f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).1 s -
        (incData f (pointSource k z)).1 s) - (incData f (dipoleSource k z ν)).1 s) +
      holderNorm0 f α (fun s => (t⁻¹ : ℂ) * ((incData f (pointSource k (z - t • ν))).2 s -
        (incData f (pointSource k z)).2 s) - (incData f (dipoleSource k z ν)).2 s)) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hd, -, -, ⟨Cd, hCd⟩, ⟨H, hH'⟩⟩ := hf
  have hH : ∀ s t, |deriv f s - deriv f t| ≤ H * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hH' s t
  have hlip : ∀ s t, |f s - f t| ≤ |Cd| * |s - t| := fun s t => by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
      (fun z _ => (hd z).hasDerivAt.hasDerivWithinAt) (C := |Cd|)
      (fun z _ => by rw [Real.norm_eq_abs]; exact (hCd z).trans (le_abs_self _))
      (mem_univ t) (mem_univ s)
    simpa [Real.norm_eq_abs] using this
  have hc := abs_nonneg Cd
  have dpos : ∀ y ∈ Dplus f, 0 < (y 1 - f (y 0)) / (1 + |Cd|) := fun y hy =>
    div_pos (sub_pos.mpr hy) (by positivity)
  have ddist : ∀ y ∈ Dplus f, ∀ s, (y 1 - f (y 0)) / (1 + |Cd|) ≤ ‖gpt f s - y‖ :=
    fun y hy => dist_gamma f |Cd| hc hlip y hy
  set d0 := (z 1 - f (z 0)) / (1 + |Cd|)
  have hd0 : 0 < d0 := dpos z hz
  have hz0 := ddist z hz
  have e : ∀ t : ℝ, ∀ s, gpt f s - (z - t • ν) = gpt f s - z + t • ν := fun t s => by abel
  have hmem : ∀ ν' ∈ ({ν, ee0, ee1} : Set R2), True := fun _ _ => trivial
  refine ⟨fun t ht hzt => ?_, ?_⟩
  · set d := min d0 (((z - t • ν) 1 - f ((z - t • ν) 0)) / (1 + |Cd|))
    have hdp : 0 < d := lt_min hd0 (dpos _ hzt)
    have hA : ∀ s, d ≤ ‖gpt f s - z + t • ν‖ := fun s => by
      rw [← e]; exact (min_le_right _ _).trans (ddist _ hzt s)
    have hB : ∀ s, d ≤ ‖gpt f s - z‖ := fun s => (min_le_left _ _).trans (hz0 s)
    obtain ⟨B, hB0, hPhi, hR⟩ := all_reg k hk ν d hdp
    obtain ⟨hνa, hνb, hνc⟩ := hR ν (by simp)
    obtain ⟨h0a, h0b, h0c⟩ := hR ee0 (by simp)
    obtain ⟨h1a, h1b, h1c⟩ := hR ee1 (by simp)
    have hP0 := Phi0_reg k hk d B hdp hB0 hPhi h0a h1a
    obtain ⟨i1, i2, i3⟩ := dq_ident k hk f hd ν z t d hdp hA hB
    set M := (‖(t⁻¹ : ℂ)‖ * 2 + 1) * (2 * B) * (1 + |Cd|)
    have cP := est_crude f hd Cd hCd (Phi0 k) (dipoleSource k 0 ν) ν z t d (2 * B) hP0
      (hνa.monoB (by linarith)) hA hB
    have c0 := est_crude f hd Cd hCd (dipoleSource k 0 ee0) (fun w => fderiv ℝ (dipoleSource k 0 ν) w ee0)
      ν z t d (2 * B) (h0a.monoB (by linarith)) (hνb.monoB (by linarith)) hA hB
    have c1 := est_crude f hd Cd hCd (dipoleSource k 0 ee1) (fun w => fderiv ℝ (dipoleSource k 0 ν) w ee1)
      ν z t d (2 * B) (h1a.monoB (by linarith)) (hνc.monoB (by linarith)) hA hB
    have A := assemble_abs f Cd H hCd hH α hα0 hα1 _ _ (dqP k f ν z t) (dqD k f ν z t ee0)
      (dqD k f ν z t ee1) M M (by positivity) (by positivity) c0 c1 cP i1 i2 i3
    exact ⟨A.1, A.2.1⟩
  · have hd2 : (0 : ℝ) < d0 / 2 := by positivity
    obtain ⟨B, hB0, hPhi, hR⟩ := all_reg k hk ν (d0 / 2) hd2
    obtain ⟨hνa, hνb, hνc⟩ := hR ν (by simp)
    obtain ⟨h0a, h0b, h0c⟩ := hR ee0 (by simp)
    obtain ⟨h1a, h1b, h1c⟩ := hR ee1 (by simp)
    have hν := norm_nonneg ν
    set K := 8 * (1 + |Cd|) * (1 + |H|)
    set L := (1 + |Cd|) * B * ‖ν‖ + B * (1 + |Cd|)
    have hL0 : 0 ≤ L := by positivity
    set F : ℝ → ℝ := fun x => B * ‖ν‖ * x + 2 * (K * (B * ‖ν‖ * x) +
      (K * (B * ‖ν‖ * x + L)) ^ α * (2 * (K * (B * ‖ν‖ * x))) ^ (1 - α))
    have hF : Continuous F := by
      have c1 : Continuous fun x : ℝ => x ^ α := Real.continuous_rpow_const hα0.le
      have c2 : Continuous fun x : ℝ => x ^ (1 - α) := Real.continuous_rpow_const (by linarith)
      simp only [F]; fun_prop
    have hF0 : F 0 = 0 := by
      simp only [F]
      simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
    have hT : Tendsto (fun t : ℝ => F |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h := ((hF.comp continuous_abs).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rw [Function.comp_apply, abs_zero, hF0] at h
      exact h
    set t0 := min 1 (d0 / (2 * (‖ν‖ + 1)))
    have ht0 : 0 < t0 := lt_min one_pos (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ hT
    · unfold holderNorm1
      exact add_nonneg (add_nonneg (supNorm_nonneg _) (holderNorm0_nonneg _ _ _))
        (holderNorm0_nonneg _ _ _)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 ht0)]
        with t ht htb
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at htb
      have ht1 : |t| ≤ 1 := (htb.le.trans (min_le_left _ _))
      have ht2 : |t| * ‖ν‖ ≤ d0 / 2 := by
        have h3 : |t| ≤ d0 / (2 * (‖ν‖ + 1)) := htb.le.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h3
        nlinarith [abs_nonneg t]
      have hseg : ∀ s, ∀ l ∈ uIcc 0 t, d0 / 2 ≤ ‖gpt f s - z + l • ν‖ := fun s l hl => by
        have hl' := abs_le_of_mem_uIcc hl
        have := norm_sub_norm_le (gpt f s - z) (-(l • ν))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at this
        have : |l| * ‖ν‖ ≤ |t| * ‖ν‖ := by gcongr
        linarith [hz0 s]
      have hA : ∀ s, d0 / 2 ≤ ‖gpt f s - z + t • ν‖ := fun s => hseg s t right_mem_uIcc
      have hB : ∀ s, d0 / 2 ≤ ‖gpt f s - z‖ := fun s => by linarith [hz0 s]
      have hne : ∀ x : R2, d0 / 2 ≤ ‖x‖ → x ≠ 0 := fun x hx h => by
        rw [h, norm_zero] at hx; linarith
      obtain ⟨i1, i2, i3⟩ := dq_ident k hk f hd ν z t (d0 / 2) hd2 hA hB
      have eP := est_Q f hd Cd hCd (Phi0 k) (dipoleSource k 0 ν) ν z t ht (d0 / 2) B
        (fun x hx => Phi0_diff k hk x (hne x hx)) (fun x _ => rfl) hνa h0a h1a hseg
      have e0 := est_Q f hd Cd hCd (dipoleSource k 0 ee0)
        (fun w => fderiv ℝ (dipoleSource k 0 ν) w ee0) ν z t ht (d0 / 2) B
        (fun x hx => dip_diff k hk _ x (hne x hx)) (fun x hx => dip_symm k hk ee0 ν x (hne x hx))
        hνb h0b h0c hseg
      have e1 := est_Q f hd Cd hCd (dipoleSource k 0 ee1)
        (fun w => fderiv ℝ (dipoleSource k 0 ν) w ee1) ν z t ht (d0 / 2) B
        (fun x hx => dip_diff k hk _ x (hne x hx)) (fun x hx => dip_symm k hk ee1 ν x (hne x hx))
        hνc h1b h1c hseg
      have A := assemble_abs f Cd H hCd hH α hα0 hα1 _ _ (dqP k f ν z t) (dqD k f ν z t ee0)
        (dqD k f ν z t ee1) (B * ‖ν‖ * |t|) L (by positivity) hL0 e0 e1 eP i1 i2 i3
      exact A.2.2
