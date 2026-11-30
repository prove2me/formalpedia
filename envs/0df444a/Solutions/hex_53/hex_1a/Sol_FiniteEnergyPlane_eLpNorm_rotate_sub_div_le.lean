-- Prove2me | solution 1 for FiniteEnergyPlane.eLpNorm_rotate_sub_div_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:23:58.99316+00:00
-- url     : https://prove2.me/submissions/d695cb01-ba50-4a34-adac-29be73fd5153

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_38.hex_91.Thm_FiniteEnergyPlane_setLIntegral_ball_comp_mul_of_norm_eq_one
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real Interval

/-- the pointwise majorant -/
noncomputable def REG_TAN_P_h (k : ℤ) (w : ℂ → ℂ) (β : ℝ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ w (Complex.exp ((β : ℂ) * Complex.I) * z)‖ +
    ‖(k : ℂ)‖ * ‖w (Complex.exp ((β : ℂ) * Complex.I) * z)‖

theorem REG_TAN_P_mem_ball (β : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.exp ((β : ℂ) * Complex.I) * z ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz

theorem REG_TAN_P_h_cont (k : ℤ) (w : ℂ → ℂ) (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) :
    ContinuousOn (fun x : ℂ × ℝ => REG_TAN_P_h k w x.2 x.1) (ball (0 : ℂ) 1 ×ˢ univ) := by
  have hwb : ContDiffOn ℝ 1 w (ball 0 1) := hw.mono ball_subset_closedBall
  have hD : ContinuousOn (fderiv ℝ w) (ball (0 : ℂ) 1) :=
    hwb.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hr : ContinuousOn (fun x : ℂ × ℝ => Complex.exp ((x.2 : ℂ) * Complex.I) * x.1)
      (ball (0 : ℂ) 1 ×ˢ univ) := by fun_prop
  have hmaps : MapsTo (fun x : ℂ × ℝ => Complex.exp ((x.2 : ℂ) * Complex.I) * x.1)
      (ball (0 : ℂ) 1 ×ˢ univ) (ball 0 1) := fun x hx => REG_TAN_P_mem_ball x.2 hx.1
  unfold REG_TAN_P_h
  exact ((hD.comp hr hmaps).norm).add
    (continuousOn_const.mul ((hwb.continuousOn.comp hr hmaps).norm))

theorem REG_TAN_P_hc (k : ℤ) (w : ℂ → ℂ) (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : Continuous (fun β => REG_TAN_P_h k w β z) := by
  have hwb : ContDiffOn ℝ 1 w (ball 0 1) := hw.mono ball_subset_closedBall
  have hD : ContinuousOn (fderiv ℝ w) (ball (0 : ℂ) 1) :=
    hwb.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hec : Continuous (fun β : ℝ => Complex.exp ((β : ℂ) * Complex.I) * z) := by fun_prop
  have hDe := continuousOn_univ.1
    (hD.comp hec.continuousOn (fun β _ => REG_TAN_P_mem_ball β hz))
  have hwe := continuousOn_univ.1
    (hwb.continuousOn.comp hec.continuousOn (fun β _ => REG_TAN_P_mem_ball β hz))
  unfold REG_TAN_P_h
  exact hDe.norm.add (continuous_const.mul hwe.norm)

theorem REG_TAN_P_pointwise (k : ℤ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖Complex.exp (-((k : ℂ) * α) * Complex.I) * w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z‖
      ≤ ∫ β in Ι 0 α, REG_TAN_P_h k w β z := by
  have hwb : ContDiffOn ℝ 1 w (ball 0 1) := hw.mono ball_subset_closedBall
  set e : ℝ → ℂ := fun β => Complex.exp ((β : ℂ) * Complex.I) * z with he
  set g : ℝ → ℂ := fun β => Complex.exp (-((k : ℂ) * β) * Complex.I) * w (e β) with hg
  set g' : ℝ → ℂ := fun β =>
    Complex.exp (-((k : ℂ) * β) * Complex.I) * (-(k : ℂ) * Complex.I) * w (e β) +
      Complex.exp (-((k : ℂ) * β) * Complex.I) *
        fderiv ℝ w (e β) (Complex.exp ((β : ℂ) * Complex.I) * Complex.I * z) with hg'
  have hdiff : ∀ β, DifferentiableAt ℝ w (e β) := fun β =>
    (hwb.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds (REG_TAN_P_mem_ball β hz))
  have hderiv : ∀ β, HasDerivAt g (g' β) β := by
    intro β
    have h1 : HasDerivAt (fun β : ℝ => Complex.exp (-((k : ℂ) * β) * Complex.I))
        (Complex.exp (-((k : ℂ) * β) * Complex.I) * (-(k : ℂ) * Complex.I)) β := by
      have := ((((hasDerivAt_id β).ofReal_comp).const_mul (k : ℂ)).neg.mul_const
        Complex.I).cexp
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt e (Complex.exp ((β : ℂ) * Complex.I) * Complex.I * z) β := by
      have := ((((hasDerivAt_id β).ofReal_comp).mul_const Complex.I).cexp).mul_const z
      exact this.congr_deriv (by simp)
    have h3 : HasDerivAt (fun β => w (e β))
        (fderiv ℝ w (e β) (Complex.exp ((β : ℂ) * Complex.I) * Complex.I * z)) β :=
      (hdiff β).hasFDerivAt.comp_hasDerivAt β h2
    exact (h1.mul h3).congr_deriv (by rw [hg'])
  have hD : ContinuousOn (fderiv ℝ w) (ball (0 : ℂ) 1) :=
    hwb.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hec : Continuous e := by rw [he]; fun_prop
  have hDe : Continuous (fun β => fderiv ℝ w (e β)) := continuousOn_univ.1
    (hD.comp hec.continuousOn (fun β _ => REG_TAN_P_mem_ball β hz))
  have hwe : Continuous (fun β => w (e β)) := continuousOn_univ.1
    (hwb.continuousOn.comp hec.continuousOn (fun β _ => REG_TAN_P_mem_ball β hz))
  have hg'c : Continuous g' := by
    rw [hg']
    exact ((by fun_prop : Continuous fun β : ℝ =>
        Complex.exp (-((k : ℂ) * β) * Complex.I) * (-(k : ℂ) * Complex.I)).mul hwe).add
      ((by fun_prop : Continuous fun β : ℝ => Complex.exp (-((k : ℂ) * β) * Complex.I)).mul
        (hDe.clm_apply (by fun_prop)))
  have hhc : Continuous (fun β => REG_TAN_P_h k w β z) := by
    unfold REG_TAN_P_h
    exact hDe.norm.add (continuous_const.mul hwe.norm)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun β _ => hderiv β)
    (hg'c.intervalIntegrable 0 α)
  have hg0 : g 0 = w z := by simp [hg, he]
  have hgα : g α = Complex.exp (-((k : ℂ) * α) * Complex.I) *
      w (Complex.exp ((α : ℂ) * Complex.I) * z) := rfl
  rw [← hgα, ← hg0, ← hFTC, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  have hbound : ∀ β, ‖g' β‖ ≤ REG_TAN_P_h k w β z := by
    intro β
    have hn : ‖Complex.exp (-((k : ℂ) * β) * Complex.I)‖ = 1 := by
      have : -((k : ℂ) * β) = ((-(k * β) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hv : ‖Complex.exp ((β : ℂ) * Complex.I) * Complex.I * z‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I]
      simpa using (mem_ball_zero_iff.1 hz).le
    simp only [hg', REG_TAN_P_h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hn, norm_mul, norm_neg, Complex.norm_I]
    have := (fderiv ℝ w (e β)).le_opNorm (Complex.exp ((β : ℂ) * Complex.I) * Complex.I * z)
    have h0 : 0 ≤ ‖fderiv ℝ w (e β)‖ := norm_nonneg _
    nlinarith [norm_nonneg (fderiv ℝ w (e β) (Complex.exp ((β : ℂ) * Complex.I) * Complex.I * z))]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall hbound)
  exact (hhc.integrableOn_Icc (a := min 0 α) (b := max 0 α)).mono_set uIoc_subset_uIcc

theorem REG_TAN_P_volume_real_uIoc (α : ℝ) : volume.real (Ι (0 : ℝ) α) = |α| := by
  rw [measureReal_def, Real.volume_uIoc, sub_zero, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem REG_TAN_P_jensen (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) (α : ℝ) (hα : α ≠ 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖(Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)‖ₑ ^ p ≤
      ENNReal.ofReal (|α|⁻¹) * ∫⁻ β in Ι 0 α, ENNReal.ofReal (REG_TAN_P_h k w β z ^ p) := by
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hhc := REG_TAN_P_hc k w hw hz
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ι 0 α) :=
    fun f hf => (hf.integrableOn_Icc (a := min 0 α) (b := max 0 α)).mono_set uIoc_subset_uIcc
  have hhp : Continuous (fun β => REG_TAN_P_h k w β z ^ p) :=
    hhc.rpow_const (fun _ => Or.inr hp0)
  have hnn : ∀ β, 0 ≤ REG_TAN_P_h k w β z := fun β => by
    unfold REG_TAN_P_h; positivity
  have hvol := REG_TAN_P_volume_real_uIoc α
  have habs : 0 < |α| := abs_pos.2 hα
  -- the average bound
  have h1 : ‖(Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)‖ ≤
      ⨍ β in Ι 0 α, REG_TAN_P_h k w β z := by
    rw [setAverage_eq, hvol, smul_eq_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (REG_TAN_P_pointwise k w hw α hz) (inv_nonneg.2 habs.le)
  have hJ : (⨍ β in Ι 0 α, REG_TAN_P_h k w β z) ^ p ≤
      ⨍ β in Ι 0 α, REG_TAN_P_h k w β z ^ p := by
    have := (convexOn_rpow hp).map_set_average_le
      ((Real.continuous_rpow_const hp0).continuousOn) isClosed_Ici
      (μ := volume) (t := Ι (0 : ℝ) α) (f := fun β => REG_TAN_P_h k w β z)
      (by rw [Real.volume_uIoc]; simpa using hα)
      (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
      (Eventually.of_forall (fun β => mem_Ici.2 (hnn β))) (hint _ hhc) (hint _ hhp)
    simpa using this
  have h2 : ‖(Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)‖ ^ p ≤
      |α|⁻¹ * ∫ β in Ι 0 α, REG_TAN_P_h k w β z ^ p := by
    have := (Real.rpow_le_rpow (norm_nonneg _) h1 hp0).trans hJ
    rwa [setAverage_eq, hvol, smul_eq_mul] at this
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0,
    ← ofReal_integral_eq_lintegral_ofReal (hint _ hhp)
      (Eventually.of_forall (fun β => Real.rpow_nonneg (hnn β) p)),
    ← ENNReal.ofReal_mul (inv_nonneg.2 habs.le)]
  exact ENNReal.ofReal_le_ofReal h2

theorem eLpNorm_rotate_sub_div_le_aux (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) (α : ℝ) (hα : α ≠ 0) :
    eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        (‖(k : ℂ)‖₊ : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  set H0 : ℂ → ℝ := fun u => ‖fderiv ℝ w u‖ + ‖(k : ℂ)‖ * ‖w u‖ with hH0
  have hp0' : (0 : ℝ) ≤ p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have habs : 0 < |α| := abs_pos.2 hα
  have hmeas : AEMeasurable (Function.uncurry fun (z : ℂ) (β : ℝ) =>
      ENNReal.ofReal (REG_TAN_P_h k w β z ^ p))
      ((volume.restrict (ball (0 : ℂ) 1)).prod (volume.restrict (Ι (0 : ℝ) α))) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun x : ℂ × ℝ => ENNReal.ofReal (REG_TAN_P_h k w x.2 x.1 ^ p))
        (ball (0 : ℂ) 1 ×ˢ Ι (0 : ℝ) α) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((REG_TAN_P_h_cont k w hw).mono (prod_mono subset_rfl (subset_univ _))).rpow_const
          (fun _ _ => Or.inr hp0'))
    exact hc.aemeasurable (measurableSet_ball.prod measurableSet_uIoc)
  have key : ∫⁻ z in ball (0 : ℂ) 1, ‖(Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)‖ₑ ^ p ≤
      ∫⁻ z in ball (0 : ℂ) 1, ‖H0 z‖ₑ ^ p := by
    calc _ ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (|α|⁻¹) *
          ∫⁻ β in Ι 0 α, ENNReal.ofReal (REG_TAN_P_h k w β z ^ p) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2
            (Eventually.of_forall fun z hz => REG_TAN_P_jensen k p hp w hw α hα hz))
      _ = ENNReal.ofReal (|α|⁻¹) * ∫⁻ β in Ι 0 α, ∫⁻ z in ball (0 : ℂ) 1,
          ENNReal.ofReal (REG_TAN_P_h k w β z ^ p) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas]
      _ = ENNReal.ofReal (|α|⁻¹) * ∫⁻ β in Ι 0 α, ∫⁻ z in ball (0 : ℂ) 1, ‖H0 z‖ₑ ^ p := by
          congr 1
          refine lintegral_congr fun β => ?_
          rw [← setLIntegral_ball_comp_mul_of_norm_eq_one (Complex.exp ((β : ℂ) * Complex.I))
            (Complex.norm_exp_ofReal_mul_I β) 1 (fun u => ‖H0 u‖ₑ ^ p)]
          refine lintegral_congr fun z => ?_
          have h0 : 0 ≤ H0 (Complex.exp ((β : ℂ) * Complex.I) * z) := by
            simp only [hH0]; positivity
          rw [← ofReal_norm, Real.norm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0 hp0']
          rfl
      _ = ∫⁻ z in ball (0 : ℂ) 1, ‖H0 z‖ₑ ^ p := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Real.volume_uIoc, sub_zero, mul_comm (∫⁻ z in ball (0 : ℂ) 1, ‖H0 z‖ₑ ^ p), ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.2 habs.le), inv_mul_cancel₀ habs.ne', ENNReal.ofReal_one,
            one_mul]
  have hstep : eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤ eLpNorm H0 (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, hpr]
    exact ENNReal.rpow_le_rpow key (by positivity)
  have hm1 : AEStronglyMeasurable (fun u => ‖fderiv ℝ w u‖) (volume.restrict (ball (0 : ℂ) 1)) :=
    (measurable_fderiv ℝ w).norm.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (‖(k : ℂ)‖ • fun u => ‖w u‖)
      (volume.restrict (ball (0 : ℂ) 1)) :=
    (((hw.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball).norm).const_smul _
  have hsplit : H0 = (fun u => ‖fderiv ℝ w u‖) + (‖(k : ℂ)‖ • fun u => ‖w u‖) := by
    funext u; simp [hH0]
  refine hstep.trans ?_
  rw [hsplit]
  refine (eLpNorm_add_le hm1 hm2 hp1).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_norm, eLpNorm_norm]
  rw [enorm_norm, enorm_eq_nnnorm]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) (α : ℝ) (hα : α ≠ 0) :
    eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
      eLpNorm (fun z => fderiv ℝ w z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        (‖(k : ℂ)‖₊ : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
  eLpNorm_rotate_sub_div_le_aux k p hp w hw α hα
