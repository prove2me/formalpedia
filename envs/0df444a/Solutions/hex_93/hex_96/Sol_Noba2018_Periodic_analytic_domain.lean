-- Prove2me | solution 1 for Noba2018.Periodic.analytic_domain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:18:51.90292+00:00
-- url     : https://prove2.me/submissions/325b4d45-d7bc-44d7-b078-131a23e3d3d6

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_cb.hex_b9.Thm_Noba2018_Periodic_h_identity
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

import Theorems.hex_d5.hex_cf.Thm_AvramDividend_Classical_scaleFunction_derivZeroPlus_nonneg

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

private theorem weightedJets (μ : Measure ℝ) [IsFiniteMeasure μ] (A α θ : ℝ)
    (W : ℝ → ℝ) (hθ : α < θ) (hθ' : 0 < θ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ∀ n : ℕ, ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-θ*y)*iteratedDeriv n W y) (Ioi b) := by
  obtain ⟨hf,hd⟩ := laplaceMixtureCurve μ A α W hW
  intro n
  let M (y : ℝ) := ∫ t in Ioi (0 : ℝ), t^n*Real.exp (-y*t) ∂μ
  let B (b y : ℝ) := |A*α^n| *Real.exp (-(θ-α)*y)+M b*Real.exp (-θ*y)
  have he (y : ℝ) : Real.exp (-θ*y)*Real.exp (α*y) = Real.exp (-(θ-α)*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm0 (y : ℝ) : 0 ≤ M y := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (pow_nonneg (show 0 ≤ t from le_of_lt ht) _) (Real.exp_pos _).le
  have hm (b y : ℝ) (hb : 0 < b) (hy : b ≤ y) : M y ≤ M b := by
    refine setIntegral_mono_on (laplaceMixtureDerivative μ n y (hb.trans_le hy)).2
      (laplaceMixtureDerivative μ n b hb).2 measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hy) ht'.le)) (pow_nonneg ht'.le _)
  have hbound (b y : ℝ) (hb : 0 < b) (hy : b ≤ y) :
      ‖Real.exp (-θ*y)*iteratedDeriv n W y‖ ≤ B b y := by
    rw [hf n y (hb.trans_le hy),norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    change Real.exp (-θ*y)*‖A*α^n*Real.exp (α*y)-(-1)^n*M y‖ ≤ _
    calc
      _ ≤ Real.exp (-θ*y)*(‖A*α^n*Real.exp (α*y)‖+‖(-1)^n*M y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ = |A*α^n| *Real.exp (-(θ-α)*y) + M y*Real.exp (-θ*y) := by
        have hN1 : ‖A*α^n*Real.exp (α*y)‖ = |A*α^n| *Real.exp (α*y) := by
          rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs]
        have hN2 : ‖(-1)^n*M y‖ = M y := by
          rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_of_nonneg (hm0 y)]
        rw [hN1,hN2,← he]
        ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (hm b y hb hy) (Real.exp_pos _).le) _
  intro b hb
  have hC : ContinuousOn (fun y : ℝ => Real.exp (-θ*y)*iteratedDeriv n W y) (Ioi b) :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-θ*y))).continuousOn.mul
      (fun y hy => (hd n y (hb.trans hy)).continuousAt.continuousWithinAt)
  have hI : IntegrableOn (B b) (Ioi b) :=
    ((exp_neg_integrableOn_Ioi b (sub_pos.mpr hθ)).const_mul |A*α^n|).add
      ((exp_neg_integrableOn_Ioi b hθ').const_mul (M b))
  apply hI.mono' (hC.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := b))] with y hy
  exact hbound b y hb (show b < y from hy).le

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    Tendsto L.ψ atTop atTop ∧
    0 < deriv L.ψ (phi L q) ∧
    0 < deriv L.ψ (phi L (q+r)) ∧
    (L.BoundedVariation → 0 < L.drift) ∧
    0 ≤ derivZeroPlus W ∧
    (∀ b ≥ 0, 0 < phi L (q+r)*g L q r W b) ∧
    (∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b)) ∧
    (∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 3 W y) (Ioi b)) ∧
    BddAbove (insert 0 {b : ℝ | 0 < b ∧ 0 ≤ h L q r W b}) := by
  let α := phi L q
  let θ := phi L (q+r)
  let A := (deriv L.ψ α)⁻¹
  obtain ⟨hα,hRoot,hDom⟩ := Bridges.positive_root_and_scale_transform_domain L hL q hq
  obtain ⟨hθ,hRtθ,hDθ⟩ := Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  have hlt : α < θ := (hDom θ hθ.le).2 (by rw [hRtθ.1.2]; linarith)
  obtain ⟨hδ,μ,hμ,_,_⟩ := cmScaleMixture L q hq W hW hcm hα hRoot.1.2
    (fun s hs => (hDom s (hα.trans hs).le).1 hs)
  obtain ⟨hδθ,_,_,_,_⟩ := cmScaleMixture L (q+r) (add_pos hq hr) V hV hcm hθ hRtθ.1.2
    (fun s hs => (hDθ s (hθ.trans hs).le).1 hs)
  letI : IsFiniteMeasure μ := hμ.1
  have hμ' (x : ℝ) (hx : 0 < x) :
      W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]
    dsimp [A,α]
    ring
  have hψ : Tendsto L.ψ atTop atTop := by
    apply tendsto_atTop.2
    intro p
    let k := max p 1
    have hk : 0 < k := zero_lt_one.trans_le (le_max_right _ _)
    obtain ⟨hφ,_,hD⟩ := Bridges.positive_root_and_scale_transform_domain L hL k hk
    filter_upwards [eventually_gt_atTop (phi L k)] with s hs
    exact (le_max_left _ _).trans ((hD s (hφ.trans hs).le).1 hs).le
  let c := classicalBarrier W
  have hh := h_identity L hL q r hq hr W V hW hV hcm
  obtain ⟨_,_,_,_,_,_,_,_,hc₂⟩ := remark3_2 L hL q r hq hr W V hW hV hcm
  have hw := weightedJets μ A α θ W hlt hθ hμ'
  have hg (b : ℝ) (hb : 0 ≤ b) : 0 < θ*g L q r W b :=
    mul_pos hθ ((resolvent L hL q r hq hr W V hW hV).2.2.2.2 b hb)
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨hψ,hδ,hδθ,(fun hbv => lt_of_not_ge (fun hl => hL.1 ⟨hbv,Or.inl hl⟩)),
    scaleFunction_derivZeroPlus_nonneg L q W hW,hg,hw 2,hw 3,⟨c,?_⟩⟩
  rintro b (rfl | ⟨hb,hpos⟩)
  · exact hc
  · by_contra! hbc
    have hA : StrictMonoOn (h L q r W) (Ici b) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici b) (fun x hx =>
        ((hh.1 x (hb.trans_le hx)).1.continuousAt.continuousWithinAt))
      intro x hx
      rw [interior_Ici] at hx
      rw [(hh.1 x (hb.trans hx)).1.deriv]
      exact mul_pos (mul_pos hr (Real.exp_pos _)) (hc₂ x (hbc.trans hx))
    have hb1 : b < b+1 := lt_add_of_pos_right _ zero_lt_one
    have hp1 := hA self_mem_Ici (mem_Ici.mpr hb1.le) hb1
    have hl : h L q r W (b+1) ≤ 0 := by
      apply ge_of_tendsto hh.2
      filter_upwards [eventually_ge_atTop (b+1)] with x hx
      exact hA.monotoneOn (mem_Ici.mpr hb1.le) (mem_Ici.mpr (hb1.le.trans hx)) hx
    exact (not_lt_of_ge hl) (hpos.trans_lt hp1)
