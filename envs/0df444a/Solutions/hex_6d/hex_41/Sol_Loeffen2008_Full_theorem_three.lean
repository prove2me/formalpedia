-- Prove2me | solution 1 for Loeffen2008.Full.theorem_three
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:17:02.996227+00:00
-- url     : https://prove2.me/submissions/20914eaf-62be-4442-95e8-86d852165802

import Theorems.hex_84.hex_be.Thm_Loeffen2008_Full_theorem_two
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
import Theorems.hex_7e.hex_16.Thm_Noba2018_Periodic_curvatureFromLaplaceMixture
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (μ : ℝ → ℝ) (hμ : ContDiffOn ℝ ⊤ μ (Ioi 0))
    (hcm : ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n μ (Ioi 0) x)
    (hdensity : X.ν = volume.withDensity
      (fun z : ℝ => if z < 0 then ENNReal.ofReal (μ (-z)) else 0)) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧ ContDiffOn ℝ ⊤ W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi 0) (deriv W) ∧
      MonotoneOn (scaleDeriv W) (Ici a) ∧
      (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a)) := by
  have scaleDerivMonotoneAtGreatest : ∀ (W : ℝ → ℝ) (a : ℝ)
    (hcv : ConvexOn ℝ (Ioi 0) (deriv W))
    (ha : IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ z : ℝ, 0 ≤ z →
      scaleDeriv W b ≤ scaleDeriv W z} a),
  MonotoneOn (scaleDeriv W) (Ici a) := by
    intro W a hcv ha
    let S : Set ℝ := {b | 0 ≤ b ∧ ∀ z : ℝ, 0 ≤ z → scaleDeriv W b ≤ scaleDeriv W z}
    have ham : a ∈ S := ha.1
    have ha0 : 0 ≤ a := ham.1
    intro x hx y hy hxy
    change a ≤ x at hx
    change a ≤ y at hy
    rcases eq_or_lt_of_le hx with rfl | hax
    · exact ham.2 y (ha0.trans hy)
    rcases eq_or_lt_of_le hxy with rfl | hxy'
    · rfl
    have hx0 : 0 < x := ha0.trans_lt hax
    have hy0 : 0 < y := hx0.trans hxy'
    have hex : ∃ t : ℝ, 0 < t ∧ t < x ∧ deriv W t ≤ deriv W x := by
      rcases eq_or_lt_of_le ha0 with haZ | haP
      · have hnot : x ∉ S := fun hxS => (not_le_of_gt hax) (ha.2 hxS)
        have hs : scaleDeriv W a < scaleDeriv W x := by
          refine lt_of_le_of_ne (ham.2 x hx0.le) ?_
          intro h
          exact hnot ⟨hx0.le, fun z hz => h ▸ ham.2 z hz⟩
        have hl : Filter.liminf (fun t => ((deriv W t : ℝ) : EReal)) (𝓝[>] (0:ℝ)) <
            ((deriv W x : ℝ) : EReal) := by
          rw [← haZ] at hs
          simpa [scaleDeriv,derivZeroPlus,hx0.ne'] using hs
        have hf := frequently_lt_of_liminf_lt (h := hl)
        obtain ⟨t, hlt, ht⟩ := (hf.and_eventually (Ioo_mem_nhdsGT hx0)).exists
        exact ⟨t,ht.1,ht.2,le_of_lt (EReal.coe_lt_coe_iff.mp hlt)⟩
      · have hle := ham.2 x hx0.le
        simp only [scaleDeriv,haP.ne',hx0.ne',if_false,EReal.coe_le_coe_iff] at hle
        exact ⟨a,haP,hax,hle⟩
    obtain ⟨t, ht0, htx, htxd⟩ := hex
    have h := hcv.secant_mono_aux1 ht0 hy0 htx hxy'
    have hcoef : 0 < x-t := sub_pos.mpr htx
    have hcomparison : (x-t)*deriv W x ≤ (x-t)*deriv W y := by
      nlinarith [mul_le_mul_of_nonneg_left htxd (sub_nonneg.mpr hxy'.le)]
    have hr := le_of_mul_le_mul_left hcomparison hcoef
    simpa only [scaleDeriv,hx0.ne',hy0.ne',if_false,EReal.coe_le_coe_iff] using hr
  classical
  have hcμ : ContinuousOn (fun y : ℝ => μ (-y)) (Iio 0) :=
    hμ.continuousOn.comp continuous_neg.continuousOn (fun y hy => by
      change 0 < -y
      exact neg_pos.mpr (mem_Iio.mp hy))
  have hmμ : Measurable (fun y : ℝ => if y < 0 then μ (-y) else 0) := by
    convert hcμ.measurable_piecewise (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const
      measurableSet_Iio using 1
    ext y
    by_cases h : y < 0 <;> simp [Set.piecewise, h]
  have hnnμ : ∀ x > 0, 0 ≤ μ x := by
    intro x hx
    simpa using hcm 0 x hx
  have hc : KLP2012.CompletelyMonotoneDensity X := by
    refine ⟨μ, ⟨hmμ,hnnμ,hdensity⟩, hμ, ?_⟩
    intro n x hx
    have hcAt : ContDiffAt ℝ n μ x :=
      (hμ.contDiffAt (Ioi_mem_nhds hx)).of_le le_top
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi (0 : ℝ)) hcAt hx]
    exact hcm n x hx
  have hRisk : Noba2018.Periodic.RiskModel X := ⟨hX,inferInstance,hcomplete⟩
  obtain ⟨hα,hRoot,hDom⟩ :=
    Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain X hRisk q hq
  obtain ⟨hδ,η,hη,_,_⟩ := Noba2018.Periodic.cmScaleMixture X q hq W hW hc hα hRoot.1.2
    (fun s hs => (hDom s (hα.trans hs).le).1 hs)
  let A := (deriv X.ψ (Noba2018.Periodic.phi X q))⁻¹
  letI : IsFiniteMeasure η := hη.1
  have hMix : ∀ x > 0, W x =
      A * Real.exp (Noba2018.Periodic.phi X q*x) -
        ∫ t in Ioi (0:ℝ), Real.exp (-x*t) ∂η := by
    intro x hx
    simpa [A, div_eq_mul_inv, mul_comm] using hη.2.2 x hx
  have hSmooth := Noba2018.Periodic.laplaceMixtureAnalytic η A
    (Noba2018.Periodic.phi X q) W hMix
  have hThird := (Noba2018.Periodic.curvatureFromLaplaceMixture η A
    (Noba2018.Periodic.phi X q) W (inv_pos.mpr hδ) hα hMix).1
  have hDerivC : ContinuousOn (deriv W) (Ioi 0) :=
    (hSmooth.deriv_of_isOpen (m := 0) isOpen_Ioi (by simp)).continuousOn
  have hStrict : StrictConvexOn ℝ (Ioi 0) (deriv W) := by
    apply strictConvexOn_of_deriv2_pos (convex_Ioi 0) hDerivC
    intro x hx
    rw [interior_Ioi] at hx
    rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_succ']
    exact hThird x hx
  have hThm2 := Loeffen2008.Full.theorem_two X hX hcomplete q hq W hW
    ⟨hSmooth.of_le le_top, fun _ => hSmooth.of_le le_top⟩
  dsimp only at hThm2 ⊢
  have hmono := scaleDerivMonotoneAtGreatest W _ hStrict.convexOn hThm2.1
  exact ⟨hThm2.1,hSmooth,hStrict,hmono,hThm2.2 hmono⟩
