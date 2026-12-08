-- Prove2me | solution 1 for Noba2018.Periodic.resolvent_uniform_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:04:54.88961+00:00
-- url     : https://prove2.me/submissions/d94ecc34-088a-4b68-a62a-8c4106969b60

import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_29.hex_e3.Thm_Noba2018_Periodic_Bridges_resolventLimitAlgebra
import Theorems.hex_37.hex_74.Thm_Noba2018_Periodic_Bridges_actualClockKernelMoments
import Theorems.hex_67.hex_e4.Thm_Noba2018_Periodic_Bridges_killedClockLevelExpectationLimits
import Theorems.hex_46.hex_78.Thm_Noba2018_Periodic_Bridges_killedClockShiftedScaleCenteredUniformLimit
import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_aa.hex_49.Thm_Noba2018_Periodic_Bridges_killedSurvivalGeometry
import Theorems.hex_da.hex_8c.Thm_Noba2018_Periodic_Bridges_discountedKilledClockMassModel
import Theorems.hex_d8.hex_02.Thm_Noba2018_Periodic_Bridges_resolventRatioUniformAssembly
import Theorems.hex_2b.hex_19.Thm_Noba2018_Periodic_Bridges_positiveScaleOfRiskModel
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)) :
    let A : ℝ → ℝ → ℝ → ℝ := (fun r b x => W x+r*Noba2018.Periodic.convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r))
    let B : ℝ → ℝ → ℝ := (fun r y => r*(V r y/(phi L (q+r))^2-Wdouble (V r) y))
    (∀ r > 0, ∀ b ≥ 0, ∀ x ≥ b,
      profile L q r W (V r) b x =
        r*A r b x/(phi L (q+r)*g L q r W b)+B r (x-b)) ∧
    (∀ b0 x : ℝ, 0 < b0 → b0 < classicalBarrier W → classicalBarrier W < x →
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ b ∈ Icc b0 (classicalBarrier W),
        |A r b x/W b-1| < ε ∧ |B r (x-b)-(x-b)| < ε) ∧
    (∀ y ≥ 0, Tendsto (fun r => B r y) atTop (𝓝 y)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let A (r b x : ℝ) := W x+r*Noba2018.Periodic.convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r)
  let B (r y : ℝ) := r*(V r y/(phi L (q+r))^2-Wdouble (V r) y)
  let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  have hθ (r : ℝ) (hr : 0 < r) : 0 < phi L (q+r) :=
    (Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL (q+r) (by positivity)).1
  have hg (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : 0 ≤ b) : 0 < g L q r W b :=
    (Noba2018.Periodic.resolvent L hL q r hq hr W (V r) hW (hV r hr)).2.2.2.2 b hb
  have hLinked (r : ℝ) (hr : 0 < r) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x) :=
    Noba2018.Periodic.Bridges.actualClockKernelMoments L hL q r hq hr W (V r) hW (hV r hr) b x hb hbx
  have hB (r : ℝ) (hr : 0 < r) (y : ℝ) (hy : 0 ≤ y) :
      (∫ w, y+X w ∂M r y) = B r y := by
    simpa only [B,sub_zero] using (hLinked r hr 0 y le_rfl hy).2.1
  obtain ⟨hBuni,hBlim⟩ := Noba2018.Periodic.Bridges.killedClockLevelExpectationLimits L q hq
  refine ⟨?_,?_,?_⟩
  · intro r hr b hb x hbx
    exact (Noba2018.Periodic.Bridges.resolventLimitAlgebra L q r W (V r) b x
      (hθ r hr).ne' (hg r hr b hb).ne').1
  · intro b0 x hb0 hbc hcx ε hε
    let a := x-classicalBarrier W
    have ha : 0 < a := sub_pos.mpr hcx
    have hc : 0 ≤ classicalBarrier W := ENNReal.toReal_nonneg
    have hax : a ≤ x := sub_le_self _ hc
    have hbnd (b : ℝ) (hb : b ∈ Icc b0 (classicalBarrier W)) : x-b ∈ Icc a x :=
      ⟨sub_le_sub_left hb.2 x, sub_le_self _ (hb0.le.trans hb.1)⟩
    obtain ⟨_,hτ,_⟩ := Noba2018.Periodic.Bridges.killedClockMeasurableSupport L q
    obtain ⟨hMono,hpos,_⟩ := Noba2018.Periodic.Bridges.killedSurvivalGeometry L
    obtain ⟨_,_,hMass⟩ := Noba2018.Periodic.Bridges.discountedKilledClockMassModel P
      τ hτ hMono q a hq.le (Eventually.of_forall (fun w => hpos w a ha))
    let C (r b : ℝ) := (M r (x-b)).real univ
    let H (r b : ℝ) := ∫ w, W (x+X w) ∂M r (x-b)
    have hA (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : b ∈ Icc b0 (classicalBarrier W)) :
        A r b x = W x-H r b+W b*C r b := by
      have hB₀ : 0 ≤ b := hb0.le.trans hb.1
      have hB₁ : b ≤ x := hb.2.trans hcx.le
      have hK := hLinked r hr b x hB₀ hB₁
      have hQ := (Noba2018.Periodic.Bridges.resolventLimitAlgebra L q r W (V r) b x
        (hθ r hr).ne' (hg r hr b hB₀).ne').2
      change A r b x = _ at hQ
      unfold H C
      rw [hK.1,hK.2.2]
      exact hQ
    have hHU := (Bridges.killedClockShiftedScaleCenteredUniformLimit L hL q x hq
      (ha.trans_le hax) W hW).2
    have hC (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ r in atTop, ∀ b ∈ Icc b0 (classicalBarrier W), |C r b-1| < δ :=
      (hMass δ hδ).mono (fun r hr b hb => hr (x-b) (hbnd b hb).1)
    have hH (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ r in atTop, ∀ b ∈ Icc b0 (classicalBarrier W), |H r b-W x| < δ := by
      let e := δ/2/(|W x|+1)
      have hd : 0 < |W x|+1 := by positivity
      have he : 0 < e := div_pos (half_pos hδ) hd
      filter_upwards [hHU (δ/2) (half_pos hδ),hC e he] with r hr hR
      intro b hb
      have hy := hbnd b hb
      have hGrad : |H r b-W x*C r b| < δ/2 :=
        hr (x-b) ⟨ha.le.trans hy.1,hy.2⟩
      have hp : |W x*(C r b-1)| ≤ δ/2 := by
        rw [abs_mul]
        calc
          _ ≤ (|W x|+1)*e := mul_le_mul (by linarith) (hR b hb).le (abs_nonneg _) hd.le
          _ = δ/2 := by dsimp [e]; field_simp [hd.ne']
      rw [show H r b-W x = (H r b-W x*C r b)+W x*(C r b-1) by ring]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hWP := Noba2018.Periodic.Bridges.positiveScaleOfRiskModel L hL q hq W hW b0 hb0
    have hWm (b : ℝ) (hb : b ∈ Icc b0 (classicalBarrier W)) : W b0 ≤ W b :=
      hW.2.2.2.1 hb0.le (hb0.le.trans hb.1) hb.1
    have hAU := Noba2018.Periodic.Bridges.resolventRatioUniformAssembly
      (fun r b => A r b x) C H W b0 (classicalBarrier W) x hWP hWm hA hH hC ε hε
    filter_upwards [eventually_gt_atTop (0:ℝ),hAU,hBuni a x ha hax ε hε] with r hr hR hZ
    intro b hb
    refine ⟨hR b hb, ?_⟩
    change |B r (x-b)-(x-b)| < ε
    rw [← hB r hr (x-b) (ha.le.trans (hbnd b hb).1)]
    exact hZ (x-b) (hbnd b hb)
  · intro y hy
    change Tendsto (fun r => B r y) atTop (𝓝 y)
    apply (hBlim y hy).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact hB r hr y hy
