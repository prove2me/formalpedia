-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedClockShiftedScaleCenteredUniformLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:58:49.440479+00:00
-- url     : https://prove2.me/submissions/ddf70ea4-f031-43de-aef7-c75b028ce0e9

import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_c3.hex_be.Thm_Noba2018_Periodic_Bridges_actualKilledCenteredMoment
import Theorems.hex_50.hex_31.Thm_Noba2018_Periodic_Bridges_clockChiSquareRationalLimit
import Theorems.hex_11.hex_db.Thm_Noba2018_Periodic_Bridges_killedMassRectangle
import Theorems.hex_6f.hex_90.Thm_Noba2018_Periodic_Bridges_exponentialSquareTail
import Theorems.hex_bb.hex_c4.Thm_Noba2018_Periodic_Bridges_exponentialSquareModulus
import Theorems.hex_a2.hex_cb.Thm_Noba2018_Periodic_Bridges_uniformKilledTestExpectation
import Theorems.hex_39.hex_23.Thm_Noba2018_Periodic_Bridges_scaleFunctionGlobalMonotone
import Theorems.hex_1e.hex_a1.Thm_Noba2018_Periodic_Bridges_scaleExponentialGrowthFromLaplace
import Theorems.hex_84.hex_5a.Thm_Noba2018_Periodic_Bridges_shiftedScaleExponentialModulusBound
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q x : ℝ) (hq : 0 < q) (hx : 0 < x) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    (∀ r > 0, ∀ y : ℝ, M r y univ ≤ 1) ∧
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Icc 0 x,
      |(∫ w, W (x+X w) ∂M r y)-W x*(M r y).real univ| < ε := by
  letI : IsProbabilityMeasure P := L.isProbability
  let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  obtain ⟨hX,hτ,hSupp⟩ := Noba2018.Periodic.Bridges.killedClockMeasurableSupport L q
  have hMass (r : ℝ) (hr : 0 < r) (y : ℝ) : M r y univ ≤ 1 :=
    (Bridges.killedMassRectangle P (τ y) (hτ y) q r 0 hq.le hr le_rfl).1
  let s := phi L (q+1)
  have hRoot := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL (q+1) (by positivity)
  have hs : 0 < s := hRoot.1
  have hqs : q < L.ψ s := by
    change q < L.ψ (phi L (q+1))
    rw [hRoot.2.1.1.2]
    linarith
  have hInt : IntegrableOn (fun z : ℝ => Real.exp (-s*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 s hs.le hqs).1
  let f (z : ℝ) := W (x+z)
  have hF : Measurable f :=
    (Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone L q W hW).measurable.comp
      (measurable_const.add measurable_id)
  have hFcont : ContinuousAt f 0 := by
    have H := (hW.2.2.1 x hx.le).continuousAt (Ici_mem_nhds hx)
    have H' : ContinuousAt W (x+(0:ℝ)) := by simpa only [add_zero] using H
    exact H'.comp (continuous_const.add continuous_id).continuousAt
  have hGrow := Noba2018.Periodic.Bridges.scaleExponentialGrowthFromLaplace W s hs
    hW.2.1 hW.2.2.2.1 hInt
  obtain ⟨C,hC,hCbound⟩ := Noba2018.Periodic.Bridges.shiftedScaleExponentialModulusBound
    W x s _ hx.le hW.2.1 hGrow
  have hMod := Noba2018.Periodic.Bridges.exponentialSquareModulus f (-x) s C hC hFcont
    (by simpa only [f,add_zero] using hCbound)
    (fun d hd => Noba2018.Periodic.Bridges.exponentialSquareTail s d hs hd)
  let E (r : ℝ) := r/(r+(q-L.ψ (2*s)))-2*(r/(r+(q-L.ψ s)))+r/(r+q)
  have hE := Noba2018.Periodic.Bridges.clockChiSquareRationalLimit q (q-L.ψ s) (q-L.ψ (2*s))
  have hH := Noba2018.Periodic.Bridges.actualKilledCenteredMoment L q s hq hs
  have hU : ∀ᶠ r in atTop, ∀ y ∈ Icc 0 x, M r y univ ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact fun y _ => hMass r hr y
  have hS : ∀ᶠ r in atTop, ∀ y ∈ Icc 0 x, ∀ᵐ w ∂M r y, -x ≤ X w := by
    apply Eventually.of_forall
    intro r y hy
    exact (hSupp r y hy.1).mono (fun w hw => (neg_le_neg hy.2).trans hw)
  have hJ : ∀ᶠ r in atTop, ∀ y ∈ Icc 0 x, Integrable
      (fun w => (Real.exp (s*X w)-1)^2) (M r y) ∧
        (∫ w, (Real.exp (s*X w)-1)^2 ∂M r y) ≤ E r := by
    filter_upwards [hH] with r hr
    exact fun y _ => hr y
  let f₀ (z : ℝ) := f z-f 0
  have hf₀ : f₀ 0 = 0 := sub_self _
  have hMod₀ : ∀ ε > 0, ∃ C > 0, ∀ z ≥ -x,
      |f₀ z-f₀ 0| ≤ ε+C*(Real.exp (s*z)-1)^2 := by
    intro ε hε
    simpa only [f₀,sub_self,sub_zero] using hMod ε hε
  have H := Bridges.uniformKilledTestExpectation M (Icc 0 x) X hX
    f₀ (hF.sub measurable_const) s (-x) E hE hMod₀ hU hS hJ
    (by intro ε hε; exact Eventually.of_forall (fun r y hy => by simpa only [hf₀,abs_zero,zero_mul] using hε))
  refine ⟨hMass,?_⟩
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),H ε hε] with r hr hR
  intro y hy
  obtain ⟨hI,hSmall⟩ := hR y hy
  let μ := M r y
  letI : IsFiniteMeasure μ := ⟨(hMass r hr y).trans_lt ENNReal.one_lt_top⟩
  have he : (f₀ ∘ X) + (fun _ : Ω × ℝ => f 0) = f ∘ X := by
    funext w
    simp only [Pi.add_apply,Function.comp_apply,f₀,sub_add_cancel]
  have hF' : Integrable (f ∘ X) μ := by
    rw [← he]
    exact hI.add (integrable_const (f 0))
  have hE' : (∫ w, f₀ (X w) ∂μ) =
      (∫ w, f (X w) ∂μ)-f 0*μ.real univ := by
    have hF'' : Integrable (fun w : Ω × ℝ => f (X w)) μ := hF'
    unfold f₀
    rw [integral_sub hF'' (integrable_const (f 0)),integral_const,smul_eq_mul,mul_comm (μ.real univ)]
  change |(∫ w, f₀ (X w) ∂μ)-f₀ 0| < ε at hSmall
  rw [hE',hf₀,sub_zero] at hSmall
  simpa only [f,add_zero] using hSmall
