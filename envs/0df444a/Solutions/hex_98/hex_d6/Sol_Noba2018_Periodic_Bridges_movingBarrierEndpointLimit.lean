-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.movingBarrierEndpointLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:06:12.220061+00:00
-- url     : https://prove2.me/submissions/e1dbb22e-c9a2-4d11-9ed2-b8258c33ba9b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_29.hex_e3.Thm_Noba2018_Periodic_Bridges_resolventLimitAlgebra
import Theorems.hex_37.hex_74.Thm_Noba2018_Periodic_Bridges_actualClockKernelMoments
import Theorems.hex_46.hex_78.Thm_Noba2018_Periodic_Bridges_killedClockShiftedScaleCenteredUniformLimit
import Theorems.hex_46.hex_64.Thm_Noba2018_Periodic_Bridges_killedClockIncrementUniformLimit
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r))
    (b : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hb : Tendsto b atTop (𝓝 x)) (hbx : ∀ᶠ r in atTop, b r ∈ Icc 0 x) :
    let A (r : ℝ) := W x+r*Noba2018.Periodic.convolution W (V r) (b r) x-r*W (b r)*Wbar (V r) (x-b r)-V r (x-b r)*g L q r W (b r)/phi L (q+r)
    let B (r : ℝ) := r*(V r (x-b r)/(phi L (q+r))^2-Wdouble (V r) (x-b r))
    Tendsto A atTop (𝓝 (W x)) ∧ Tendsto B atTop (𝓝 0) := by
  let A (r : ℝ) := W x+r*Noba2018.Periodic.convolution W (V r) (b r) x-r*W (b r)*Wbar (V r) (x-b r)-V r (x-b r)*g L q r W (b r)/phi L (q+r)
  let B (r : ℝ) := r*(V r (x-b r)/(phi L (q+r))^2-Wdouble (V r) (x-b r))
  let y (r : ℝ) := x-b r
  let τ (z : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X z) 0 w
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  let M (r z : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ z w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  let C (r : ℝ) := (M r (y r)).real univ
  let H (r : ℝ) := ∫ w, W (x+X w) ∂M r (y r)
  let J (r : ℝ) := ∫ w, X w ∂M r (y r)
  have hy : ∀ᶠ r in atTop, y r ∈ Icc 0 x :=
    hbx.mono (fun r hr => ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩)
  obtain ⟨hMU,hCU⟩ := Bridges.killedClockShiftedScaleCenteredUniformLimit L hL q x hq hx W hW
  have hIU := Bridges.killedClockIncrementUniformLimit L q x hq hx.le
  have hCL : Tendsto (fun r => H r-W x*C r) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hCU ε hε,hy] with r hr hry
    simpa only [Real.dist_eq,sub_zero,H,C] using hr (y r) hry
  have hJL : Tendsto J atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hIU ε hε,hy] with r hr hry
    simpa only [Real.dist_eq,sub_zero,J] using (hr (y r) hry).2
  have hCb : ∀ᶠ r in atTop, |C r| ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [abs_of_nonneg (show 0 ≤ C r from ENNReal.toReal_nonneg)]
    have hraw : (M r (y r)) univ ≤ 1 := hMU r hr (y r)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa only [ENNReal.ofReal_one] using hraw)
  have hY : Tendsto y atTop (𝓝 0) := by
    simpa only [y,sub_self] using (tendsto_const_nhds (x := x)).sub hb
  have hWcont : ContinuousAt W x := (hW.2.2.1 x hx.le).continuousAt (Ici_mem_nhds hx)
  have hWlim : Tendsto (fun r => W (b r)-W x) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self] using (hWcont.tendsto.comp hb).sub_const (W x)
  have hWp := bdd_le_mul_tendsto_zero' 1 hCb hWlim
  have hYp := bdd_le_mul_tendsto_zero' 1 hCb hY
  constructor
  · have hL' := ((tendsto_const_nhds (x := W x)).sub hCL).add hWp
    rw [sub_zero,add_zero] at hL'
    apply hL'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hbx] with r hr hrb
    have HH := Bridges.actualClockKernelMoments L hL q r hq hr W (V r) hW (hV r hr) (b r) x hrb.1 hrb.2
    have hθ := (Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)).1
    have hg := (resolvent L hL q r hq hr W (V r) hW (hV r hr)).2.2.2.2 (b r) hrb.1
    have HQ := (Bridges.resolventLimitAlgebra L q r W (V r) (b r) x hθ.ne' hg.ne').2
    have hE : A r = W x-H r+W (b r)*C r := by
      change A r = _ at HQ
      unfold H C y
      rw [HH.1,HH.2.2]
      exact HQ
    change W x-(H r-W x*C r)+C r*(W (b r)-W x) = A r
    rw [hE]
    ring
  · have hL' := hYp.add hJL
    rw [add_zero] at hL'
    apply hL'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hbx,hy,hIU 1 zero_lt_one] with r hr hrb hry hI
    let μ := M r (y r)
    letI : IsFiniteMeasure μ := ⟨(hMU r hr (y r)).trans_lt ENNReal.one_lt_top⟩
    have E : (∫ w, y r+X w ∂μ) = C r*y r+J r := by
      rw [integral_add (integrable_const (y r)) (hI (y r) hry).1,integral_const,smul_eq_mul] <;> rfl
    have HH := Bridges.actualClockKernelMoments L hL q r hq hr W (V r) hW (hV r hr) (b r) x hrb.1 hrb.2
    exact E.symm.trans HH.2.1
