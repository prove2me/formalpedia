-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveAveragePrimitiveDominance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:51:17.157708+00:00
-- url     : https://prove2.me/submissions/e4246de8-5d21-4df0-aace-c740d267d806

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (l u ε x : ℝ) (hx : x ∈ Ioo l (u-ε))
    (H f k ρ : ℝ → ℝ) (hH : AntitoneOn H (Icc l u))
    (hf : ∀ y, 0 ≤ f y) (hk : Antitone k) (hρ : ∀ t > 0, 0 ≤ ρ t)
    (hI : ∀ y ∈ Icc l (u-ε), IntegrableOn (fun t => ρ t*H (y+t)) (Ioo 0 ε))
    (hfI : IntegrableOn (fun t => ρ t*f (x+t)) (Ioo 0 ε))
    (hkfI : IntegrableOn (fun t => ρ t*(k (x+t)*f (x+t))) (Ioo 0 ε))
    (G : ℝ)
    (hD : HasDerivAt (fun y => ∫ t in Ioo 0 ε, ρ t*H (y+t))
      (G-(∫ t in Ioo 0 ε, ρ t*(k (x+t)*f (x+t)))) x) :
    G ≤ k x*(∫ t in Ioo 0 ε, ρ t*f (x+t)) := by
  let A (y : ℝ) := ∫ t in Ioo 0 ε, ρ t*H (y+t)
  have hAA : AntitoneOn A (Icc l (u-ε)) := by
    intro a ha b hb hab
    apply integral_mono_ae (hI b hb) (hI a ha)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have H₁ : a+t ∈ Icc l u := ⟨by linarith [ha.1,ht.1],by linarith [ha.2,ht.2]⟩
    have H₂ : b+t ∈ Icc l u := ⟨by linarith [hb.1,ht.1],by linarith [hb.2,ht.2]⟩
    exact mul_le_mul_of_nonneg_left (hH H₁ H₂ (by linarith)) (hρ t ht.1)
  have hD₁ : G ≤ ∫ t in Ioo 0 ε, ρ t*(k (x+t)*f (x+t)) := by
    have H : derivWithin A (Icc l (u-ε)) x ≤ 0 := hAA.derivWithin_nonpos
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),hD.deriv] at H
    exact sub_nonpos.mp H
  refine hD₁.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae hkfI (hfI.const_mul _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  calc
    _ ≤ ρ t*(k x*f (x+t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk (by linarith [ht.1])) (hf _)) (hρ _ ht.1)
    _ = _ := by ring
