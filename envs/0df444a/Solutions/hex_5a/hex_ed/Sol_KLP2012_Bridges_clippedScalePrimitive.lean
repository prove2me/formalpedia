-- Prove2me | solution 1 for KLP2012.Bridges.clippedScalePrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:44:41.821504+00:00
-- url     : https://prove2.me/submissions/216fce64-caab-4d82-b806-355a6f2a6566

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (K : ℝ → ℝ) (hm : Monotone K) (hn : ∀ z,0≤K z)
    (hc : ContinuousOn K (Ici 0)) :
    let F (t : ℝ) := ∫ z in (0:ℝ)..(max t 0),K z
    Continuous F ∧ (∀ t≤0,F t=0) ∧
      (∀ R>0,∃ C : ℝ≥0,LipschitzOnWith C F (Iic R)) ∧
      (∀ t>0,HasDerivAt F (K t) t) := by
  intro F
  have hf : Continuous (fun x=>∫ z in (0:ℝ)..x,K z) :=
    intervalIntegral.continuous_primitive (fun a b=>hm.intervalIntegrable (a:=a) (b:=b)) 0
  refine ⟨hf.comp (continuous_id.max continuous_const),fun t ht=>by simp [F,max_eq_right ht],?_,?_⟩
  · intro R hR
    refine ⟨⟨K R,hn _⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro a ha b hb
    let u := max a 0
    let v := max b 0
    have hu : u≤R := max_le ha hR.le
    have hv : v≤R := max_le hb hR.le
    have hJ : F a-F b=(∫ z in v..u,K z) := by
      have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hm.intervalIntegrable (a:=0) (b:=v)) (hm.intervalIntegrable (a:=v) (b:=u))
      change (∫ z in (0:ℝ)..u,K z)-(∫ z in (0:ℝ)..v,K z)=_
      linarith
    rw [Real.dist_eq,Real.dist_eq,hJ]
    have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const (f:=K) (a:=v) (b:=u)
      (C:=K R) (fun z hz=>by
        rw [Real.norm_of_nonneg (hn z)]
        exact hm (hz.2.trans (max_le hv hu)))
    rw [Real.norm_eq_abs] at hNorm
    exact hNorm.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs a b 0) (hn _))
  · intro t ht
    have hKc : ContinuousAt K t := hc.continuousAt (Ici_mem_nhds ht)
    have H := intervalIntegral.integral_hasDerivAt_right
      (hm.intervalIntegrable (a:=0) (b:=t)) hm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hKc
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ht] with y hy
    change (∫ z in (0:ℝ)..max y 0,K z) = _
    rw [max_eq_left (mem_Ici.mp hy)]
