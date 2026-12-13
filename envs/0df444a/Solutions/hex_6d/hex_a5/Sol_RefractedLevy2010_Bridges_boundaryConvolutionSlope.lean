-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundaryConvolutionSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:49:49.288143+00:00
-- url     : https://prove2.me/submissions/4fe2983a-2914-4975-8acf-9d06cbf00fb4

import Mathlib

open Set Filter MeasureTheory
open scoped Topology

theorem solution (V g : ℝ → ℝ) (b c : ℝ) (hcb : c < b)
    (h0 : ∀ z < 0, V z = 0) (hV : ContinuousOn V (Ici 0))
    (hg : ContinuousOn g (Ici c)) :
    (∀ x ≤ b, (∫ z in b..x, V (x-z)*g z) = 0) ∧
    HasDerivWithinAt (fun x => ∫ z in b..x, V (x-z)*g z)
      (V 0 * g b) (Ici b) b := by
  let v : ℝ → ℝ := fun z => V (max 0 z)
  let g' : ℝ → ℝ := fun z => g (max c z)
  have hv : Continuous v :=
    hV.comp_continuous (continuous_const.max continuous_id) (fun z => mem_Ici.mpr (le_max_left _ z))
  have hg' : Continuous g' :=
    hg.comp_continuous (continuous_const.max continuous_id) (fun z => mem_Ici.mpr (le_max_left _ z))
  let J : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, v (x-(b+(x-b)*t))*g' (b+(x-b)*t)
  have hJ : Continuous J := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => v (p.1-(b+(p.1-b)*p.2))*g' (b+(p.1-b)*p.2))
    fun_prop
  have hJb : J b = V 0 * g b := by
    simp [J, v, g', max_eq_right hcb.le]
  have hI (x : ℝ) (hx : b ≤ x) : (∫ z in b..x, V (x-z)*g z) = (x-b)*J x := by
    have hE : (∫ z in b..x, V (x-z)*g z) = ∫ z in b..x, v (x-z)*g' z := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hx] at hz
      simp [v,g',max_eq_right (sub_nonneg.mpr hz.2),max_eq_right (hcb.le.trans hz.1)]
    rw [hE]
    have hSub := intervalIntegral.smul_integral_comp_mul_left
      (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ => v (x-(t+b))*g' (t+b)) (x-b)
    have hAdd := intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := x-b) (f := fun z : ℝ => v (x-z)*g' z) b
    calc
      _ = ∫ t in (0 : ℝ)..(x-b), v (x-(t+b))*g' (t+b) := by simpa using hAdd.symm
      _ = (x-b)*J x := by simpa [J,add_comm,smul_eq_mul] using hSub.symm
  refine ⟨?_,?_⟩
  · intro x hx
    rw [intervalIntegral.integral_of_ge hx]
    have hZ : EqOn (fun z => V (x-z)*g z) (fun _ => 0) (Ioc x b) :=
      fun z hz => by simp [h0 _ (sub_neg.mpr hz.1)]
    rw [setIntegral_congr_fun measurableSet_Ioc hZ,integral_zero,neg_zero]
  · have hD : HasDerivAt (fun x => (x-b)*J x) (V 0*g b) b := by
      rw [← hJb]
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hJ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : x - b ≠ 0 := sub_ne_zero.mpr (show x ≠ b from hx)
      rw [slope_fun_def_field]
      simp [hne]
    refine hD.hasDerivWithinAt.congr (fun x hx => hI x hx) (hI b le_rfl)
