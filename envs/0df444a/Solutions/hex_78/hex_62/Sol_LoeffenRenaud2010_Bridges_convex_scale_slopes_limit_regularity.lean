-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.convex_scale_slopes_limit_regularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:18:21.084345+00:00
-- url     : https://prove2.me/submissions/70ebb065-cdb8-446c-9810-f883adb9fb43

import Theorems.hex_80.hex_f4.Thm_LoeffenRenaud2010_Bridges_convex_derivative_family_uniform_local_lip
import Theorems.hex_03.hex_06.Thm_LoeffenRenaud2010_Bridges_uniform_secant_error_of_lipschitz_derivative
import Theorems.hex_ba.hex_65.Thm_LoeffenRenaud2010_Bridges_derivative_limit_from_uniform_secants
import Theorems.hex_bc.hex_26.Thm_LoeffenRenaud2010_lemma23
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set Filter Metric
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (hF : ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)))
    (hreg : ∀ n, ContDiffOn ℝ 1 (F n) (Ioi 0))
    (hLog : ∀ n, LoeffenRenaud2010.LogConvex (deriv (F n))) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  have hd (n : ℕ) (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ (F n) u :=
    ((hreg n).differentiableOn (by norm_num) u hu).differentiableAt (Ioi_mem_nhds hu)
  have he (n : ℕ) : ConvexOn ℝ (Ioi 0) (deriv (F n)) ∧ ∀ x > 0, 0 ≤ deriv (F n) x := by
    rcases hLog n with h0 | ⟨hp,hl⟩
    · exact ⟨(convexOn_const 0 (convex_Ioi _)).congr (fun _ hx => (h0 _ hx).symm),
        fun x hx => (h0 x hx).symm.le⟩
    · have hcv : ConvexOn ℝ (Ioi 0) (fun x => Real.exp (Real.log (deriv (F n) x))) := by
        refine ⟨hl.1,?_⟩
        intro x hx y hy a b ha hb hab
        exact (Real.exp_le_exp.mpr (hl.2 hx hy ha hb hab)).trans
          (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
      exact ⟨hcv.congr (fun x hx => Real.exp_log (hp x hx)),fun x hx => (hp x hx).le⟩
  have hL := LoeffenRenaud2010.Bridges.convex_derivative_family_uniform_local_lip F W hF hreg
    (fun n => (he n).1) (fun n => (he n).2)
  have hD (x : ℝ) (hx : 0 < x) :
      HasDerivAt W (deriv W x) x ∧ Tendsto (fun n => deriv (F n) x) atTop (𝓝 (deriv W x)) := by
    obtain ⟨d,hd0,hdx,M,hM,hLip⟩ := hL x hx
    have ha : 0 < x-d := sub_pos.mpr hdx
    have hsub : Icc (x-d) (x+d) ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
    have hbox (y : ℝ) (hy : |y-x| < d) : y ∈ Icc (x-d) (x+d) := by
      have hh := abs_lt.mp hy
      exact ⟨by linarith,by linarith⟩
    have hxbox : x ∈ Icc (x-d) (x+d) := hbox x (by simpa)
    obtain ⟨s,hS,hDer⟩ := LoeffenRenaud2010.Bridges.derivative_limit_from_uniform_secants
      F W (fun n => deriv (F n) x) x d M hd0 hM (fun y hy => hF y (hsub (hbox y hy)))
      (fun n y hne hy => LoeffenRenaud2010.Bridges.uniform_secant_error_of_lipschitz_derivative
        (F n) (x-d) (x+d) M hM ((hreg n).continuousOn.mono hsub)
        (fun z hz => hd n z (ha.trans hz.1)) (fun y hy z hz => hLip n y z hy hz) x y hxbox (hbox y hy) hne)
    rw [hDer.deriv]
    exact ⟨hDer,hS⟩
  have hdiff : DifferentiableOn ℝ W (Ioi 0) := fun x hx => (hD x hx).1.differentiableAt.differentiableWithinAt
  have hCont : ContinuousOn (deriv W) (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    obtain ⟨d,hd0,hdx,M,hM,hLip⟩ := hL x hx0
    apply ContinuousAt.continuousWithinAt
    apply Metric.continuousAt_iff.2
    intro ε hε
    let r := min d (ε/(M+1))
    have hr : 0 < r := lt_min hd0 (div_pos hε (by linarith))
    refine ⟨r,hr,?_⟩
    intro y hy
    have hyd : |y-x| < d := (show |y-x| < r by simpa only [Real.dist_eq] using hy).trans_le (min_le_left _ _)
    have hbox := abs_lt.mp hyd
    have hy0 : 0 < y := by linarith [hbox.1]
    have hey := ((hD y hy0).2.sub (hD x hx0).2).abs
    have hh := le_of_tendsto' hey (fun n => hLip n y x ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
    have hyε : |y-x| < ε/(M+1) :=
      (show |y-x| < r by simpa only [Real.dist_eq] using hy).trans_le (min_le_right _ _)
    have hStrict := (lt_div_iff₀ (show 0 < M+1 by linarith)).1 hyε
    rw [Real.dist_eq]
    exact hh.trans_lt (by nlinarith [abs_nonneg (y-x)])
  refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi (0 : ℝ))).2
    ⟨hdiff,hCont.congr (fun x hx => (derivWithin_of_mem_nhds (Ioi_mem_nhds (mem_Ioi.mp hx))))⟩,?_⟩
  exact LoeffenRenaud2010.lemma23.2 W F hdiff (fun n => (hreg n).differentiableOn (by norm_num)) hF hLog
