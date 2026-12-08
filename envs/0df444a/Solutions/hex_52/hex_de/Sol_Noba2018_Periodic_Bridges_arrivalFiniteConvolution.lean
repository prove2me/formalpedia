-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.arrivalFiniteConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:13:05.452489+00:00
-- url     : https://prove2.me/submissions/59d3e8ef-f3f7-4d81-883c-72193c4b636a

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_0b.hex_0d.Thm_LoeffenRenaud2010_Bridges_scale_window_triangle
open MeasureTheory Set
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (A b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x)
    (hW : ContinuousOn W (Ici 0)) (hV : ContinuousOn V (Ici 0)) :
    (∫ y in (0:ℝ)..x, V (x-y)*(A*W (min b y)+max 0 (y-b))) =
      A*(∫ y in (0:ℝ)..x, V (x-y)*W y) -
      A*(∫ y in (0:ℝ)..(x-b), V y*W (x-y)) +
      A*W b*(∫ y in (0:ℝ)..(x-b), V y) +
      (∫ z in (0:ℝ)..(x-b), ∫ y in (0:ℝ)..z, V y) := by
  let f (y : ℝ) := V (x-y)*W y
  let p (y : ℝ) := V (x-y)*(A*W (min b y)+max 0 (y-b))
  let q (y : ℝ) := V y*(A*W b+(x-b-y))
  have hx : 0 ≤ x := hb.trans hbx
  have hd : 0 ≤ x-b := sub_nonneg.mpr hbx
  have hfc : ContinuousOn f (Icc 0 x) :=
    (hV.comp (continuous_const.sub continuous_id).continuousOn
      (fun y hy => sub_nonneg.mpr hy.2)).mul (hW.mono Icc_subset_Ici_self)
  have hpc : ContinuousOn p (Icc 0 x) := by
    refine (hV.comp (continuous_const.sub continuous_id).continuousOn
      (fun y hy => sub_nonneg.mpr hy.2)).mul ?_
    have hm : ContinuousOn (fun y => W (min b y)) (Icc 0 x) :=
      hW.comp (continuous_const.min continuous_id).continuousOn (fun y hy => le_min hb hy.1)
    exact (continuousOn_const.mul hm).add
      (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
  have hI {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 x)) {a c : ℝ}
      (ha : 0 ≤ a) (hc : c ≤ x) (h : a ≤ c) : IntervalIntegrable g volume a c :=
    (hg.mono (show uIcc a c ⊆ Icc 0 x by rw [uIcc_of_le h]; exact Icc_subset_Icc ha hc)).intervalIntegrable
  have hp₁ : ∫ y in (0:ℝ)..b, p y = A*(∫ y in (0:ℝ)..b, f y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hb] at hy
    simp [p,f,min_eq_right hy.2,max_eq_left (sub_nonpos.mpr hy.2)]
    ring
  have hp₂ : ∫ y in b..x, p y = ∫ y in (0:ℝ)..(x-b), q y := by
    have H := intervalIntegral.integral_comp_sub_left (a := b) (b := x) q x
    rw [sub_self] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hbx] at hy
    simp only [p,q,min_eq_left hy.1,max_eq_right (sub_nonneg.mpr hy.1)]
    ring_nf
  have hf₂ : ∫ y in b..x, f y = ∫ y in (0:ℝ)..(x-b), V y*W (x-y) := by
    have H := intervalIntegral.integral_comp_sub_left (a := b) (b := x)
      (fun z => V z*W (x-z)) x
    simpa [f] using H
  have hq : (∫ y in (0:ℝ)..(x-b), q y) =
      A*W b*(∫ y in (0:ℝ)..(x-b), V y) +
      (∫ z in (0:ℝ)..(x-b), ∫ y in (0:ℝ)..z, V y) := by
    have hVc : ContinuousOn V (uIcc (0:ℝ) (x-b)) := hV.mono
      (by rw [uIcc_of_le hd]; exact Icc_subset_Ici_self)
    have h1 : IntervalIntegrable (fun y => (A*W b)*V y) volume 0 (x-b) :=
      (continuousOn_const.mul hVc).intervalIntegrable
    have h2 : IntervalIntegrable (fun y => (x-b-y)*V y) volume 0 (x-b) :=
      (((continuous_const.sub continuous_id).continuousOn).mul hVc).intervalIntegrable
    rw [LoeffenRenaud2010.Bridges.scale_window_triangle V (x-b) hd hV,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add h1 h2]
    congr 1
    funext y
    dsimp [q]
    ring
  change (∫ y in (0:ℝ)..x, p y) =
    A*(∫ y in (0:ℝ)..x, f y) - A*(∫ y in (0:ℝ)..(x-b), V y*W (x-y)) +
      A*W b*(∫ y in (0:ℝ)..(x-b), V y) +
      (∫ z in (0:ℝ)..(x-b), ∫ y in (0:ℝ)..z, V y)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI hpc le_rfl hbx hb) (hI hpc hb le_rfl hbx),
    ← intervalIntegral.integral_add_adjacent_intervals (hI hfc le_rfl hbx hb) (hI hfc hb le_rfl hbx),
    hp₁,hp₂,hf₂,hq]
  ring
