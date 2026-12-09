-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.barrierRatioDerivativeSqueeze
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:19.96682+00:00
-- url     : https://prove2.me/submissions/df21eabc-2b02-4a4e-9848-98331b15fddd

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Two local geometric-mesh bounds identify the discounted cash at the
barrier by the ordinary derivative of its second scale function. -/
theorem solution (Z : ℝ → ℝ) (b g : ℝ) (hb : 0 < b) (hg : 0 < g)
    (hD : HasDerivAt Z g b) (v : ℝ≥0∞)
    (h : ∀ s ∈ Ioo (0 : ℝ) b, Z (b-s) < Z b → Z b < Z (b+s) →
      ENNReal.ofReal (s*Z (b-s)/(Z b-Z (b-s))) ≤ v ∧
      v ≤ ENNReal.ofReal (s*Z (b+s)/(Z (b+s)-Z b))) :
    v = ENNReal.ofReal (Z b/g) := by
  have hDiffR : Tendsto (fun s : ℝ => (Z (b+s)-Z b)/s) (𝓝[>] 0) (𝓝 g) := by
    refine hD.tendsto_slope_zero_right.congr fun s => ?_
    rw [div_eq_inv_mul]
    rfl
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝[>] (0:ℝ)) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have H := (continuous_neg.continuousAt : ContinuousAt (fun s : ℝ => -s) 0).tendsto
      simpa only [neg_zero] using H.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0 : ℝ))] with s hs
      exact neg_neg_of_pos (show 0 < s from hs)
  have hDiffL : Tendsto (fun s : ℝ => (Z b-Z (b-s))/s) (𝓝[>] 0) (𝓝 g) := by
    refine (hD.tendsto_slope_zero_left.comp hneg).congr fun s => ?_
    simp [Function.comp_def,sub_eq_add_neg,div_eq_inv_mul]
    ring
  have hsub : Tendsto (fun s : ℝ => b-s) (𝓝[>] 0) (𝓝 b) := by
    have H := (show Continuous (fun s : ℝ => b-s) by fun_prop).continuousAt (x := (0 : ℝ))
    exact (by simpa only [sub_zero] using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hadd : Tendsto (fun s : ℝ => b+s) (𝓝[>] 0) (𝓝 b) := by
    have H := (show Continuous (fun s : ℝ => b+s) by fun_prop).continuousAt (x := (0 : ℝ))
    exact (by simpa only [add_zero] using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hczR : Tendsto (fun s : ℝ => Z (b+s)) (𝓝[>] 0) (𝓝 (Z b)) :=
    hD.continuousAt.tendsto.comp hadd
  have hczL : Tendsto (fun s : ℝ => Z (b-s)) (𝓝[>] 0) (𝓝 (Z b)) :=
    hD.continuousAt.tendsto.comp hsub
  have hL : Tendsto (fun s : ℝ => ENNReal.ofReal (s*Z (b-s)/(Z b-Z (b-s))))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Z b/g))) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hczL.div hDiffL hg.ne')).congr fun s => ?_
    simp only [Function.comp_apply,Pi.div_apply]
    rw [div_div_eq_mul_div,mul_comm]
  have hR : Tendsto (fun s : ℝ => ENNReal.ofReal (s*Z (b+s)/(Z (b+s)-Z b)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Z b/g))) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hczR.div hDiffR hg.ne')).congr fun s => ?_
    simp only [Function.comp_apply,Pi.div_apply]
    rw [div_div_eq_mul_div,mul_comm]
  have hE : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 b ∧ Z (b-s) < Z b ∧ Z b < Z (b+s) := by
    have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 b := (nhdsGT_basis 0).mem_of_mem hb
    have hDl := hDiffL.eventually (Ioi_mem_nhds hg)
    have hDr := hDiffR.eventually (Ioi_mem_nhds hg)
    filter_upwards [hI,hDl,hDr] with s hs hsl hsr
    exact ⟨hs,sub_pos.mp ((div_pos_iff_of_pos_right hs.1).mp hsl),
      sub_pos.mp ((div_pos_iff_of_pos_right hs.1).mp hsr)⟩
  exact le_antisymm (ge_of_tendsto hR (hE.mono fun s hs => (h s hs.1 hs.2.1 hs.2.2).2))
    (le_of_tendsto hL (hE.mono fun s hs => (h s hs.1 hs.2.1 hs.2.2).1))
