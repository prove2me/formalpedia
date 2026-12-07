-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_subset_image_of_injOn_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T12:38:59.287469+00:00
-- url     : https://prove2.me/submissions/a5bfba9e-09e3-43d5-827c-cfc0f7f0f24b

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Field.Basic



namespace FiniteEnergyPlane

theorem exists_pos_subset_image_of_injOn_Ioo_aux (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Ioo (-a) a)) (hi : Set.InjOn f (Set.Ioo (-a) a)) :
    ∃ η > 0, ∀ y : ℝ, |y - f 0| < η → ∃ τ ∈ Set.Ioo (-a) a, f τ = y := by
  have hs : -(a / 2) ∈ Set.Ioo (-a) a := ⟨by linarith, by linarith⟩
  have ht : a / 2 ∈ Set.Ioo (-a) a := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha⟩
  have hsub : Set.Icc (-(a / 2)) (a / 2) ⊆ Set.Ioo (-a) a := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcI : ContinuousOn f (Set.Icc (-(a / 2)) (a / 2)) := hc.mono hsub
  have hst : -(a / 2) ≤ a / 2 := by linarith
  rcases hc.strictMonoOn_of_injOn_Ioo (by linarith) hi with hm | hm
  · have h1 : f (-(a / 2)) < f 0 := hm hs h0 (by linarith)
    have h2 : f 0 < f (a / 2) := hm h0 ht (by linarith)
    refine ⟨min (f 0 - f (-(a / 2))) (f (a / 2) - f 0), lt_min (by linarith) (by linarith),
      fun y hy => ?_⟩
    rw [abs_lt] at hy
    have hy1 := lt_of_lt_of_le hy.2 (min_le_right _ _)
    have hy2 := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hy.1
    obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc hst hcI ⟨by linarith, by linarith⟩
    exact ⟨τ, hsub hτ, hfτ⟩
  · have h1 : f 0 < f (-(a / 2)) := hm hs h0 (by linarith)
    have h2 : f (a / 2) < f 0 := hm h0 ht (by linarith)
    refine ⟨min (f (-(a / 2)) - f 0) (f 0 - f (a / 2)), lt_min (by linarith) (by linarith),
      fun y hy => ?_⟩
    rw [abs_lt] at hy
    have hy1 := lt_of_lt_of_le hy.2 (min_le_left _ _)
    have hy2 := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hy.1
    obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc' hst hcI ⟨by linarith, by linarith⟩
    exact ⟨τ, hsub hτ, hfτ⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Ioo (-a) a)) (hi : Set.InjOn f (Set.Ioo (-a) a)) :
    ∃ η > 0, ∀ y : ℝ, |y - f 0| < η → ∃ τ ∈ Set.Ioo (-a) a, f τ = y :=
  exists_pos_subset_image_of_injOn_Ioo_aux a ha f hc hi
