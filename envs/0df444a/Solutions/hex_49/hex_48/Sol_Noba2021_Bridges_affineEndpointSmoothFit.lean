-- Prove2me | solution 1 for Noba2021.Bridges.affineEndpointSmoothFit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:56:10.453251+00:00
-- url     : https://prove2.me/submissions/d71be783-4b2e-4406-a5c2-06a239570773

import Theorems.hex_4f.hex_53.Thm_Noba2021_Bridges_affineExteriorGlue
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (a β : ℝ) (ha : 0 < a) (hβ : 1 ≤ β)
    (hg : AntitoneOn g (Ioo 0 a))
    (hB : ∀ x ∈ Ioo 0 a, 1 ≤ g x ∧ g x ≤ β)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x)
    (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hfint : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u)
    (hgc : ContinuousWithinAt g (Icc 0 a) a) (hga : g a = 1) :
    HasDerivAt f 1 a := by
  let d (x : ℝ) := if x ≤ 0 then β else if a ≤ x then 1 else g x
  have B (x : ℝ) : 1 ≤ d x ∧ d x ≤ β := by
    unfold d
    split_ifs with h₁ h₂
    · exact ⟨hβ,le_rfl⟩
    · exact ⟨le_rfl,hβ⟩
    · exact hB x ⟨lt_of_not_ge h₁,lt_of_not_ge h₂⟩
  have hd : Antitone d := by
    intro x y hxy
    by_cases h₁ : x ≤ 0
    · simpa only [d,if_pos h₁] using (B y).2
    · by_cases h₂ : a ≤ y
      · have hy : ¬ y ≤ 0 := fun hy => h₁ (hxy.trans hy)
        simpa only [d,if_neg hy,if_pos h₂] using (B x).1
      · have hy : ¬ y ≤ 0 := fun hy => h₁ (hxy.trans hy)
        have h₃ : ¬ a ≤ x := fun hx => h₂ (hx.trans hxy)
        simp only [d,if_neg h₁,if_neg hy,if_neg h₂,if_neg h₃]
        exact hg ⟨lt_of_not_ge h₁,lt_of_not_ge h₃⟩ ⟨lt_of_not_ge hy,lt_of_not_ge h₂⟩ hxy
  have hlo' (x : ℝ) (hx : x < 0) : d x = β := by simp only [d,if_pos hx.le]
  have hhi' (x : ℝ) (hx : x ≥ a) : d x = 1 := by simp only [d,if_neg (ha.trans_le hx).not_ge,if_pos hx]
  have hint (x : ℝ) (hx : x ∈ Ioo 0 a) : d x = g x := by simp only [d,if_neg hx.1.not_ge,if_neg hx.2.not_ge]
  have H := Noba2021.Bridges.affineExteriorGlue f d g a β ha.le hd hlo hhi hlo'
    (fun x hx => hhi' x hx.le) hint hfint
  have he (x : ℝ) : f x = f a+∫ u in a..x, d u := by
    rcases le_total a x with h | h
    · linarith [H a x h]
    · rw [intervalIntegral.integral_symm]
      linarith [H x a h]
  have hL : ContinuousWithinAt d (Icc 0 a) a := by
    refine hgc.congr_of_eventuallyEq_of_mem ?_ ⟨ha.le,le_rfl⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with x hx hx'
    rcases lt_or_eq_of_le hx.2 with hh | rfl
    · exact hint x ⟨hx',hh⟩
    · exact (hhi' _ le_rfl).trans hga.symm
  have hR : ContinuousWithinAt d (Ici a) a :=
    continuousWithinAt_const.congr (fun x hx => hhi' x hx) (hhi' a le_rfl)
  have hc : ContinuousAt d a := by
    apply (hL.union hR).continuousAt
    have hu : Ioi (0:ℝ) ⊆ Icc (0:ℝ) a ∪ Ici a := by
      intro x hx
      rcases le_total x a with h | h
      · exact Or.inl ⟨hx.le,h⟩
      · exact Or.inr h
    exact mem_of_superset (Ioi_mem_nhds ha) hu
  have hm : StronglyMeasurableAtFilter d (𝓝 a) := hd.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  have hi : IntervalIntegrable d volume a a := (hd.antitoneOn _).intervalIntegrable
  rw [show f = (fun x => f a+∫ u in a..x, d u) from funext he,← hhi' a le_rfl]
  exact (intervalIntegral.integral_hasDerivAt_right hi hm hc).const_add (f a)
