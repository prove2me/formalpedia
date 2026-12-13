-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_dlambdaDensity_ne_zero_of_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:15:08.077371+00:00
-- url     : https://prove2.me/submissions/46bf80bc-cfbd-40ae-b531-5e11b4bc4c1e

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Theorems.hex_68.hex_07.Thm_FiniteEnergyPlane_piDs_ne_zero_iff_dlambdaDensity_pos
import Theorems.hex_6e.hex_ae.Thm_FiniteEnergyPlane_exists_ball_piDs_eq_zero_or_isolated



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Zeros of the `dλ`-density of a `J̃`-holomorphic curve on a connected open set with positive
`dλ`-energy are isolated. -/
theorem eventually_dlambdaDensity_ne_zero_of_isPreconnected_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u)
    (hpos : 0 < dlambdaEnergy H U u) (z : ℂ) (hz : z ∈ U) :
    ∀ᶠ w in 𝓝[≠] z, dlambdaDensity H u w ≠ 0 := by
  classical
  set O : Set ℂ := {y | ∀ᶠ w in 𝓝 y, piDs H u w = 0} with hOdef
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact hy.eventually_nhds
  -- complement part
  have hloc := fun y (hy : y ∈ U) =>
    exists_ball_piDs_eq_zero_or_isolated H hH J hJ U hU u hu hu0 hhol y hy
  have hC : IsOpen (U \ O) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨r, hr, hrU, halt⟩ := hloc y hy.1
    rcases halt with h1 | ⟨h2, -⟩
    · exact absurd (Filter.mem_of_superset (ball_mem_nhds y hr) h1) hy.2
    · refine Filter.mem_of_superset (ball_mem_nhds y hr) ?_
      intro x hx
      refine ⟨hrU hx, ?_⟩
      by_cases hxy : x = y
      · subst hxy; exact hy.2
      · intro hxO
        exact h2 x hx hxy hxO.self_of_nhds
  have hcover : U ⊆ O ∪ (U \ O) := fun x hx => by
    by_cases h : x ∈ O
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hdisj : ¬ (U ∩ (O ∩ (U \ O))).Nonempty := by
    rintro ⟨x, -, h1, -, h2⟩; exact h2 h1
  -- `z ∉ O`, otherwise `U ⊆ O`
  have hzO : z ∉ O := by
    intro hzO
    have hUO : U ⊆ O := by
      by_contra hne
      obtain ⟨x, hxU, hxO⟩ := Set.not_subset.1 hne
      exact hdisj (hUc O (U \ O) hO hC hcover ⟨z, hz, hzO⟩ ⟨x, hxU, hxU, hxO⟩)
    apply (ne_of_gt hpos)
    unfold dlambdaEnergy
    rw [setLIntegral_congr_fun (g := fun _ => 0) hU.measurableSet (fun x hx => by
      have hx0 : piDs H u x = 0 := (hUO hx).self_of_nhds
      have : ¬ 0 < dlambdaDensity H u x := fun hpos' =>
        ((piDs_ne_zero_iff_dlambdaDensity_pos H hH J hJ U hU u hu0 hhol hx).2 hpos') hx0
      simp [ENNReal.ofReal_eq_zero, not_lt.1 this])]
    simp
  obtain ⟨r, hr, hrU, halt⟩ := hloc z hz
  rcases halt with h1 | ⟨h2, -⟩
  · exact absurd (Filter.mem_of_superset (ball_mem_nhds z hr) h1) hzO
  · have : ∀ᶠ w in 𝓝[≠] z, w ∈ ball z r \ {z} := by
      have := inter_mem_nhdsWithin ({z}ᶜ : Set ℂ) (ball_mem_nhds z hr)
      filter_upwards [this] with w hw
      exact ⟨hw.2, hw.1⟩
    filter_upwards [this] with w hw
    have hpos' := (piDs_ne_zero_iff_dlambdaDensity_pos H hH J hJ U hU u hu0 hhol
      (hrU hw.1)).1 (h2 w hw.1 hw.2)
    exact ne_of_gt hpos'

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u)
    (hpos : 0 < dlambdaEnergy H U u) (z : ℂ) (hz : z ∈ U) :
    ∀ᶠ w in 𝓝[≠] z, dlambdaDensity H u w ≠ 0 :=
  eventually_dlambdaDensity_ne_zero_of_isPreconnected_aux H hH J hJ U hU hUc u hu hu0 hhol hpos z hz
