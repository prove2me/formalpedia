-- Prove2me | solution 1 for FiniteEnergyPlane.exists_holoDisk_family_of_linearization_onto
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T17:12:36.682483+00:00
-- url     : https://prove2.me/submissions/82216319-5709-4a11-a35f-7b58b301ad35
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_47.hex_64.Thm_FiniteEnergyPlane_exists_contDiffOn_holoDisk_family_of_linearization_onto
import Theorems.hex_87.hex_05.Thm_FiniteEnergyPlane_exists_slice_close_of_contDiffOn
import Theorems.hex_96.hex_66.Thm_FiniteEnergyPlane_exists_pos_dist_lt_of_injOn_isCompact
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Sketch of Hofer (1993) Theorem 17 (the family) over the `C^l` family without closeness, the uniform
`C¹` closeness of slices of a `C¹` family, and the uniform inverse modulus of an embedding of a compact set. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_holoDisk_family_of_linearization_onto_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (ξ : ℂ → V 1) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξb : ∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξk : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0)
    (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u₀ z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
      ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
        ContDiffOn ℝ ∞ (fun z => Φ (τ, z)) (closedBall 0 1) ∧
        JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Φ (τ, z)) ∧
        Continuous c ∧
        (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Φ (τ, ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (τ, z) - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ (fun z => Φ (τ, z)) (closedBall 0 1) z -
            fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ := by
  classical
  obtain ⟨ε, hε, Φ, hΦ, hΦ0, hΦd, hΦs⟩ :=
    exists_contDiffOn_holoDisk_family_of_linearization_onto H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
      honto ξ hξ hξb hξk (max l 1)
  set K : Set ℂ := closedBall 0 1 with hKdef
  have hKc : IsCompact K := isCompact_closedBall 0 1
  have hKu : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [K, interior_closedBall])
  have hsub : K ⊆ ball (0 : ℂ) ρ := closedBall_subset_ball he.2.1
  have hecont : ContinuousOn e K := he.1.continuous.continuousOn
  obtain ⟨η, hη, hηe⟩ :=
    exists_pos_dist_lt_of_injOn_isCompact e K hKc hecont (he.2.2.2.1.mono hsub) δ hδ
  have hδ1 : 0 < min δ (η / 2) := lt_min hδ (half_pos hη)
  have hΦ1 : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ K) :=
    hΦ.of_le (by exact_mod_cast le_max_right l 1)
  obtain ⟨ε', hε', hε'ε, hcl⟩ :=
    exists_slice_close_of_contDiffOn K hKc hKu ε hε Φ hΦ1 (min δ (η / 2)) hδ1
  have hIoo : Set.Ioo (-ε') ε' ⊆ Set.Ioo (-ε) ε := Set.Ioo_subset_Ioo (by linarith) hε'ε
  have hprod : Set.Ioo (-ε') ε' ×ˢ K ⊆ Set.Ioo (-ε) ε ×ˢ K := Set.prod_mono hIoo le_rfl
  have hnormloop : ∀ t, ccwLoop 1 t ∈ K := by
    intro t
    have : ‖ccwLoop 1 t‖ = 1 := by
      simp only [ccwLoop, Complex.ofReal_one, one_mul]
      rw [Complex.norm_exp_ofReal_mul_I]
    simp [K, this]
  refine ⟨ε', hε', Φ, (hΦ.of_le (by exact_mod_cast le_max_left l 1)).mono hprod, hΦ0, ?_, ?_⟩
  · intro z hz
    have hu : UniqueDiffWithinAt ℝ (Set.Ioo (-ε') ε' ×ˢ K) (0, z) :=
      UniqueDiffOn.prod (uniqueDiffOn_Ioo (-ε') ε') hKu ((0 : ℝ), z) ⟨⟨by linarith, hε'⟩, hz⟩
    have hd : DifferentiableWithinAt ℝ Φ (Set.Ioo (-ε) ε ×ˢ K) (0, z) :=
      hΦ1.differentiableOn (by norm_num) (0, z) ⟨⟨by linarith, hε⟩, hz⟩
    rw [fderivWithin_subset hprod hu hd]
    exact hΦd z hz
  · intro τ hτ
    obtain ⟨c, hcs, hch, hcc, hcb⟩ := hΦs τ (hIoo hτ)
    have hfd0 : ∀ z ∈ K, fderivWithin ℝ (fun z => Φ (0, z)) K z = fderivWithin ℝ u₀ K z :=
      fun z hz => fderivWithin_congr (fun w hw => hΦ0 w hw) (hΦ0 z hz)
    refine ⟨c, hcs, hch, hcc, ?_, ?_⟩
    · intro t
      refine ⟨(hcb t).1, (hcb t).2, ?_⟩
      have h1 := (hcl τ hτ (ccwLoop 1 t) (hnormloop t)).1
      have he1 : dist (e (c t)) (e (c₀ t)) < η := by
        rw [dist_eq_norm, ← (hcb t).2, ← (hc₀.1 t).2, ← hΦ0 _ (hnormloop t)]
        exact lt_of_le_of_lt (h1.trans (min_le_right _ _)) (half_lt_self hη)
      have := hηe (c t) (ball_subset_closedBall (hcb t).1) (c₀ t)
        (ball_subset_closedBall (hc₀.1 t).1) he1
      rw [dist_eq_norm] at this
      exact this.le
    · intro z hz
      obtain ⟨h1, h2⟩ := hcl τ hτ z hz
      refine ⟨?_, ?_⟩
      · rw [← hΦ0 z hz]; exact h1.trans (min_le_left _ _)
      · rw [← hfd0 z hz]; exact h2.trans (min_le_left _ _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (ξ : ℂ → V 1) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξb : ∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξk : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0)
    (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u₀ z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
      ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
        ContDiffOn ℝ ∞ (fun z => Φ (τ, z)) (closedBall 0 1) ∧
        JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Φ (τ, z)) ∧
        Continuous c ∧
        (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Φ (τ, ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (τ, z) - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ (fun z => Φ (τ, z)) (closedBall 0 1) z -
            fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ :=
  exists_holoDisk_family_of_linearization_onto_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ honto ξ hξ hξb hξk
    l δ hδ
