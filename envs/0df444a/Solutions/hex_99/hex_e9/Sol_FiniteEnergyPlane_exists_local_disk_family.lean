-- Prove2me | solution 1 for FiniteEnergyPlane.exists_local_disk_family
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T19:44:55.267487+00:00
-- url     : https://prove2.me/submissions/4f2a76e0-4f7b-4110-a1bd-a70438bfa4ce
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_2e.hex_0b.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_family
import Theorems.hex_57.hex_6e.Thm_FiniteEnergyPlane_eventually_image_eq_of_holoDisk_family



/-! Sketch of `exists_local_disk_family` over two published children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_local_disk_family_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (l : ℕ) (hl : 1 ≤ l) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z) ∧
      (∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z))) ∧
      Set.InjOn Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
        Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p)) ∧
      ∀ v : ℕ → ℂ → V 1, (∀ k, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (v k)) →
        TendstoCInftyLocWithin v u (closedBall 0 1) ∅ →
        ∀ᶠ k in atTop, ∃ τ ∈ Set.Ioo (-ε) ε,
          v k '' closedBall 0 1 = (fun z => Φ (τ, z)) '' closedBall 0 1 := by
  obtain ⟨ε, hε, Φ, h1, h2, h3, h4, h5⟩ :=
    exists_embeddedHoloDisk_family H hH J hJ e ρ he z₀ r hr hz₀ u hu l hl
  refine ⟨ε, hε, Φ, h1, h2, h3, h4, h5, fun v hv hvu => ?_⟩
  exact eventually_image_eq_of_holoDisk_family H hH J hJ e ρ he z₀ r hr hz₀ u hu ε hε Φ
    (h1.of_le (by exact_mod_cast hl)) h2 h3 h5 v hv hvu

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (l : ℕ) (hl : 1 ≤ l) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z) ∧
      (∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z))) ∧
      Set.InjOn Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
        Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p)) ∧
      ∀ v : ℕ → ℂ → V 1, (∀ k, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (v k)) →
        TendstoCInftyLocWithin v u (closedBall 0 1) ∅ →
        ∀ᶠ k in atTop, ∃ τ ∈ Set.Ioo (-ε) ε,
          v k '' closedBall 0 1 = (fun z => Φ (τ, z)) '' closedBall 0 1 :=
  exists_local_disk_family_aux H hH J hJ e ρ he z₀ r hr hz₀ u hu l hl
