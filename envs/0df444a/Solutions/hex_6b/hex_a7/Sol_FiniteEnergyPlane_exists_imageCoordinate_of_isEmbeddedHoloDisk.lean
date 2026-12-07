-- Prove2me | solution 1 for FiniteEnergyPlane.exists_imageCoordinate_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T17:17:09.128093+00:00
-- url     : https://prove2.me/submissions/b17855c5-0b73-47b9-8ca8-2598c7eebe9d

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_7b.hex_92.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_comp_mobius_of_compatible
import Theorems.hex_ac.hex_6d.Thm_FiniteEnergyPlane_exists_mobius_normalization
import Theorems.hex_01.hex_46.Thm_FiniteEnergyPlane_exists_linearFunctionals_eq_of_isEmbeddedHoloDisk



/-! Sketch of `exists_imageCoordinate_of_isEmbeddedHoloDisk` over three published children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_imageCoordinate_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ : ℝ) (θ : (ℂ → V 1) → ℝ), 0 < δ ∧
      (∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        θ w = θ w' → w '' closedBall 0 1 = w' '' closedBall 0 1) ∧
      (∀ w : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ∀ η > 0, ∃ σ > 0, ∀ w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          |θ w' - θ w| < η) := by
  obtain ⟨δ₂, C, ℓ, hδ₂, hℓ, hdet, hK⟩ :=
    exists_linearFunctionals_eq_of_isEmbeddedHoloDisk H hH J hJ e ρ he z₀ r hr hz₀ u hu
  have hC1 : ∀ w : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
      ContDiffOn ℝ 1 w (closedBall 0 1) := fun w hw =>
    (by simpa using hw.1.2.1 : ContDiffOn ℝ ∞ w (closedBall 0 1)).of_le (by exact_mod_cast le_top)
  have huC2 : ContDiffOn ℝ 2 u (closedBall 0 1) :=
    (by simpa using hu.1.2.1 : ContDiffOn ℝ ∞ u (closedBall 0 1)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  set η := min δ₂ (1 / 2) with hηdef
  have hη : 0 < η := lt_min hδ₂ (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : η ≤ δ₂ := min_le_left _ _
  obtain ⟨δ₁, a, α, hδ₁, hN⟩ := exists_mobius_normalization u huC2 (fun i => ℓ i.castSucc) C
    (fun i => hℓ _) hdet η hη (by linarith)
  -- closeness transfer
  have hhalf : ∀ w : ℂ → V 1, (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ₁ / 2 ∧
      ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ₁ / 2) →
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ₁ ∧
        ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ₁ :=
    fun w h z hz => ⟨by linarith [(h z hz).1], by linarith [(h z hz).2]⟩
  refine ⟨δ₁ / 2, fun w => ℓ 3 (fun z => w (Complex.exp (α w * Complex.I) *
    ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))), by positivity, ?_, ?_⟩
  · intro w w' hw hw' hwu hw'u hθ
    obtain ⟨ha, -, hℓw, hcw, -⟩ := hN w (hC1 w hw) (hhalf w hwu)
    obtain ⟨ha', -, hℓw', hcw', -⟩ := hN w' (hC1 w' hw') (hhalf w' hw'u)
    have hP := isEmbeddedHoloDisk_comp_mobius_of_compatible H hH J hJ e z₀ _ w hw (a w) (by linarith) (α w)
    have hP' := isEmbeddedHoloDisk_comp_mobius_of_compatible H hH J hJ e z₀ _ w' hw' (a w') (by linarith) (α w')
    have heq := hK _ _ hP.1 hP'.1
      (fun z hz => ⟨le_trans (hcw z hz).1 hηδ, le_trans (hcw z hz).2 hηδ⟩)
      (fun z hz => ⟨le_trans (hcw' z hz).1 hηδ, le_trans (hcw' z hz).2 hηδ⟩)
      (by
        refine Fin.lastCases ?_ (fun i => ?_)
        · exact hθ
        · exact (hℓw i).trans (hℓw' i).symm)
    rw [← hP.2, ← hP'.2]
    exact Set.image_congr heq
  · intro w hw hwu η' hη'
    obtain ⟨-, -, -, -, hcont⟩ := hN w (hC1 w hw) (hhalf w hwu)
    set ε := η' / (2 * (|C| + 1)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨σ, hσ, hσc⟩ := hcont ε hε
    refine ⟨min σ (δ₁ / 2), lt_min hσ (by positivity), fun w' hw' hw'w => ?_⟩
    have hw'u : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ₁ ∧
        ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ₁ := by
      intro z hz
      have h1 := hw'w z hz
      have h2 := hwu z hz
      have hm : min σ (δ₁ / 2) ≤ δ₁ / 2 := min_le_right _ _
      refine ⟨?_, ?_⟩
      · calc ‖w' z - u z‖ ≤ ‖w' z - w z‖ + ‖w z - u z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ₁ := by linarith [h1.1, h2.1]
      · calc _ ≤ ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ +
              ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ₁ := by linarith [h1.2, h2.2]
    have hb := hσc w' (hC1 w' hw') hw'u
      (fun z hz => ⟨le_trans (hw'w z hz).1 (min_le_left _ _),
        le_trans (hw'w z hz).2 (min_le_left _ _)⟩)
    have hbound := hℓ 3 ((fun z => w' (Complex.exp (α w' * Complex.I) *
        ((z - a w') / (1 - (starRingEnd ℂ) (a w') * z)))) -
      (fun z => w (Complex.exp (α w * Complex.I) *
        ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z))))) ε (fun z hz => by simpa using hb z hz)
    rw [map_sub] at hbound
    have hCε : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε.le
    have hlt : |C| * ε < η' := by
      rw [hεdef]
      have hC0 : 0 ≤ |C| := abs_nonneg C
      rw [show |C| * (η' / (2 * (|C| + 1))) = η' * (|C| / (2 * (|C| + 1))) by ring]
      have : |C| / (2 * (|C| + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) :
    ∃ (δ : ℝ) (θ : (ℂ → V 1) → ℝ), 0 < δ ∧
      (∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        θ w = θ w' → w '' closedBall 0 1 = w' '' closedBall 0 1) ∧
      (∀ w : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ∀ η > 0, ∃ σ > 0, ∀ w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          |θ w' - θ w| < η) :=
  exists_imageCoordinate_of_isEmbeddedHoloDisk_aux H hH J hJ e ρ he z₀ r hr hz₀ u hu
