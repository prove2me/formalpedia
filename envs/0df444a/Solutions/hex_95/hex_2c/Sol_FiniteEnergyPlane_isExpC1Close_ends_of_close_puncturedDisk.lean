-- Prove2me | solution 1 for FiniteEnergyPlane.isExpC1Close_ends_of_close_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:06:22.766438+00:00
-- url     : https://prove2.me/submissions/946f03bd-562c-4d16-bda4-da8d887f2b19
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_eb.hex_1d.Thm_FiniteEnergyPlane_endCoord_close_compactRange_of_close_puncturedDisk
import Theorems.hex_57.hex_86.Thm_FiniteEnergyPlane_endCoord_expClose_tail_of_close_puncturedDisk



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem isExpC1Close_ends_of_close_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η → ∀ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) →
          (∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          ∀ z : Γ, ∃ c : ℝ × ℝ, ∀ q : ℝ × ℝ, Real.exp (-(2 * Real.pi * q.1)) < 2 * r →
            dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ ε' * Real.exp (-(α * q.1)) ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
                ε' * Real.exp (-(α * q.1)) := by
  obtain ⟨α, hα, hD⟩ := endCoord_expClose_tail_of_close_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
  obtain ⟨r₂, hr₂, hM⟩ := endCoord_close_compactRange_of_close_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J
    δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
  refine ⟨α, hα, r₂, hr₂, fun r hr hrr ε' hε' => ?_⟩
  obtain ⟨S, hS⟩ := hD ε' hε'
  obtain ⟨κ, hκ, εM, hεM, hM'⟩ := hM S (ε' * Real.exp (-(α * S))) (by positivity)
  obtain ⟨εD, hεD, hD'⟩ := hS κ hκ
  refine ⟨min εM εD, lt_min hεM hεD, fun η hη hηε p hp Γ u hΓ hu hemb hpos hend hpp σ hσ hends hfar => ?_⟩
  intro z
  obtain ⟨c, hc, hcD⟩ := hD' η hη (hηε.trans (min_le_right _ _)) p hp Γ u hΓ hu hemb hpos hend hpp σ hσ
    hends hfar z
  have hcM := hM' η hη (hηε.trans (min_le_left _ _)) p hp Γ u hΓ hu hemb hpos hend hpp σ hσ hends hfar
    z c hc
  refine ⟨c, fun q hq => ?_⟩
  rcases le_or_gt S q.1 with hSq | hSq
  · exact hcD q hSq
  · have hq2 : Real.exp (-(2 * Real.pi * q.1)) < 2 * r₂ := hq.trans_le (by linarith)
    have hexp : ε' * Real.exp (-(α * S)) ≤ ε' * Real.exp (-(α * q.1)) := by
      gcongr
    obtain ⟨h1, h2⟩ := hcM q hq2 hSq.le
    exact ⟨h1.trans hexp, h2.trans hexp⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ α : ℝ, 0 < α ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η → ∀ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) →
          (∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          ∀ z : Γ, ∃ c : ℝ × ℝ, ∀ q : ℝ × ℝ, Real.exp (-(2 * Real.pi * q.1)) < 2 * r →
            dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ ε' * Real.exp (-(α * q.1)) ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
                ε' * Real.exp (-(α * q.1)) :=
  isExpC1Close_ends_of_close_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
