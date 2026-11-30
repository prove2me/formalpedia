-- Prove2me | solution 1 for GlobalTheory.T.local_logarithm_homomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:28.411613+00:00
-- url     : https://prove2.me/submissions/b2488a39-bfdf-4be0-914b-868d9f04f86c

import Mathlib
import Definitions.hex_ca.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLogarithmHomomorphism
import Mathlib
import Definitions.hex_46.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IterDifferentiableOn
import Definitions.hex_6f.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLogarithmHomomorphismStatement
import Theorems.hex_81.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_koenigs_limit_additive_for_law


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V] (b₀ : B) (h : B × V → V) (μ : B × V × V → V) (L : B × V → V) (ρ C : ℝ), 0 < ρ → 0 ≤ C → (∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, ‖h (b, s)‖ ≤ 3 / 5 * ‖s‖) → (∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, ∀ t ∈ ball (0 : V) ρ, ‖μ (b, s, t) - s - t‖ ≤ C * ‖s‖ * ‖t‖) → (∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, ∀ t ∈ ball (0 : V) ρ, h (b, μ (b, s, t)) = μ (b, h (b, s), h (b, t))) → (∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, Tendsto (fun k : ℕ => (2 : ℂ) ^ k • GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter h k (b, s)) atTop (𝓝 (L (b, s)))) → ∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, ∀ t ∈ ball (0 : V) ρ, μ (b, s, t) ∈ ball (0 : V) ρ → L (b, μ (b, s, t)) = L (b, s) + L (b, t) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.koenigs_limit_additive_for_law | exact GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.koenigs_limit_additive_for_law | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.koenigs_limit_additive_for_law <;> assumption)
end _root_.GlobalTheory.T
