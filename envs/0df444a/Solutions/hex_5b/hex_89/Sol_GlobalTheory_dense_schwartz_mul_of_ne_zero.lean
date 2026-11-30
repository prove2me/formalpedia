-- Prove2me | solution 1 for GlobalTheory.dense_schwartz_mul_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:07.127033+00:00
-- url     : https://prove2.me/submissions/76eacdc7-5fb6-4d04-ac96-05a8a4004184

import Mathlib
import Definitions.hex_67.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSchwartzMultipleNonvanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : SchwartzMap V ℂ) (hg : ∀ x, g x ≠ 0)
    (hd : Dense {φ : SchwartzMap V ℂ | HasCompactSupport (⇑φ)}) :
    Dense {F : SchwartzMap V ℂ | ∃ ψ : SchwartzMap V ℂ, ∀ x, F x = ψ x * g x} := by
  refine hd.mono ?_
  intro φ hφ
  have hφ' : HasCompactSupport (⇑φ) := hφ
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have h1 : ContDiffAt ℂ (⊤ : ℕ∞) (fun z : ℂ => z⁻¹) (g x) := contDiffAt_inv ℂ (hg x)
    exact (h1.restrict_scalars ℝ).comp x (g.smooth ⊤).contDiffAt
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x * (g x)⁻¹) := (φ.smooth ⊤).mul hinv
  have hc : HasCompactSupport (fun x => φ x * (g x)⁻¹) := hφ'.mul_right
  refine ⟨hc.toSchwartzMap hs, fun x => ?_⟩
  change φ x = φ x * (g x)⁻¹ * g x
  rw [mul_assoc, inv_mul_cancel₀ (hg x), mul_one]
end GlobalTheory
