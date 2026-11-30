-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.idem_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:02.11518+00:00
-- url     : https://prove2.me/submissions/5360e9d8-de26-4a0f-b6e4-e25a4ee3a2ad

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q]
namespace LateralTheory.E.TorSecPf
theorem _root_.solution {B : Type} [CommRing B] (F : B) (hF : IsUnit F) (N : ℕ) (σ : ZMod q → B)
    (h1 : ∀ k, σ k * σ k = F ^ N * σ k) (h2 : ∀ j k, j ≠ k → σ j * σ k = 0) (h3 : ∑ k, σ k = F ^ N) :
    ∃ δ : ZMod q → B, CompleteOrthogonalIdempotents δ ∧ ∀ k, σ k = F ^ N * δ k := by
  obtain ⟨u, rfl⟩ := hF
  refine ⟨fun k => σ k * (↑u⁻¹ : B) ^ N, { idem := fun k => ?_, ortho := fun j k hjk => ?_, complete := ?_ }, fun k => ?_⟩
  · show σ k * (↑u⁻¹ : B) ^ N * (σ k * (↑u⁻¹ : B) ^ N) = σ k * (↑u⁻¹ : B) ^ N
    calc _ = (σ k * σ k) * (↑u⁻¹ : B) ^ N * (↑u⁻¹ : B) ^ N := by ring
      _ = σ k * ((↑u : B) * ↑u⁻¹) ^ N * (↑u⁻¹ : B) ^ N := by rw [h1]; ring
      _ = _ := by rw [Units.mul_inv, one_pow, mul_one]
  · show σ j * (↑u⁻¹ : B) ^ N * (σ k * (↑u⁻¹ : B) ^ N) = 0
    calc _ = (σ j * σ k) * (↑u⁻¹ : B) ^ N * (↑u⁻¹ : B) ^ N := by ring
      _ = 0 := by rw [h2 j k hjk]; ring
  · rw [← Finset.sum_mul, h3, ← mul_pow, Units.mul_inv, one_pow]
  · show σ k = (↑u : B) ^ N * (σ k * (↑u⁻¹ : B) ^ N)
    calc σ k = σ k * ((↑u : B) * ↑u⁻¹) ^ N := by rw [Units.mul_inv, one_pow, mul_one]
      _ = _ := by ring
end LateralTheory.E.TorSecPf
