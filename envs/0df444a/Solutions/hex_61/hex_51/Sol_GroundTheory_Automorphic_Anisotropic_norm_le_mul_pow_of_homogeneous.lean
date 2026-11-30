-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.norm_le_mul_pow_of_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:30:46.047925+00:00
-- url     : https://prove2.me/submissions/f78795c5-7f65-4a2c-af5b-3d539f6f2e46

import Mathlib
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix Filter
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {F : Type*} [NormedField F] {N m d : ℕ}
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (hd : 0 < d) (Φ : (Fin N → F) → Fin m → F)
    (hΦ : ∀ (t : F) y, Φ (t • y) = t ^ d • Φ y) {B : ℝ} (hB : ∀ y, ‖y‖ ≤ 1 → ‖Φ y‖ ≤ B)
    (y : Fin N → F) : ‖Φ y‖ ≤ B * ‖y‖ ^ d := by
  by_cases hy : y = 0
  · have h0 : Φ 0 = 0 := by
      have := hΦ 0 0
      rwa [zero_smul, zero_pow hd.ne', zero_smul] at this
    rw [hy, h0, norm_zero, norm_zero, zero_pow hd.ne', mul_zero]
  · obtain ⟨j, -⟩ := Function.ne_iff.1 hy
    have : Nonempty (Fin N) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
    have hyi : ‖y‖ = ‖y i‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi) (norm_le_pi_norm y i)
    have ht : y i ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hyi
      exact hy (norm_eq_zero.1 hyi)
    have hy' : ‖(y i)⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, hyi, inv_mul_cancel₀ (norm_ne_zero_iff.2 ht)]
    have hyy : y = y i • ((y i)⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    calc ‖Φ y‖ = ‖y i‖ ^ d * ‖Φ ((y i)⁻¹ • y)‖ := by
          conv_lhs => rw [hyy]
          rw [hΦ, norm_smul, norm_pow]
      _ ≤ ‖y i‖ ^ d * B := mul_le_mul_of_nonneg_left (hB _ hy') (pow_nonneg (norm_nonneg _) _)
      _ = B * ‖y‖ ^ d := by rw [hyi, mul_comm]
end GroundTheory.Automorphic.Anisotropic
