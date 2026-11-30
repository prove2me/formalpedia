-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.siegel_div_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:32:36.320128+00:00
-- url     : https://prove2.me/submissions/fbd5f92a-0570-42ef-ac9d-f0e20fdfbedc

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Theorems.hex_55.hex_74.Thm_GroundTheory_Automorphic_CuspidalSpectrum_siegel_le_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {t : ℝ} (ht : 0 < t) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hs : ∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) {R : ℝ} (hR1 : 1 ≤ R)
    (hR : ∀ i j : Fin n, i < j → ρ i / ρ j ≤ R) (l m : Fin n) :
    ρ l / ρ m ≤ (max 1 t⁻¹) ^ n * R := by
  have hc : 1 ≤ (max 1 t⁻¹) ^ n := one_le_pow₀ (le_max_left _ _)
  rcases lt_trichotomy l m with h | h | h
  · calc ρ l / ρ m ≤ R := hR l m h
      _ ≤ (max 1 t⁻¹) ^ n * R := le_mul_of_one_le_left (by linarith) hc
  · subst h
    rw [div_self (hρ l).ne']
    nlinarith
  · have hlm : (m : ℕ) < l := h
    have := siegel_le_pow_mul ht hρ hs ((l : ℕ) - m) m l (by omega)
    rw [div_le_iff₀ (hρ m)]
    calc ρ l ≤ (max 1 t⁻¹) ^ ((l : ℕ) - m) * ρ m := this
      _ ≤ (max 1 t⁻¹) ^ n * ρ m := by
          have := l.isLt
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) (by omega))
            (hρ m).le
      _ ≤ (max 1 t⁻¹) ^ n * R * ρ m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hR1) (hρ m).le
end GroundTheory.Automorphic.CuspidalSpectrum
