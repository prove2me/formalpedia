-- Prove2me | solution 1 for Formalism.NOK.lemmaCVal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:23:34.776485+00:00
-- url     : https://prove2.me/submissions/4072052c-3331-46e4-83f0-a2e55fb9bf00

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Theorems.hex_01.hex_df.Thm_Formalism_NOK_cval_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
namespace Formalism.NOK
theorem _root_.solution (hM : GaussMul) (hA : GaussAdd) (hC : GaussC) (hU : GaussUnit)
    (hE : GaussEis) : LemmaCVal := by
  intro O _ _ _ ϖ hϖ ℓ hℓ E u hEis hdeg hu ell g a b₀ b₁ s₀ s₁ k hs h2A hb hmem
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ < b₁ * τ →
      (k : ℝ) ≤ (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ := fun τ hτ0 hτ1 hlt =>
    cval_step hM hA hC hU hE hϖ hℓ E u hEis hdeg hu hs hmem
      hτ0 hτ1 hlt
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hc0 : 0 ≤ (b₀ : ℝ) / ℓ := by positivity
  have hcB : 2 * ((b₀ : ℝ) / ℓ) ≤ b₁ := by
    have hb' : (2 : ℝ) * b₀ ≤ ℓ * b₁ := by exact_mod_cast hb
    rw [← mul_div_assoc, div_le_iff₀ hℓpos]
    linarith
  have hA0 : 0 ≤ (a : ℝ) + 2 * g * ell := by positivity
  generalize (a : ℝ) + 2 * g * ell = A at key h2A hA0 ⊢
  generalize (b₀ : ℝ) / ℓ = c at key hc0 hcB ⊢
  generalize (b₁ : ℝ) = B at key hcB h2A ⊢
  have hD : 0 < B - c := by linarith
  have hτs : A / (B - c) < 1 := by rw [div_lt_one hD]; linarith
  have hτs0 : 0 ≤ A / (B - c) := div_nonneg hA0 hD.le
  have heq : A * B / (B - c) = A + c * (A / (B - c)) := by
    have hDne : B - c ≠ 0 := hD.ne'
    field_simp; ring
  have h1 : (k : ℝ) ≤ A * B / (B - c) := by
    rw [heq]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hc1 : (0 : ℝ) < c + 1 := by linarith
    have hδ : 0 < ε / (c + 1) := div_pos hε hc1
    have hτgt : A / (B - c) < min 1 (A / (B - c) + ε / (c + 1)) := lt_min hτs (by linarith)
    have hτ0 : 0 < min 1 (A / (B - c) + ε / (c + 1)) := lt_of_le_of_lt hτs0 hτgt
    have hτ1 : min 1 (A / (B - c) + ε / (c + 1)) ≤ 1 := min_le_left _ _
    have hτle : min 1 (A / (B - c) + ε / (c + 1)) ≤ A / (B - c) + ε / (c + 1) := min_le_right _ _
    have hlt : A + c * min 1 (A / (B - c) + ε / (c + 1)) < B * min 1 (A / (B - c) + ε / (c + 1)) := by
      have := (div_lt_iff₀ hD).mp hτgt
      linarith
    have hk := key _ hτ0 hτ1 hlt
    have hcδ : c * (ε / (c + 1)) ≤ ε := by
      calc c * (ε / (c + 1)) ≤ (c + 1) * (ε / (c + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε := by field_simp
    have hm := mul_le_mul_of_nonneg_left hτle hc0
    calc (k : ℝ) ≤ A + c * min 1 (A / (B - c) + ε / (c + 1)) := hk
      _ ≤ A + c * (A / (B - c) + ε / (c + 1)) := by linarith
      _ = A + c * (A / (B - c)) + c * (ε / (c + 1)) := by ring
      _ ≤ A + c * (A / (B - c)) + ε := by linarith
  refine ⟨h1, h1.trans ?_⟩
  rw [div_le_iff₀ hD]
  nlinarith [mul_nonneg hA0 (sub_nonneg.mpr hcB)]
end Formalism.NOK
