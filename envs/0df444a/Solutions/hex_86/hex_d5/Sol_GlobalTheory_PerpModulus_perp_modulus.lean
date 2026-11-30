-- Prove2me | solution 1 for GlobalTheory.PerpModulus.perp_modulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:58.194138+00:00
-- url     : https://prove2.me/submissions/9a0151d2-6456-4f96-8a88-1f6f0a970ee7

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
import Theorems.hex_ed.hex_86.Thm_GlobalTheory_PerpModulus_finrank_perp
import Theorems.hex_89.hex_b1.Thm_GlobalTheory_PerpModulus_perp_perp
import Theorems.hex_6f.hex_57.Thm_GlobalTheory_PerpModulus_norm_det
import Theorems.hex_de.hex_32.Thm_GlobalTheory_PerpModulus_det_restrict_mul
import Theorems.hex_11.hex_f4.Thm_GlobalTheory_PerpModulus_norm_det_perp
import Theorems.hex_f8.hex_4f.Thm_GlobalTheory_FlagLeviGroup_form_inv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PerpModulus
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (V V' : Submodule ℂ (Fin n → ℂ)), (∀ y, y ∈ V' ↔ ∀ x ∈ V, star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) = 0) → Module.finrank ℂ V' + Module.finrank ℂ V = n ∧ (∀ x, (∀ y ∈ V', star y ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ x) = 0) → x ∈ V) ∧ ∀ m : Formalism.REAL.UJ ε, ‖(uMat m).det‖ = 1 ∧ ((∀ y ∈ V, uMat m *ᵥ y ∈ V) → (∀ y ∈ V', uMat m *ᵥ y ∈ V') ∧ detOn (uMat m) V' = detOn (uMat m) V ∧ 0 < detOn (uMat m) V) := by
  intro n ε V V' h
  refine ⟨finrank_perp h, fun x hx => perp_perp h x hx, fun m => ⟨norm_det m, fun hV => ?_⟩⟩
  have hVinv : ∀ y ∈ V, uMat m⁻¹ *ᵥ y ∈ V := inv_keeps (uMat_inv_mul m) V hV
  have hV' : ∀ y ∈ V', uMat m *ᵥ y ∈ V' := by
    intro y hy
    rw [h]
    intro x hx
    have hf := form_inv m⁻¹ x y
    rw [inv_inv] at hf
    rw [hf]
    exact (h y).1 hy _ (hVinv x hx)
  have hV'inv : ∀ y ∈ V', uMat m⁻¹ *ᵥ y ∈ V' := inv_keeps (uMat_inv_mul m) V' hV'
  have k1 : ∀ y ∈ V, toLin' (uMat m) y ∈ V := fun y hy => by
    rw [Matrix.toLin'_apply]; exact hV y hy
  have k1' : ∀ y ∈ V', toLin' (uMat m) y ∈ V' := fun y hy => by
    rw [Matrix.toLin'_apply]; exact hV' y hy
  have k2 : ∀ y ∈ V, toLin' (uMat m⁻¹) y ∈ V := fun y hy => by
    rw [Matrix.toLin'_apply]; exact hVinv y hy
  have k2' : ∀ y ∈ V', toLin' (uMat m⁻¹) y ∈ V' := fun y hy => by
    rw [Matrix.toLin'_apply]; exact hV'inv y hy
  have e1 := norm_det_perp h m k1 k2'
  have e2 := congrArg norm (det_restrict_mul m V' k1' k2')
  rw [norm_mul, norm_one] at e2
  have e3 := congrArg norm (det_restrict_mul m V k1 k2)
  rw [norm_mul, norm_one] at e3
  refine ⟨hV', ?_, ?_⟩
  · unfold detOn
    rw [dif_pos k1', dif_pos k1]
    linear_combination ‖LinearMap.det ((toLin' (uMat m)).restrict k1)‖ * e2 -
      ‖LinearMap.det ((toLin' (uMat m)).restrict k1')‖ * e1
  · unfold detOn
    rw [dif_pos k1]
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at e3
    exact zero_ne_one e3
end GlobalTheory.PerpModulus
