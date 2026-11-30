-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.exists_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:29:10.688751+00:00
-- url     : https://prove2.me/submissions/c4f2a1c4-ce2d-43a5-a620-64ea389e8b81

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_slMk_mem_lev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l p : ℕ} (hp : p.Prime) (hpN : IsUnit (p : ZMod N)) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = p) (ha : ((M 0 0 : ℤ) : ZMod N) = 1)
    (hc : ((M 1 0 : ℤ) : ZMod N) = 0) (hcl : ((M 1 0 : ℤ) : ZMod l) = 0)
    (hnd : ¬ (((M 0 0 : ℤ) : ZMod p) = 0 ∧ ((M 1 0 : ℤ) : ZMod p) = 0)) :
    ∃ j : ℕ, j < p ∧ ∃ γ : SL(2, ℤ), γ ∈ Lev N l ∧ M = mat γ * !![1, (j : ℤ); 0, (p : ℤ)] := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdetp : ((M 0 0 : ℤ) : ZMod p) * ((M 1 1 : ℤ) : ZMod p) - ((M 0 1 : ℤ) : ZMod p) * ((M 1 0 : ℤ) : ZMod p) = 0 := by
    have e := congrArg (Int.cast : ℤ → ZMod p) hdet
    push_cast at e
    rw [e, ZMod.natCast_self]
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ZMod p, ((M 0 1 : ℤ) : ZMod p) = t * ((M 0 0 : ℤ) : ZMod p) ∧ ((M 1 1 : ℤ) : ZMod p) = t * ((M 1 0 : ℤ) : ZMod p) := by
    by_cases hx : ((M 0 0 : ℤ) : ZMod p) = 0
    · have hy : ((M 1 0 : ℤ) : ZMod p) ≠ 0 := fun hy => hnd ⟨hx, hy⟩
      have h1 : ((M 1 0 : ℤ) : ZMod p) * ((M 1 0 : ℤ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hy
      refine ⟨((M 1 1 : ℤ) : ZMod p) * ((M 1 0 : ℤ) : ZMod p)⁻¹, ?_, ?_⟩
      · linear_combination -(((M 1 0 : ℤ) : ZMod p)⁻¹) * hdetp - ((M 0 1 : ℤ) : ZMod p) * h1
      · linear_combination -(((M 1 1 : ℤ) : ZMod p)) * h1
    · have h1 : ((M 0 0 : ℤ) : ZMod p) * ((M 0 0 : ℤ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hx
      refine ⟨((M 0 1 : ℤ) : ZMod p) * ((M 0 0 : ℤ) : ZMod p)⁻¹, ?_, ?_⟩
      · linear_combination -(((M 0 1 : ℤ) : ZMod p)) * h1
      · linear_combination ((M 0 0 : ℤ) : ZMod p)⁻¹ * hdetp - ((M 1 1 : ℤ) : ZMod p) * h1
  have hb : (p : ℤ) ∣ M 0 1 - M 0 0 * (t.val : ℤ) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [ht1]; ring
  have hd : (p : ℤ) ∣ M 1 1 - M 1 0 * (t.val : ℤ) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [ht2]; ring
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨d', hd'⟩ := hd
  have hdet' : M 0 0 * d' - b' * M 1 0 = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination -(M 0 0) * hd' + M 1 0 * hb' + hdet
  refine ⟨t.val, ZMod.val_lt t, slMk _ _ _ _ hdet', slMk_mem_lev hdet' ha ?_ hc hcl, ?_⟩
  · have e := congrArg (Int.cast : ℤ → ZMod N) hdet'
    push_cast at e
    linear_combination e - ((d' : ℤ) : ZMod N) * ha + ((b' : ℤ) : ZMod N) * hc
  · rw [mat_slMk]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, -ZMod.natCast_val] <;> first | linear_combination hb' | linear_combination hd'
end GlobalTheory.HeckeFamilyMatrices.CosetReps
