-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.theorem_n_five_delta_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:49:00.930018+00:00
-- url     : https://prove2.me/submissions/9fadf1cc-7c19-4f2a-9ace-08aebc5d255d

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Theorems.hex_d7.hex_27.Thm_Formalism_RepresentationBoundsCohomology_BR_powSubOneO
import Theorems.hex_22.hex_21.Thm_Formalism_RepresentationBoundsCohomology_BR_theorem_n_five_delta_sum
import Theorems.hex_61.hex_25.Thm_Formalism_NG_IdempotentNormalFormsLenFacts_addVal_prod
import Theorems.hex_8c.hex_45.Thm_Formalism_NG_IdempotentNormalFormsLenFacts_length_quot_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : WachTwistTheoremDeltaClause := by
  intro O _ _ _ ℓ hℓ hℓu s₀ hs hs2 x y u₁ hx t δO eO
  have he : eO = addVal O (ℓ : O) := IdempotentNormalFormsLenFacts.length_quot_span _
  have hfac : ∀ i ∈ Finset.Ioo 0 t, addVal O ((u₁ : O) - (u₁ : O) * ((x⁻¹ ^ i : Oˣ) : O)) =
      eO * ((s₀ + padicValNat ℓ i : ℕ) : ℕ∞) := by
    intro i hi
    have hi0 : i ≠ 0 := by rw [Finset.mem_Ioo] at hi; omega
    have h1 : ((x⁻¹ ^ i : Oˣ) : O) * (x : O) ^ i = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
    have h2 : (u₁ : O) - (u₁ : O) * ((x⁻¹ ^ i : Oˣ) : O) =
        ((u₁ * x⁻¹ ^ i : Oˣ) : O) * ((x : O) ^ i - 1) := by
      rw [Units.val_mul, mul_sub, mul_assoc, h1]; ring
    rw [h2, addVal_mul, addVal_eq_zero_of_unit, zero_add,
      powSubOneO O ℓ hℓ hℓu s₀ hs hs2 x y hx i hi0, he]
  have hval : addVal O δO = eO * ((∑ i ∈ Finset.Ioo 0 t, (s₀ + padicValNat ℓ i) : ℕ) : ℕ∞) := by
    show addVal O (∏ i ∈ Finset.Ioo 0 t, ((u₁ : O) - (u₁ : O) * ((x⁻¹ ^ i : Oˣ) : O))) = _
    rw [IdempotentNormalFormsLenFacts.addVal_prod, Finset.sum_congr rfl hfac, ← Finset.mul_sum, Nat.cast_sum]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hle : ∑ i ∈ Finset.Ioo 0 t, (s₀ + padicValNat ℓ i) ≤ t * s₀ + padicValNat ℓ t.factorial := by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    cases t with
    | zero => simp
    | succ t =>
      rw [theorem_n_five_delta_sum ℓ hℓ s₀ t, Nat.factorial_succ,
        padicValNat.mul (Nat.succ_ne_zero t) (Nat.factorial_ne_zero t)]
      exact add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ t)) (Nat.le_add_left _ _)
  gcongr
end Formalism.RepresentationBoundsCohomology.BR
