-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.maximalUnramifiedExtension_eq_adjoin_rootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:47.976037+00:00
-- url     : https://prove2.me/submissions/20da83be-a0c7-4fad-8639-39b8cbd1be67

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Theorems.hex_9e.hex_42.Thm_GroundTheory_LocalField_Padic_unramifiedTower_le_adjoin_rootsOfUnity
import Theorems.hex_93.hex_ec.Thm_GroundTheory_LocalField_Padic_coprime_pow_sub_one
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_c6.hex_da.Thm_GroundTheory_LocalField_exists_isPrimitiveRoot_card_pow_sub_one
import Theorems.hex_28.hex_7b.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
open Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosed Ω] [Algebra.IsSeparable ℚ_[p] Ω]
omit [Algebra.IsSeparable ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution :
    maximalUnramifiedExtension ℚ_[p] Ω =
      adjoin ℚ_[p] {ζ : Ω | ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ ζ ^ n = 1} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨m, hm⟩ := exists_mem_unramifiedTower hx
    have h1 := unramifiedTower_le_adjoin_rootsOfUnity p m hm
    refine adjoin.mono ℚ_[p] _ _ ?_ h1
    intro ζ hζ
    have hζ' : ζ ^ (p ^ (m + 1).factorial - 1) = 1 := hζ
    have hpos : 0 < p ^ (m + 1).factorial - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.factorial_ne_zero (m + 1)) hp.out.one_lt)
    exact ⟨p ^ (m + 1).factorial - 1, hpos,
      coprime_pow_sub_one p (Nat.factorial_ne_zero (m + 1)), hζ'⟩
  · rw [adjoin_le_iff]
    rintro ζ ⟨n, hn, hcop, hζn⟩
    have hφ : n.totient ≠ 0 := (Nat.totient_pos.2 hn).ne'
    obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_card_pow_sub_one (K := ℚ_[p]) (Ksep := Ω) hφ
    have hdvd : n ∣ p ^ n.totient - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1
        (Nat.ModEq.pow_totient hcop.symm).symm
    have hU := (isUnramifiedSubextension_adjoin hφ hξ).1
    rw [card_residueField] at hξ
    have : NeZero (p ^ n.totient - 1) := ⟨(Nat.sub_pos_of_lt
      (Nat.one_lt_pow hφ hp.out.one_lt)).ne'⟩
    obtain ⟨i, -, hi⟩ := hξ.eq_pow_of_pow_eq_one (ξ := ζ) (by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, hζn, one_pow])
    rw [← hi]
    exact hU.le_maximalUnramifiedExtension (pow_mem (mem_adjoin_simple_self ℚ_[p] ξ) i)
end GroundTheory.LocalField.Padic
