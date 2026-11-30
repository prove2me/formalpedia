-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.sum_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:28.236844+00:00
-- url     : https://prove2.me/submissions/ff058edc-fb09-4b6e-a60b-801decc390c4

import Mathlib
import Definitions.hex_db.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumChar
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
import Theorems.hex_80.hex_c5.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_sum_char
import Theorems.hex_db.hex_bb.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_conj_char
import Theorems.hex_2a.hex_19.Thm_UpperTheory_Reformulated_B_Qe46_sum_char


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ComplexConjugate
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
variable {G : Type} [CommGroup G] [Fintype G]
open Classical
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (χ ψ : G →* ℂˣ) :
    ∑ z, ((χ z : ℂˣ) : ℂ) * conj ((ψ z : ℂˣ) : ℂ) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  have : ∀ z, ((χ z : ℂˣ) : ℂ) * conj ((ψ z : ℂˣ) : ℂ) = (((χ * ψ⁻¹) z : ℂˣ) : ℂ) := by
    intro z
    rw [conj_char, MonoidHom.mul_apply, Units.val_mul]
  simp_rw [this]
  split_ifs with h
  · subst h
    simp
  · exact sum_char _ (fun hh => h (mul_inv_eq_one.mp hh))
end UpperTheory.Zero.LLC.CharacterSumPairs
