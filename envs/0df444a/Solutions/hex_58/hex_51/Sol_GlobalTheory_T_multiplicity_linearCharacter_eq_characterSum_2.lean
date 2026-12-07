-- Prove2me | solution 2 for GlobalTheory.T.multiplicity_linearCharacter_eq_characterSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:42.863994+00:00
-- url     : https://prove2.me/submissions/23f67f7d-1093-4e7d-b153-dd54fd0f1140

import Mathlib
import Definitions.hex_24.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityLinearCharacterEqCharacterSum
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityLinearCharacterEqCharacterSumStatement
import Theorems.hex_bc.hex_5e.Thm_GlobalTheory_multiplicity_linearCharacter_eq_characterSum_nOf_eq_charSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K] (G : Type) [Group G] [Fintype G] (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] (τ : Representation K G W) (H : Subgroup G) [Fintype H] (ψ : H →* Kˣ), (Formalism.IndefR.IndefiniteEpsilonOperator.nOf τ ⟨H, ψ⟩ : K) = (Nat.card H : K)⁻¹ * ∑ h : H, Formalism.IndefR.TransferLatticeStatement.charOf τ (h : G) * (((ψ h)⁻¹ : Kˣ) : K) := by
  first | exact @GlobalTheory.multiplicity_linearCharacter_eq_characterSum.nOf_eq_charSum | exact GlobalTheory.multiplicity_linearCharacter_eq_characterSum.nOf_eq_charSum | (intros; apply GlobalTheory.multiplicity_linearCharacter_eq_characterSum.nOf_eq_charSum <;> assumption)
end _root_.GlobalTheory.T
