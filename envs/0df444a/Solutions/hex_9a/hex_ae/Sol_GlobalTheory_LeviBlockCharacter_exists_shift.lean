-- Prove2me | solution 1 for GlobalTheory.LeviBlockCharacter.exists_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:19:24.127417+00:00
-- url     : https://prove2.me/submissions/09cb2d3c-7bac-4c37-b6be-68fa7d0cc778

import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_58.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterResidueFieldsEqProdGenericShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviBlockCharacter
namespace GlobalTheory.LeviBlockCharacter
theorem _root_.solution {F : Type} [Field F] [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (χ : AddChar F ℂ) : ∃ a : F, ∀ x, χ x = ψ (a * x) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hinj : Function.Injective ψ.mulShift :=
    AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ)
  have hbij : Function.Bijective ψ.mulShift :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, (AddChar.card_eq).symm⟩
  obtain ⟨a, ha⟩ := hbij.2 χ
  exact ⟨a, fun x => by rw [← ha, AddChar.mulShift_apply]⟩
end GlobalTheory.LeviBlockCharacter
