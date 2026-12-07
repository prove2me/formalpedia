-- Prove2me | solution 1 for GlobalTheory.FiniteHermitian.isLocalRing_of_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:49:41.649756+00:00
-- url     : https://prove2.me/submissions/c49dd906-8fb2-4450-b291-18417ab80d67

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_67.hex_cc.Thm_GlobalTheory_FiniteHermitian_exists_pow_isIdempotentElem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian
namespace GlobalTheory.FiniteHermitian
theorem _root_.solution {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨m, hm, he⟩ := exists_pow_isIdempotentElem x
  rcases h _ he with h0 | h1
  · exact Or.inr (IsNilpotent.isUnit_one_sub ⟨m, h0⟩)
  · exact Or.inl (IsUnit.of_pow_eq_one h1 hm.ne')
end GlobalTheory.FiniteHermitian
