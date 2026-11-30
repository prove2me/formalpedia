-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.Tr.dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:53:32.606268+00:00
-- url     : https://prove2.me/submissions/97795f81-7278-44ca-a9ea-ddeafbd679c5

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_bd.hex_c9.Thm_GlobalTheory_GoodCharsCompare_Tr_mul
import Theorems.hex_b3.hex_fa.Thm_GlobalTheory_GoodCharsCompare_Tr_unique
import Theorems.hex_83.hex_f3.Thm_GlobalTheory_GoodCharsCompare_exists_tr
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
namespace Tr
theorem _root_.solution {β : Fbar g ≃* Fbar g} {f f' q q' : (ZMod g)[X]} (hf : f.Monic) (hq : q.Monic) (h : Tr β f f')
    (h' : Tr β q q') (hd : q ∣ f) : q' ∣ f' := by
  obtain ⟨t, rfl⟩ := hd
  have ht := hq.of_mul_monic_left hf
  obtain ⟨t', ht'⟩ := exists_tr β _ t ht rfl
  exact ⟨t', h.unique (h'.mul hq.ne_zero ht.ne_zero ht')⟩
end Tr
end GlobalTheory.GoodCharsCompare
