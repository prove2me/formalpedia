-- Prove2me | solution 1 for GlobalTheory.T.ring_hom_from_padic_unique_of_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:29.06021+00:00
-- url     : https://prove2.me/submissions/6c06de1d-cab9-43d3-9351-be35dc3c22d1

import Mathlib
import Definitions.hex_f2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFromPadicUniqueOfSep
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_1d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomFromPadicUniqueOfSepStatement
import Theorems.hex_48.hex_e3.Thm_GlobalTheory_padicInt_ringHom_ext_of_separated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [Ring R], (∀ x : R, (∀ n : ℕ, ∃ y : R, x = (p : R) ^ n * y) → x = 0) → ∀ f g : ℤ_[p] →+* R, f = g := by
  first | exact @GlobalTheory.padicInt_ringHom_ext_of_separated | exact GlobalTheory.padicInt_ringHom_ext_of_separated | (intros; apply GlobalTheory.padicInt_ringHom_ext_of_separated <;> assumption)
end _root_.GlobalTheory.T
