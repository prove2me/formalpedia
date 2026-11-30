-- Prove2me | solution 1 for GlobalTheory.T.exists_whittakerDatum_and_halfLevels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:07:59.303915+00:00
-- url     : https://prove2.me/submissions/253d05e3-7cc0-4cbf-810a-1ed7f663e009

import Mathlib
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerDatumAndHalfLevels
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_2b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerDatumAndHalfLevelsStatement
import Theorems.hex_66.hex_e6.Thm_GlobalTheory_BadCount_Inh_exists_whit_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ), (∀ kv, ψ kv ≠ 1) → (∃ (P : Subgroup (G0g D.nd)) (lam : P →* ℂˣ), IsWhit D P lam ψ) ∧ ∀ k, ∃ H, IsHalf D k H := by
  first | exact @GlobalTheory.BadCount.Inh.exists_whit_half | exact GlobalTheory.BadCount.Inh.exists_whit_half | (intros; apply GlobalTheory.BadCount.Inh.exists_whit_half <;> assumption)
end _root_.GlobalTheory.T
