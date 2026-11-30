-- Prove2me | solution 1 for GlobalTheory.T.bettiKummerRelationPadic_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:33.495387+00:00
-- url     : https://prove2.me/submissions/2c24baa1-b2cc-49aa-9a0e-3b679c91d2aa

import Mathlib
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicSmul
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_e0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicSmulStatement
import Theorems.hex_e0.hex_f4.Thm_GlobalTheory_KZ_BettiB_btZ_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] (r : ℤ_[l]) (b : X.Fn l) (c : Gam N l → MvPolynomial (Fin 2) ℤ_[l]), BtZ X N l b c → BtZ X N l (r • b) (r • c) := by
  first | exact @GlobalTheory.KZ.BettiB.btZ_smul | exact GlobalTheory.KZ.BettiB.btZ_smul | (intros; apply GlobalTheory.KZ.BettiB.btZ_smul <;> assumption)
end _root_.GlobalTheory.T
