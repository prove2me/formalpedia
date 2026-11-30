-- Prove2me | solution 1 for GlobalTheory.T.card_skew_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:06:09.143964+00:00
-- url     : https://prove2.me/submissions/b5e5e772-b24e-4be8-a4d9-126f07311cf0

import Mathlib
import Definitions.hex_cf.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEq
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEqStatement
import Theorems.hex_35.hex_44.Thm_GlobalTheory_SUCong_card_skewTr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → Nat.card (skewTr S σ H ϖ) = q ^ (Fintype.card n ^ 2 - 1) := by
  first | exact @GlobalTheory.SUCong.card_skewTr | exact GlobalTheory.SUCong.card_skewTr | (intros; apply GlobalTheory.SUCong.card_skewTr <;> assumption)
end _root_.GlobalTheory.T
