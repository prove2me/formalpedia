-- Prove2me | solution 1 for GlobalTheory.T.pic_divisible_dedekind_finiteType_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:05:42.85083+00:00
-- url     : https://prove2.me/submissions/28832dc3-0930-462e-9702-df4f9a20d0de

import Mathlib
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
import Mathlib
import Definitions.hex_92.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosedStatement
import Theorems.hex_2f.hex_3a.Thm_GlobalTheory_PicDiv_pic_divisible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ c : CommRing.Pic B, ∃ d, d ^ q = c := by
  first | (exact @GlobalTheory.PicDiv.pic_divisible) | (exact GlobalTheory.PicDiv.pic_divisible) | (intros; apply GlobalTheory.PicDiv.pic_divisible  <;> assumption)
end _root_.GlobalTheory.T
