-- Prove2me | solution 1 for GlobalTheory.GenericCharBlock.single_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:54:08.69055+00:00
-- url     : https://prove2.me/submissions/25484bf6-835d-4b75-9b68-a241edf945f9

import Mathlib
import Definitions.hex_b4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfGenericCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.GenericCharBlock
open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GenericCharBlock
theorem _root_.solution (i j : ι) (x : K) : single i j x = x • single i j (1 : K) := by
  rw [smul_single, smul_eq_mul, mul_one]
end GlobalTheory.GenericCharBlock
