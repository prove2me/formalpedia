-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.ColValS.bord_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:53.248819+00:00
-- url     : https://prove2.me/submissions/43557c04-ae29-4d37-96a2-561a0cbdc9b5

import Mathlib
import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Matrix
variable {O : Type} [CommRing O]
theorem solution {m : ℕ} (M : Matrix (Fin m) (Fin m) O) (i : Fin m) :
    bord M i.succ 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold bord; try unfold i.succ; first | rfl | simp_all | ring | omega | grind | aesop)
