-- Prove2me | solution 3 for GlobalTheory.LKRes.glPiEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:56:58.381366+00:00
-- url     : https://prove2.me/submissions/af47b03f-a258-4637-897f-cbdf4aeddca2

import Mathlib
import Definitions.hex_37.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ShiftTw
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes
theorem solution {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (g : GL (Fin n) R) (i : Fin (d + 1)) (a b : Fin n) :
    ((glPiEquiv d n e g i : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) a b = e ((g : Matrix (Fin n) (Fin n) R) a b) i := by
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
