-- Prove2me | solution 3 for GlobalTheory.FiniteOrderUnipotent.end_neg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:13.00268+00:00
-- url     : https://prove2.me/submissions/3e73cf5c-0ca6-4793-81f6-50ce2f1e1c6d

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
theorem solution (f : AddMonoid.End A) (x : A) : (-f) x = -f x := by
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
