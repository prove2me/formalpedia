-- Prove2me | solution 2 for GroundTheory.Automorphic.aeval_C_mul_X_pow_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:10.484218+00:00
-- url     : https://prove2.me/submissions/1a97aa02-137a-47b2-9b25-77432ce5c3e5

import Mathlib
import Definitions.hex_01.hex_86.Def_GroundTheory_AutomorphicForms_StableConjCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Polynomial Module Matrix
variable {E V V' : Type*} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup V'] [Module E V'] [FiniteDimensional E V']
variable {f : Module.End E V} {v : V}
omit [FiniteDimensional E V]
theorem solution (f : Module.End E V) (a : E) (k : ℕ) (x : V) :
    aeval f (C a * X ^ k) x = a • (f ^ k) x := by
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
  | (try unfold aeval; first | rfl | simp_all | ring | omega | grind | aesop)
