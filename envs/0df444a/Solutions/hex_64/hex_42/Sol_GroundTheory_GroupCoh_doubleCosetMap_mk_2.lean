-- Prove2me | solution 2 for GroundTheory.GroupCoh.doubleCosetMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:26.593207+00:00
-- url     : https://prove2.me/submissions/33294ae9-99f0-4345-898e-2b970b0c0944

import Mathlib
import Definitions.hex_53.hex_31.Def_GroundTheory_TateCohomology_DoubleCosetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Pointwise
open GroundTheory GroundTheory.GroupCoh
variable {G : Type*} [Group G] (T S : Subgroup G)
theorem solution (g : G) (t : T) :
    doubleCosetMap T S g (t : T ⧸ (T ⊓ MulAut.conj g • S).subgroupOf T) = ((t * g : G) : G ⧸ S) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
