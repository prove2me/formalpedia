-- Prove2me | solution 3 for GroundTheory.GroupCoh.linearYonedaObjMap_f_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:31.341063+00:00
-- url     : https://prove2.me/submissions/257f15d6-529a-4c24-ad4b-68690171dc9e

import Mathlib
import Definitions.hex_a1.hex_5d.Def_GroundTheory_TateCohomology_DiagonalSuccIsoFreeInvSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits groupCohomology Rep
universe v w u
variable {R : Type w} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
theorem solution {X Y : ChainComplex C ℕ} (f : X ⟶ Y) (B : C) (n : ℕ)
    (x : Y.X n ⟶ B) : (linearYonedaObjMap (R := R) f B).f n x = f.f n ≫ x := by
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
  | (try unfold f.f; first | rfl | simp_all | ring | omega | grind | aesop)
