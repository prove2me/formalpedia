-- Prove2me | solution 3 for GroundTheory.GroupCoh.whiskerRight_hom_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:26:51.112514+00:00
-- url     : https://prove2.me/submissions/2dc6a1d2-0c85-4e09-bb4e-8aff72c41025

import Mathlib
import Definitions.hex_74.hex_a5.Def_GroundTheory_TateCohomology_InducedNorm
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_ab.hex_b8.Def_GroundTheory_TateCohomology_TateConnecting
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (k G)
variable {k G}
variable (k G)
variable {k G}
variable {A B : Rep.{u} k G}
theorem solution (f : A ⟶ B) (Y : Rep.{u} k G) (a : A) (y : Y) :
    (f ▷ Y).hom (a ⊗ₜ[k] y : (A ⊗ Y : Rep k G)) = f.hom a ⊗ₜ[k] y := by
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
  | (try unfold Rep; try unfold f.hom; first | rfl | ring | abel | norm_num | simp_all | grind)
