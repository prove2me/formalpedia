-- Prove2me | solution 3 for GroundTheory.GroupCoh.moduleHom_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:17:25.225124+00:00
-- url     : https://prove2.me/submissions/ed7c2d9f-b314-471d-8138-3e8c47932a2c

import Mathlib
import Definitions.hex_44.hex_56.Def_GroundTheory_TateCohomology_AugmentationSES
import Definitions.hex_ab.hex_b8.Def_GroundTheory_TateCohomology_TateConnecting
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory groupCohomology
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [Fintype G]
theorem solution {M N : ModuleCat.{u} k} (f : M ⟶ N) (c : k) (y : M) :
    f.hom (c • y) = c • f.hom y := by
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
  | (try unfold f.hom; first | rfl | ring | abel | norm_num | simp_all | grind)
