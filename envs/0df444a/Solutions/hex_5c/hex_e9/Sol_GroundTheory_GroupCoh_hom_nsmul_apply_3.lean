-- Prove2me | solution 3 for GroundTheory.GroupCoh.hom_nsmul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:42.988014+00:00
-- url     : https://prove2.me/submissions/a4e7cb52-b39a-4b97-9a9f-9c086b00581f

import Mathlib
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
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
open CategoryTheory Limits Rep
universe u
variable {k H : Type u} [CommRing k] [Group H] {A B : Rep.{u} k H}
theorem solution (f : A ⟶ B) (n : ℕ) (x : A) : f.hom (n • x) = n • f.hom x := by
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
  | (try unfold f.hom; first | rfl | simp_all | ring | omega | grind | aesop)
