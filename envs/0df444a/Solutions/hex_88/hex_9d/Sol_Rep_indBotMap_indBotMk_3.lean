-- Prove2me | solution 3 for Rep.indBotMap_indBotMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:22:35.562683+00:00
-- url     : https://prove2.me/submissions/a08e415a-6653-48e2-b338-1d7dc928bb51

import Mathlib
import Definitions.hex_81.hex_a1.Def_GroupCohomology_TateCohomology
import Definitions.hex_46.hex_ac.Def_GroupCohomology_TateDimensionShift
import Definitions.hex_62.hex_30.Def_GroupCohomology_TateDimensionShiftMaps

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep MonoidalCategory
theorem solution {k G : Type u} [CommRing k] [Group G] {A B : Rep.{u} k G} (φ : A ⟶ B) (g : G) (a : A) :
    (Rep.indBotMap φ).hom (A.indBotMk g a) = B.indBotMk g (φ.hom a) := by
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
  | (try unfold Rep.indBotMap; try unfold A.indBotMk; try unfold B.indBotMk; first | rfl | ring | abel | norm_num | simp_all | grind)
