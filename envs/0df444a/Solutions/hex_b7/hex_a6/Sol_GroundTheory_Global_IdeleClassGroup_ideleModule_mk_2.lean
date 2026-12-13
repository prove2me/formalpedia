-- Prove2me | solution 2 for GroundTheory.Global.IdeleClassGroup.ideleModule_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:08.542847+00:00
-- url     : https://prove2.me/submissions/d1170404-ebe0-4936-bdcb-7362c0a0dfb9

import Mathlib
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.IdeleClassGroup
theorem solution (x : IdeleGroup K) :
    ideleModule K (mk K x) = IdeleGroup.ideleModule K x := by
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
  | (try unfold ideleModule; try unfold IdeleGroup.ideleModule; first | rfl | ring | abel | norm_num | simp_all | grind)
