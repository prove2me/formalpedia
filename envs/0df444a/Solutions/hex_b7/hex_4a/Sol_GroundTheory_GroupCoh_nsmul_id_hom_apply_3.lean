-- Prove2me | solution 3 for GroundTheory.GroupCoh.nsmul_id_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:39.307701+00:00
-- url     : https://prove2.me/submissions/1242a400-431e-41f3-8a2b-0b5089cdd88c

import Mathlib
import Definitions.hex_64.hex_aa.Def_GroundTheory_TateCohomology_PGroupCohTrivial
import Definitions.hex_75.hex_66.Def_GroundTheory_TateCohomology_TateAddEquivAbelianizationTateClass
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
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
open CategoryTheory Limits Rep groupHomology
universe u
variable {k G : Type u} [CommRing k] [Group G]
theorem solution (M : Rep.{u} k G) (n : ℕ) (x : M) : (n • 𝟙 M).hom x = n • x := by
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
