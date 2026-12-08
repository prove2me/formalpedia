-- Prove2me | solution 3 for GroundTheory.ProfCoh.charBar_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:39.315579+00:00
-- url     : https://prove2.me/submissions/34e97a54-e0da-4130-895d-af65f983fa9f

import Mathlib
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_8a.hex_f9.Def_GroundTheory_ProfiniteCohomology_CyclicCupInflation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
variable {G : Type} [Group G]
theorem solution (χ : Additive G →+ AddCircle (1 : ℚ)) (x : G) :
    charBar χ (Additive.ofMul (x : G ⧸ charKer χ)) = χ (Additive.ofMul x) := by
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
  | (try unfold charKer; try unfold Additive.ofMul; first | rfl | simp_all | ring | omega | grind | aesop)
