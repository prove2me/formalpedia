-- Prove2me | solution 2 for GroundTheory.ProfCoh.mackeyProj_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:35.030952+00:00
-- url     : https://prove2.me/submissions/3886623d-59e7-4c86-8a91-dc7680ed3d79

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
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
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
variable (N : Rep.{u} k U)
theorem solution (x : G) (f : Rep.coind U.subtype N) (h : H) :
    ((mackeyProj U ι N x).hom f).1 h = f.1 (x * ι h) := by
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
  | (try unfold mackeyProj; first | rfl | simp_all | ring | omega | grind | aesop)
