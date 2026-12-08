-- Prove2me | solution 3 for BookProof.FockDegreesOfFreedom.YangMills3D.ghostRawCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:54.76817+00:00
-- url     : https://prove2.me/submissions/936bd045-dce4-4678-af6a-3cab58bdd888

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.YangMills3D.ghostRawCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.YangMills3D



open Fintype
theorem solution : Fintype.card GhostRaw = 31 + 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold GhostRaw; first | rfl | omega | ring | norm_num | simp_all | grind)
