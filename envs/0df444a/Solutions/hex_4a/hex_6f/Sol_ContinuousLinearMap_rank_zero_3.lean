-- Prove2me | solution 3 for ContinuousLinearMap.rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:04.809062+00:00
-- url     : https://prove2.me/submissions/1504ff2a-8f2f-480c-9cad-49717ade7d7c

module
public import Definitions.hex_0d.hex_9c.Def_SNumbers_Basic
public import Definitions.hex_69.hex_54.Def_SNumbers_ContinuousLinearMapRank
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
theorem solution : (0 : X →L[𝕜] Y).rank = 0 := by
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
  | (try unfold rank; first | rfl | simp_all | ring | omega | grind | aesop)
