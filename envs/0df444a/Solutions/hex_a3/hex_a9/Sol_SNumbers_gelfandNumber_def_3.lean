-- Prove2me | solution 3 for SNumbers.gelfandNumber_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.228241+00:00
-- url     : https://prove2.me/submissions/8eeea766-522d-4e65-83c2-8ba9d0fb3f78

module
public import Definitions.hex_69.hex_54.Def_SNumbers_ContinuousLinearMapRank
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {W X Y Z : Type u}
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
set_option maxHeartbeats 120000
theorem solution (S : X →L[𝕜] Y) (n : ℕ) :
    gelfandNumber S n = sInf (gelfandSet S n) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
