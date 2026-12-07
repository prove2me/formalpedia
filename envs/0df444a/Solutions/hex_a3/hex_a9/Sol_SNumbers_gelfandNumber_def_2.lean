-- Prove2me | solution 2 for SNumbers.gelfandNumber_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:53.109272+00:00
-- url     : https://prove2.me/submissions/ce378391-943c-4c8f-b25a-328afc752cd1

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
theorem solution (S : X →L[𝕜] Y) (n : ℕ) :
    gelfandNumber S n = sInf (gelfandSet S n) := by 
  rfl
