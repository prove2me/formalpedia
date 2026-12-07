-- Prove2me | solution 2 for SNumbers.entropyNumber_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:53.37111+00:00
-- url     : https://prove2.me/submissions/12ae1503-46d4-4534-be78-6f7082d7c08f

module
public import Definitions.hex_0d.hex_9c.Def_SNumbers_Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Definitions.hex_a1.hex_45.Def_SNumbers_Entropy
set_option autoImplicit true
@[expose] public section
public section
universe u
open Filter Topology
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {X Y Z : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
theorem solution (S : X →L[𝕜] Y) (n : ℕ) :
    entropyNumber S n = sInf (entropySet S n) := by 
  rfl
