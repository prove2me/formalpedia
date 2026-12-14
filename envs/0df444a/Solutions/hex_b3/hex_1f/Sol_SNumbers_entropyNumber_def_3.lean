-- Prove2me | solution 3 for SNumbers.entropyNumber_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:38.768239+00:00
-- url     : https://prove2.me/submissions/a002ba51-c8d9-47d9-94cf-47ed4304631a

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
  | (try unfold entropyNumber; try unfold sInf; try unfold entropySet; first | rfl | simp_all | ring | omega | grind | aesop)
