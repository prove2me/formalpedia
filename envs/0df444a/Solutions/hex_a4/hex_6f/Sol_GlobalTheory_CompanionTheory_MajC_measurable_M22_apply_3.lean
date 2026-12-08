-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.MajC.measurable_M22_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:42.931483+00:00
-- url     : https://prove2.me/submissions/a7704e3f-313c-4b4c-b679-3e81d8c6092a

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_3a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC
theorem solution (i j : Fin 2) : Measurable (fun h : M22 => h i j) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold M22; first | fun_prop | continuity | measurability | simp_all | aesop)
