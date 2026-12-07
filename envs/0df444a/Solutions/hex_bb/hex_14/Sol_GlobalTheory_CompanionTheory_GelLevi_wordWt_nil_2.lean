-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GelLevi.wordWt_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:43:02.059485+00:00
-- url     : https://prove2.me/submissions/8ec2b068-e2cb-42e1-a2bd-6b85c60bc276

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
theorem solution (blk : ι → ℕ) : wordWt blk [] = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
