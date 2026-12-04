-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.HCD.adZ_apply
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:10:36.97846+00:00
-- url     : https://prove2.me/submissions/aa6432c4-1819-4239-a2e7-3bcd9ea07d7c

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (Z T : Module.End ℂ V) : adZ Z T = Z * T - T * Z := by
  simp [adZ]
