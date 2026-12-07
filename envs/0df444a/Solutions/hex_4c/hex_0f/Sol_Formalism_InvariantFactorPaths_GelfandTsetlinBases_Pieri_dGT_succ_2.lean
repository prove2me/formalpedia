-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.Pieri.dGT_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:20.37893+00:00
-- url     : https://prove2.me/submissions/c7b42eb5-6272-47de-8830-b3b266d87f7f

import Mathlib
import Definitions.hex_4a.hex_b0.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementP
import Definitions.hex_b9.hex_07.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_AntitoneOfMemGtBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.Pieri
theorem solution {n : ℕ} (μ : Fin (n + 1) → ℤ) : dGT (n + 1) μ = ∑ κ ∈ gtBox μ, dGT n κ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
