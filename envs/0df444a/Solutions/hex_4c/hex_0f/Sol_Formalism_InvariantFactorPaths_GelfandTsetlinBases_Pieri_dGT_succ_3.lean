-- Prove2me | solution 3 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.Pieri.dGT_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:18.319784+00:00
-- url     : https://prove2.me/submissions/7fc78b64-0d2a-4532-9693-8d636f8b21e0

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
  | (try unfold dGT; try unfold gtBox; first | rfl | omega | ring | norm_num | simp_all | grind)
