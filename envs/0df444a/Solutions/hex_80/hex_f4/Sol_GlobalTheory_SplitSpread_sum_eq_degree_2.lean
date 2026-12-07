-- Prove2me | solution 2 for GlobalTheory.SplitSpread.sum_eq_degree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:02.754529+00:00
-- url     : https://prove2.me/submissions/702606af-30d7-4adc-9067-bdce5de4a661

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoCommonZeroSpreadsConstructibleNbhdStatement
import Definitions.hex_b7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplittingAbsenceSpreads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace TensorProduct
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SplitSpread
open MvPolynomial
theorem solution {σ : Type} (s : σ →₀ ℕ) : (s.sum fun _ e => e) = s.degree := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
