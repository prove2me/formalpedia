-- Prove2me | solution 3 for GlobalTheory.SplitSpread.sum_eq_degree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:49.004693+00:00
-- url     : https://prove2.me/submissions/94ab70a2-e148-455d-84d8-0f02e15d6a64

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
  | (try unfold s.sum; try unfold s.degree; first | rfl | omega | ring | norm_num | simp_all | grind)
