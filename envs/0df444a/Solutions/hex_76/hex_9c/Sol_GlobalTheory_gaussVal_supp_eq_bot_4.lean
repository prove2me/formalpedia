-- Prove2me | solution 4 for GlobalTheory.gaussVal_supp_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:07.749392+00:00
-- url     : https://prove2.me/submissions/d411bbec-55ea-4be8-a265-7b61955e548b

import Mathlib
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TensorContentEqPolyContentScalarCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
noncomputable section
open scoped NNReal TensorProduct
open MvPolynomial
variable {K Γ₀ σ τ : Type*} [Field K]
variable [LinearOrderedCommMonoidWithZero Γ₀] [Nontrivial Γ₀] (v : Valuation K Γ₀)
theorem solution : (gaussVal (σ := σ) v).supp = ⊥ := by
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
  | (try unfold supp; first | rfl | simp_all | ring | omega | grind | aesop)
