-- Prove2me | solution 3 for GlobalTheory.gaussVal_supp_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:43:01.533399+00:00
-- url     : https://prove2.me/submissions/a1fb9dbe-000d-4223-90d6-0763ed42f5c2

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
