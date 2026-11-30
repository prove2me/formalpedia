-- Prove2me | solution 1 for GlobalTheory.AlmostEt.LevDer.pow_inl_add_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:42:13.620223+00:00
-- url     : https://prove2.me/submissions/f2223994-d0ba-4feb-9edf-293cc0c88d53

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
import Theorems.hex_f3.hex_b6.Thm_GlobalTheory_AlmostEt_LevDer_sq_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
  [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
namespace GlobalTheory.AlmostEt.LevDer
theorem _root_.solution (a : S) (m : M) (N : ℕ) :
    (inl a + inr m : TrivSqZeroExt S M) ^ N = inl (a ^ N) + inr (((N : S) * a ^ (N - 1)) • m) := by
  have := eval_add_of_sq_eq_zero (X ^ N : Polynomial (TrivSqZeroExt S M)) (inl a) (inr m) (sq_inr m)
  simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_natCast] at this
  rw [this, eval_C, inl_pow, inl_pow, ← inl_natCast, ← inl_mul, inl_mul_inr]
end GlobalTheory.AlmostEt.LevDer
