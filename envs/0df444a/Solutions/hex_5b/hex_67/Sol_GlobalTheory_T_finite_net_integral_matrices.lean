-- Prove2me | solution 1 for GlobalTheory.T.finite_net_integral_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:06:00.420734+00:00
-- url     : https://prove2.me/submissions/32994145-1382-40c0-9fea-994835bdd68e

import Mathlib
import Definitions.hex_6a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNetIntegralMatrices
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNetIntegralMatricesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_5f.hex_dd.Thm_GlobalTheory_GJReg_FinReps_finite_reps_intM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (t : k),
    t ≠ 0 → valuation k t < 1 → ∀ N M : ℕ, ∃ R : Finset (Matrix (Fin n) (Fin n) k),
      (∀ Y ∈ R, t ^ N • Y ∈ intM k (Fin n) (Fin n)) ∧
      ∀ X, t ^ N • X ∈ intM k (Fin n) (Fin n) → ∃ Y ∈ R, ∃ E ∈ intM k (Fin n) (Fin n), X = Y + t ^ M • E := by
  first | exact @GlobalTheory.GJReg.FinReps.finite_reps_intM | exact GlobalTheory.GJReg.FinReps.finite_reps_intM | (intros; apply GlobalTheory.GJReg.FinReps.finite_reps_intM <;> assumption)
end _root_.GlobalTheory.T
