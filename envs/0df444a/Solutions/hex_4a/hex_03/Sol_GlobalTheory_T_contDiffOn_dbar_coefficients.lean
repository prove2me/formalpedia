-- Prove2me | solution 1 for GlobalTheory.T.contDiffOn_dbar_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:25:12.879273+00:00
-- url     : https://prove2.me/submissions/6a9c5256-73e9-4162-b80b-53ab546f0d50

import Mathlib
import Definitions.hex_50.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnDbarCoefficients
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_64.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnDbarCoefficientsStatement
import Theorems.hex_c7.hex_10.Thm_GlobalTheory_CxForm_contDiffOn_repr_dbarAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {γ : V n → Alt n} {U : Set (V n)}, IsOpen U → (∀ S, ContDiffOn ℝ ∞ (fun v => (bas n).repr (γ v) S) U) → ∀ (T : Finset (Fin (n + n))), ContDiffOn ℝ ∞ (fun v => (bas n).repr (dbarAt γ v) T) U := by
  first | exact @GlobalTheory.CxForm.contDiffOn_repr_dbarAt | exact GlobalTheory.CxForm.contDiffOn_repr_dbarAt | (intros; apply GlobalTheory.CxForm.contDiffOn_repr_dbarAt <;> assumption)
end _root_.GlobalTheory.T
