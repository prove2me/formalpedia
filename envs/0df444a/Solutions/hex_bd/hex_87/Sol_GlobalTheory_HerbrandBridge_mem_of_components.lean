-- Prove2me | solution 1 for GlobalTheory.HerbrandBridge.mem_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:50:45.18967+00:00
-- url     : https://prove2.me/submissions/83e648c6-c4af-4ea5-a60f-a0fc52ed665d

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDetStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationPreimageIffEvalMemStatement
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEvalStatement
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalQuotientRingVectorAtPointsInjectiveStatement
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenSublatticeFreeLatticeIffEvalStatement
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenSublatticeIffEvalFlatStatement
import Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspace
import Theorems.hex_72.hex_41.Thm_GlobalTheory_T_mem_filtration_of_components_mem_eigenSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
open GlobalTheory GlobalTheory.HerbrandBridge
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference (freeLattice unif IsFiltration filSpace eigenSub eigenQuot lie quotMap addVal)
namespace GlobalTheory.HerbrandBridge
theorem _root_.solution : ∀ (C : Type) [Field C] (w : Valuation C ℝ≥0) (S : Type) [Fintype S]
    [DecidableEq S] (a : S → w.valuationSubring) (N : ℕ)
    (F : Submodule w.valuationSubring (S → Fin N → C)), Function.Injective a → IsFiltration a F →
    ∀ x ∈ freeLattice a N, (∀ s, x s ∈ filSpace F s) → x ∈ F :=
  GlobalTheory.T.mem_filtration_of_components_mem_eigenSpan
end GlobalTheory.HerbrandBridge
