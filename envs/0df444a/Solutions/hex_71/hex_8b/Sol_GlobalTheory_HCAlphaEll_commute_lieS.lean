-- Prove2me | solution 1 for GlobalTheory.HCAlphaEll.commute_lieS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:38:43.664008+00:00
-- url     : https://prove2.me/submissions/cf25c1bf-5d35-4f27-aed0-665fafc30072

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_ff.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieAction
import Definitions.hex_20.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartLeftInvariantLaplacianOpPowEqIterateStatement
import Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticReproducingTestFunctionLaplacianStatement
import Definitions.hex_8f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebraStatement
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKTypeStatement
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInvariantLaplacianEqCasimirDecompositionStatement
import Definitions.hex_78.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyAnnihilatesCommutingLinearCombinationStatement
import Definitions.hex_3b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunction
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_CuspRep_lieS_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.HCAlphaEll
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.HCAlphaEll
theorem _root_.solution {z : Module.End ℂ (Sm E a)} (hz : ∀ X, Commute z (lie E a X)) (i j : Fin a) (x : Cinf E) :
    Commute z (lieS E a i j x) := by
  rw [lieS_apply]; exact hz _
end GlobalTheory.HCAlphaEll
