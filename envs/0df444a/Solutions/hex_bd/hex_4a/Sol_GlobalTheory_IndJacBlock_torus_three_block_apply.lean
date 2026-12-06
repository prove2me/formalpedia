-- Prove2me | solution 1 for GlobalTheory.IndJacBlock.torus_three_block_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:03:05.630587+00:00
-- url     : https://prove2.me/submissions/5bd6ba8a-4f42-4ca5-9cda-0094cbdfaf1d

import Mathlib
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_d8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedFullRankIrreducible
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open GlobalTheory GlobalTheory.IndJacBlock
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndJacBlock
theorem _root_.solution (d : ℕ) (p : kˣ × kˣ) (j : Fin 3) :
    tor3 k d p j = Matrix.GeneralLinearGroup.scalar _ (torEntry k d p j) := rfl
end GlobalTheory.IndJacBlock
