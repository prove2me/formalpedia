-- Prove2me | solution 1 for GlobalTheory.T.induced_product_drop_zero_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:11:09.42617+00:00
-- url     : https://prove2.me/submissions/d949cfa8-dbd1-48c2-8834-5f52c4721a83

import Mathlib
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_7d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
import Definitions.hex_27.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksReindexStrictMonoStatement
import Definitions.hex_e2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductDropZeroFactorsStatement
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_96.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactorsStatement
import Theorems.hex_6f.hex_ad.Thm_GlobalTheory_CompanionTheory_FineProd_ProdDrop_prodIrr_drop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r r' N : ℕ} (y : Fin r → IrrGL k) (hd : ∑ a, (y a).1 = N) (o : Fin r' → Fin r), StrictMono o → (∀ j, (y j).1 ≠ 0 → j ∈ Set.range o) → ∀ (hd' : ∑ a, (y (o a)).1 = N), Nonempty ((prodIrr y hd).Equiv (prodIrr (fun a => y (o a)) hd')) := by
  first | exact @GlobalTheory.CompanionTheory.FineProd.ProdDrop.prodIrr_drop | exact GlobalTheory.CompanionTheory.FineProd.ProdDrop.prodIrr_drop | (intros; apply GlobalTheory.CompanionTheory.FineProd.ProdDrop.prodIrr_drop <;> assumption)
end _root_.GlobalTheory.T
