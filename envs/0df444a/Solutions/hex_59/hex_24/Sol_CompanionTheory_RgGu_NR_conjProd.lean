-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.conjProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:41:41.275939+00:00
-- url     : https://prove2.me/submissions/cd119662-db38-45f7-a5ed-4a4586dc6cd8

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2e.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ConjProd
import Theorems.hex_67.hex_53.Thm_CompanionTheory_RgGu_NR_ConjProd_conjEquiv_piTensor
import Theorems.hex_a3.hex_97.Thm_CompanionTheory_RgGu_NR_ConjProd_conjEquiv_parInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open ConjProd
namespace CompanionTheory.RgGu.NR
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    ConjProd k := by
  intro h N d hd X Y _ _ _ _ π σ hc
  exact conjEquiv_parInd _ _ _ (conjEquiv_piTensor π σ hc)
end CompanionTheory.RgGu.NR
