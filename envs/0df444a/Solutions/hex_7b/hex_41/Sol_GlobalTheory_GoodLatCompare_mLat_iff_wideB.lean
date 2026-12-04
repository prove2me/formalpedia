-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.mLat_iff_wideB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:14:37.747803+00:00
-- url     : https://prove2.me/submissions/ce211672-884b-4a67-99a2-8874d88f6899

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_36.hex_b2.Thm_GlobalTheory_GoodLatCompare_sideA_idem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
namespace GlobalTheory.GoodLatCompare
theorem _root_.solution : MLat ↔ WideB :=
  ⟨fun h D T hT j hj w hw LL _ _ _ => (sideA_idem_iff T j w LL hT.half.1).1 (h D T hT j hj w hw LL),
    fun h D T hT j hj w hw LL _ _ _ => (sideA_idem_iff T j w LL hT.half.1).2 (h D T hT j hj w hw LL)⟩
end GlobalTheory.GoodLatCompare
