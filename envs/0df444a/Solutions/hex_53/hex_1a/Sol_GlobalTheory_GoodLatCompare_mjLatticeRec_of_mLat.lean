-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.mjLatticeRec_of_mLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:09.032964+00:00
-- url     : https://prove2.me/submissions/1cea18d7-dc0f-4e07-b64b-84cdefb5e7a7

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_4a.hex_7d.Thm_GlobalTheory_GoodLatCompare_isCentralIdempotent_of_goodSeriesIdempotent
import Theorems.hex_7b.hex_41.Thm_GlobalTheory_GoodLatCompare_mLat_iff_wideB
import Theorems.hex_cb.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodBasisCentralIdempotents_isKappa_kaWt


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
theorem _root_.solution (h : MLat) (D : D7) : MjLatticeRec D := by
  intro T hT hK hn j hj LL _ _ _ σ₀ _ WL _ _ _ _ _ _ _ _ W _ _ A ι hA χ hχ ψ hψ eC he
  exact mLat_iff_wideB.1 h D T.toCore hT.toLawsM j hj _ (isKappa_kaWt hK hn hj) LL WL W A ι hA χ hχ ψ hψ eC
    (isCentralIdempotent_of_goodSeriesIdempotent σ₀ he)
end GlobalTheory.GoodLatCompare
