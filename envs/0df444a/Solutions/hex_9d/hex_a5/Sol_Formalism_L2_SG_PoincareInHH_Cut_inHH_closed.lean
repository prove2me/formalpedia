-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.inHH_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:50:02.392276+00:00
-- url     : https://prove2.me/submissions/e0afdce4-743b-4473-abc9-e97d9dcfa998

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Theorems.hex_d4.hex_19.Thm_Formalism_L2_SG_PoincareInHH_Cut_poincare_in_holomorphic_space
import Theorems.hex_de.hex_58.Thm_Formalism_L2_SG_PoincareInHH_Cut_foldReadyX_holds
import Theorems.hex_59.hex_4d.Thm_Formalism_L2_SG_PoincareInHH_Cut_sratFund_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hS : KsetSplit X u) (hN : UnipotentConjugateInLevel X u) (hL : RatLevi X u) (hP : PsiProd X u)
    (hW : WuDecay.WuDecay X) (hM : MultPoly X) (hU : IUnfold X u hK) (hFB : FundBridge X) (hPM : PserMeas X u hK)
    (hRph : PserRph X u hK) (hPI : PhInt X) (hRF : ArchimedeanConvolutionFixesInvariantL2 X) (hEF : IdempotentFixesInvariantL2 X) : InHH X u hK :=
  poincare_in_holomorphic_space X u hK (foldReadyX_holds X) hS hN hL hP hW (sratFund_holds X u) hM hU hFB hPM hRph hPI hRF hEF
end Formalism.L2.SG.PoincareInHH.Cut
