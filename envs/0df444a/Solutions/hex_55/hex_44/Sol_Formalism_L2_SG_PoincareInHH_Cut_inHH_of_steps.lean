-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.inHH_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:18.670301+00:00
-- url     : https://prove2.me/submissions/d0731c49-e0ec-4503-90c2-13a1b3410d30

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_d9.hex_38.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_measurable
import Theorems.hex_38.hex_26.Thm_Formalism_L2_SG_PoincareInHH_Cut_phWellDef_of_steps
import Theorems.hex_cb.hex_42.Thm_Formalism_L2_SG_PoincareInHH_Cut_phProps_of_steps
import Theorems.hex_9b.hex_09.Thm_Formalism_L2_SG_PoincareInHH_Cut_foldOK_of_steps
import Theorems.hex_bb.hex_55.Thm_Formalism_L2_SG_PoincareInHH_Cut_inHH_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized) (hR : FoldReadyX X)
    (ha : @PoincareSeriesSquareIntegrable.PoincareSeriesFinite X.B.I.GA _ _ _ hR.1 hR.2.1 hR.2.2.1 _ hR.2.2.2.1 (X.B.I.muA X.B.μf)
      (@muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar))
    (hb : @PoincareSeriesSquareIntegrable.PoincareSeriesMemLp X.B.I.GA _ _ _ hR.1 hR.2.1 hR.2.2.1 _ hR.2.2.2.1 (X.B.I.muA X.B.μf)
      (@muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar))
    (hS : KsetSplit X u) (hN : UnipotentConjugateInLevel X u) (hL : RatLevi X u) (hP : PsiProd X u) (hW : WuDecay.WuDecay X)
    (hF : SratFund X u) (hM : MultPoly X) (hU : IUnfold X u hK) (hFB : FundBridge X) (hPM : PserMeas X u hK)
    (hRph : PserRph X u hK) (hPI : PhInt X) (hRF : ArchimedeanConvolutionFixesInvariantL2 X) (hEF : IdempotentFixesInvariantL2 X) : InHH X u hK :=
  inHH_of X u hK hR ha hb hFB (foldOK_of_steps X u hK hKL hR hS hN hL hP hW hF hM hU)
    (phProps_of_steps X u hK hKL hR hS hN hL hP) (phWellDef_of_steps X u hK hS hN) hPM hRph hPI hRF hEF hKL
    (level_subgroup_measurable X hK hKL)
end Formalism.L2.SG.PoincareInHH.Cut
