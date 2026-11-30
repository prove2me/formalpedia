-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.foldOK_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:24:18.510868+00:00
-- url     : https://prove2.me/submissions/1f443be5-94c3-4d82-87c5-d4906ee14fbe

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_38.hex_26.Thm_Formalism_L2_SG_PoincareInHH_Cut_phWellDef_of_steps
import Theorems.hex_65.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_phReprod_of
import Theorems.hex_69.hex_fd.Thm_Formalism_L2_SG_PoincareInHH_Cut_phMeas_of
import Theorems.hex_cb.hex_42.Thm_Formalism_L2_SG_PoincareInHH_Cut_phProps_of_steps
import Theorems.hex_24.hex_d8.Thm_Formalism_L2_SG_PoincareInHH_Cut_foldOK_of
import Theorems.hex_33.hex_eb.Thm_Formalism_L2_SG_PoincareInHH_Cut_iFinite_of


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
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized) (hR : FoldReadyX X) (hS : KsetSplit X u)
    (hN : UnipotentConjugateInLevel X u) (hL : RatLevi X u) (hP : PsiProd X u) (hW : WuDecay.WuDecay X) (hF : SratFund X u)
    (hM : MultPoly X) (hU : IUnfold X u hK) : WuDecay.FoldOK X u hK := by
  have hWD := phWellDef_of_steps X u hK hS hN
  exact foldOK_of X u hK (phProps_of_steps X u hK hKL hR hS hN hL hP) (iFinite_of X u hK hF hM hW hWD hU)
    (phReprod_of X u hK hKL hWD (phMeas_of X u hK hKL hWD hR) hR (hW u).1)
end Formalism.L2.SG.PoincareInHH.Cut
