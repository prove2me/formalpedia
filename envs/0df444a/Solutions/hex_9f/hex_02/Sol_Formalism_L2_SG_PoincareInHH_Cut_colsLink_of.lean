-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.colsLink_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:09:53.805132+00:00
-- url     : https://prove2.me/submissions/a9719fbd-9188-4ae1-a5d7-4f3c51bbd319

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_3d.hex_67.Thm_Formalism_L2_SG_PoincareInHH_Cut_Ku_le_K0
import Theorems.hex_ce.hex_b9.Thm_Formalism_L2_SG_PoincareInHH_Cut_stabTriv_of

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
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hC : BaseLevelSetClosed X u) (hF : GamFinOrd X u) (hU : GamUnip X u)
    (hCF : ClassFin X u hK) : ColsLink X u hK :=
  ⟨Ku_le_K0 X u hK, stabTriv_of X u hC hF hU, hCF⟩
end Formalism.L2.SG.PoincareInHH.Cut
