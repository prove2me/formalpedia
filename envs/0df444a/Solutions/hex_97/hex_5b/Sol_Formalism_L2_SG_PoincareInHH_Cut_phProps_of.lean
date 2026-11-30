-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.phProps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:01:44.16182+00:00
-- url     : https://prove2.me/submissions/58cea0c1-c423-4735-adda-ed61ee7347a2

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Theorems.hex_06.hex_d2.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_right_K
import Theorems.hex_d5.hex_df.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_Rph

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
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hWD : PhWellDef X u hK) (hM : PhMeas X u hK)
    (hI : PhLeftInv X u hK) (hW : WuRph X u) : PhProps X u hK := fun T => ⟨hM T, hI T, fun y κ hκ => ph_right_K X u hK hWD T y κ hκ,
    fun y => ph_Rph X u hK hWD hW T y⟩
end Formalism.L2.SG.PoincareInHH.Cut
