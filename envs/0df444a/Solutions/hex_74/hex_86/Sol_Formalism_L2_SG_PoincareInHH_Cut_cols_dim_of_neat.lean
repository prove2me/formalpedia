-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.cols_dim_of_neat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:01:15.70921+00:00
-- url     : https://prove2.me/submissions/d58c1227-cc9c-4034-ba04-54b1ab098ab6

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Theorems.hex_da.hex_ab.Thm_Formalism_L2_SG_ColsDim_columns_dimension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hN : NeatKu X u hK) (hC : ClassFin X u hK) :
    FiniteDimensional ℂ (Cu X u hK) ∧
      Module.finrank ℂ (Cu X u hK) =
        Module.finrank ℂ (X.Vpi u) * Nat.card (Formalism.L2.SG.ColsDim.Classes (iotaF X u) (Ku X u hK)) := by
  exact Formalism.L2.SG.ColsDim.columns_dimension _ _ _ ℂ (X.Vpi u) (iotaI X u) (iotaF X u) (Ku X u hK) (Ku X u hK)
    (psiK X u hK) (piRep X u) le_rfl hN hC inferInstance
end Formalism.L2.SG.PoincareInHH.Cut
