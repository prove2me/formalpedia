-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.LiftMassC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:16:09.728999+00:00
-- url     : https://prove2.me/submissions/042388be-7a52-4af6-926a-3151d9825714

import Mathlib
import Definitions.hex_d6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LiftMassCOf
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_92.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LiftMassCHolds
import Theorems.hex_42.hex_b3.Thm_Formalism_L2_SG_Closed_NeatKu_holds
import Theorems.hex_14.hex_db.Thm_Formalism_L2_SG_Pf_FibreCounting_liftMassC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {D : D7} (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) :
    Formalism.L2.SG.Pf.RowForm.LiftMassC X Y u u' :=
  liftMassC_of (Formalism.L2.SG.Closed.NeatKu_holds X u' Y.hK)
end Formalism.L2.SG.Pf.FibreCounting
