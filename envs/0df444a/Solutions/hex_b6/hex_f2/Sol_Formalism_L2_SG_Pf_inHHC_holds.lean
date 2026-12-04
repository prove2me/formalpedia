-- Prove2me | solution 1 for Formalism.L2.SG.Pf.inHHC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:02:51.813161+00:00
-- url     : https://prove2.me/submissions/33901bf1-d9ac-4f42-ac4a-a6e1e6cd3294

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_bc.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHClosed
import Theorems.hex_5c.hex_cd.Thm_P2M_Formalism_L2_SG_Pf_inHHC_holds_of___07075f6f1b52
import Theorems.hex_70.hex_5a.Thm_Formalism_L2_SG_Pf_Level_psiProd_holds
import Theorems.hex_c8.hex_fb.Thm_Formalism_L2_SG_Pf_Level_ratLevi_holds
import Theorems.hex_3c.hex_f5.Thm_Formalism_L2_SG_Pf_ksetSplit_holds
import Theorems.hex_60.hex_ad.Thm_Formalism_L2_SG_Pf_psiProd_holds
import Theorems.hex_2e.hex_2b.Thm_Formalism_L2_SG_Pf_ratLevi_holds
import Theorems.hex_e0.hex_d9.Thm_Formalism_L2_SG_Pf_unipotent_in_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.Full.InHHC :=
  inHHC_holds_of'' (fun _ X u => ksetSplit_holds X u) (fun _ X u => unipotent_in_level X u)
    (fun _ X u => ratLevi_holds X u) (fun _ X u => psiProd_holds X u)
end Formalism.L2.SG.Pf
