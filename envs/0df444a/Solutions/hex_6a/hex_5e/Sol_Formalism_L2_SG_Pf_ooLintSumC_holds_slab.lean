-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ooLintSumC_holds_slab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:20:14.284216+00:00
-- url     : https://prove2.me/submissions/5ae6c94b-7877-429e-b223-774b3d914314

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_dd.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfAll
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Definitions.hex_55.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabFinal
import Theorems.hex_f2.hex_35.Thm_Formalism_L2_SG_Pf_neatKu_full
import Theorems.hex_01.hex_50.Thm_Formalism_L2_SG_Pf_rInvC_holds
import Theorems.hex_0c.hex_e6.Thm_Formalism_L2_SG_Pf_RegroupPf_slabCoverC_holds
import Theorems.hex_b8.hex_f3.Thm_Formalism_L2_SG_Pf_ooLintSumC_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Slab
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hMaj : MajPtC) (hCnt : CountC) : OOLintSumC :=
  ooLintSumC_of_parts Formalism.L2.SG.Pf.RegroupPf.slabCoverC_holds hMaj rInvC_holds hCnt neatKu_full
end Formalism.L2.SG.Pf
