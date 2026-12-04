-- Prove2me | solution 1 for P2M_Formalism_L2_SG_NormCut_rightActC__holds_f9982489eba5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:22:58.791762+00:00
-- url     : https://prove2.me/submissions/75fbe642-b8d8-4986-b27c-b6f733aef6ee

import Mathlib
import Definitions.hex_ff.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramCPf
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_d5.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMassC
import Definitions.hex_01.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLFinal
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
import Definitions.hex_f9.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormExpSatHolds
import Theorems.hex_b7.hex_7d.Thm_Formalism_L2_SG_Pf_SatGramActR_right_action_three_families
import Theorems.hex_67.hex_02.Thm_Formalism_L2_SG_Pf_ampRepNC_holds
import Theorems.hex_75.hex_2b.Thm_Formalism_L2_SG_Pf_iotaRepC_holds
import Theorems.hex_62.hex_26.Thm_chi_n_bilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
namespace Formalism.L2.SG.NormCut
theorem _root_.solution : Formalism.L2.SG.Pf.SatGramActR.RightActC' := by
  have hB : Formalism.L2.SG.Pf.SatGramActL.ChiNBiAll := by
    first
    | exact fun D X => chi_n_bilinear X
    | (intro D X; exact chi_n_bilinear X)
  exact Formalism.L2.SG.Pf.SatGramActR.right_action_three_families hB Formalism.L2.SG.Pf.iotaRepC_holds Formalism.L2.SG.Pf.ampRepNC_holds
end Formalism.L2.SG.NormCut
