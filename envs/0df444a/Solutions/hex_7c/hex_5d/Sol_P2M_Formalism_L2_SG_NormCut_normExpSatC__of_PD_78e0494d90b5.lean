-- Prove2me | solution 1 for P2M_Formalism_L2_SG_NormCut_normExpSatC__of_PD_78e0494d90b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:35.067269+00:00
-- url     : https://prove2.me/submissions/2adcf838-bb91-4276-a496-14976e9c097d

import Mathlib
import Definitions.hex_ff.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramCPf
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_d5.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMassC
import Definitions.hex_01.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLFinal
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
import Definitions.hex_f9.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormExpSatHolds
import Theorems.hex_69.hex_72.Thm_P2M_Formalism_L2_SG_NormCut_leftActC__of_PD_2011c50205ce
import Theorems.hex_54.hex_9d.Thm_P2M_Formalism_L2_SG_NormCut_rightActC__holds_f9982489eba5
import Theorems.hex_2d.hex_bc.Thm_Formalism_L2_SG_Closed_NeatC_holds
import Theorems.hex_2a.hex_b4.Thm_Formalism_L2_SG_Pf_massAC_holds
import Theorems.hex_05.hex_14.Thm_P2M_Formalism_L2_SG_NormCut_normExpSatC__of_acts_5466801ec18c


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
theorem _root_.solution (hPD : ∀ D : D7, Formalism.L2.SG.Saturated.PDIso D) : NormExpSatC' := by
  have hN : NeatC := Formalism.L2.SG.Closed.NeatC_holds
  exact normExpSatC'_of_acts hN Formalism.L2.SG.Pf.massAC_holds (leftActC'_of_PD hPD) rightActC'_holds
end Formalism.L2.SG.NormCut
