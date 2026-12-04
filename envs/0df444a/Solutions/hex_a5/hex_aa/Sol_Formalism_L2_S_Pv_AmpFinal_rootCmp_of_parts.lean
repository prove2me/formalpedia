-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpFinal.rootCmp_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:49.267234+00:00
-- url     : https://prove2.me/submissions/49401c93-0d49-4f37-9d52-40d3c993b28a

import Definitions.hex_0f.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpCell
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_6a.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpFinal
import Theorems.hex_61.hex_a2.Thm_Formalism_L2_S_Pv_AmpCell_cell_representation
import Theorems.hex_22.hex_f9.Thm_Formalism_MainNotions_S_Pv_AmpTrans_amplitude_transport
import Theorems.hex_17.hex_2c.Thm_Formalism_MainNotions_S_Pv_LemmaJ_rootCmp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpFinal
open Formalism.MainNotions.S.Pv.LemmaJ
namespace Formalism.L2.S.Pv.AmpFinal
theorem _root_.solution (hRJ : RootJac) (hRH : RootHaar) (hOQ : OrbQuotEx) (hRA : RelAtPt) : RootCmp :=
  rootCmp_of Formalism.L2.S.Pv.AmpCell.cell_representation Formalism.MainNotions.S.Pv.AmpTrans.amplitude_transport hRJ hRH hOQ hRA
end Formalism.L2.S.Pv.AmpFinal
