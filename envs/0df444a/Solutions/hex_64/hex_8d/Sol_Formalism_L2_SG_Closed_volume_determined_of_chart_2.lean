-- Prove2me | solution 2 for Formalism.L2.SG.Closed.volume_determined_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:39.935558+00:00
-- url     : https://prove2.me/submissions/520b506b-40de-47d6-9d14-1e7c1cd856fd

import Definitions.hex_97.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolIdxFinP
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Definitions.hex_be.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOne3CHolds
import Definitions.hex_72.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_VolumeDeterminedOfChart
import Theorems.hex_46.hex_c9.Thm_Formalism_L2_SG_LatBAsm_stabilizer_lattice_twisted_prod
import Theorems.hex_84.hex_13.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_covolOne3C_of
import Theorems.hex_bd.hex_f4.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_stabilizerLatticeCoordinates_of
import Theorems.hex_60.hex_6d.Thm_Formalism_L2_SG_Pf_VolPinAsm_dictC_holds
import Theorems.hex_8c.hex_37.Thm_Formalism_L2_SG_Pf_VolPinAsm_volume_generic_odd_of_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution (hC : Formalism.L2.SG.NGCut.StabilizerCovolume.ChartC) : Formalism.L2.SG.VolPin.VolumeOddGeneric :=
  Formalism.L2.SG.Pf.VolPinAsm.volume_generic_odd_of_rep Formalism.L2.SG.Pf.VolPinAsm.dictC_holds
    (Formalism.L2.SG.NGCut.StabilizerCovolume.covolOne3C_of hC (Formalism.L2.SG.NGCut.StabilizerCovolume.stabilizerLatticeCoordinates_of Formalism.L2.SG.LatBAsm.stabilizer_lattice_twisted_prod))
end Formalism.L2.SG.Closed
