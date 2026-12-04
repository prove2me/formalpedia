-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.cell_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:55:18.533308+00:00
-- url     : https://prove2.me/submissions/05edf25f-5ba3-4a98-8071-a5147d4a8b16

import Definitions.hex_3f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_GrowthSide
import Definitions.hex_48.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_CellConvergence
import Theorems.hex_2a.hex_7c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_cell_convergence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution : Formalism.MainNotions.S.Pv.AmpDD.CellConv :=
  Formalism.MainNotions.S.Pv.AmpDDPf.CC.cell_convergence
end Formalism.MainNotions.S.Pv.AmpDDPf
