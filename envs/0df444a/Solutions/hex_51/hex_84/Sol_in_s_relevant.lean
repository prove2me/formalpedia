-- Prove2me | solution 1 for in_s_relevant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:20.733977+00:00
-- url     : https://prove2.me/submissions/123df546-9ffc-4f56-aa73-abbdc55c5faa

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Definitions.hex_e9.hex_cc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InSRelevant
import Theorems.hex_de.hex_2c.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_termInSRel_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) : Formalism.L2.SG.FourParts.TermInSRel D u u' :=
  PI.UnitaryGroupMassFormula.InSRelevantW.termInSRel_main D u u'
