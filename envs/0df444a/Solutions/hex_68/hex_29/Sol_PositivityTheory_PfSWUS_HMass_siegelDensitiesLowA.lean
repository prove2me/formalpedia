-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HMass.siegelDensitiesLowA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:25.284984+00:00
-- url     : https://prove2.me/submissions/bd73e1c9-7304-4c9b-b482-e95003fe0963

import Definitions.hex_3c.hex_0a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_ChapterA
import Definitions.hex_d4.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchTop
import Definitions.hex_44.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_ChapterTop
import Theorems.hex_e9.hex_7d.Thm_PositivityTheory_PfSWUS_HMass_siegelDensitiesLowA_of_sch
import Theorems.hex_2b.hex_ca.Thm_PositivityTheory_PfSWUS_SchInf_schwartzDensInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.PfSWUS.HMass
theorem _root_.solution : PositivityTheory.PfSWUS.HMass.SiegelDensitiesLowA :=
  PositivityTheory.PfSWUS.HMass.siegelDensitiesLowA_of_sch PositivityTheory.PfSWUS.SchInf.schwartzDensInf
end PositivityTheory.PfSWUS.HMass
