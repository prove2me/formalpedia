-- Prove2me | solution 1 for PositivityTheory.Lord.zeta_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:40.757164+00:00
-- url     : https://prove2.me/submissions/98617515-193f-4341-a2ee-f6e9f2e64c75

import Definitions.hex_ae.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_InvGammaRZo
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_SummablePrimesRpow
import Definitions.hex_9e.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaOrd
import Theorems.hex_56.hex_1c.Thm_GroundTheory_Global_differentiableOn_continuedDedekindZeta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Complex NumberField InfinitePlace
open scoped Real
open PositivityTheory PositivityTheory.Lord
open GroundTheory.Global
namespace PositivityTheory.Lord
theorem _root_.solution (K : Type) [Field K] [NumberField K] {x : ℂ} (hx : x ≠ 1) :
    AnalyticAt ℂ (continuedDedekindZeta K) x :=
  (differentiableOn_continuedDedekindZeta K).analyticAt (isOpen_compl_singleton.mem_nhds hx)
end PositivityTheory.Lord
