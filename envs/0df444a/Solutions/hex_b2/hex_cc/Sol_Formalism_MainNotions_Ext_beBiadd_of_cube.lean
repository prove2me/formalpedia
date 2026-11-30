-- Prove2me | solution 1 for Formalism.MainNotions.Ext.beBiadd_of_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:44.140316+00:00
-- url     : https://prove2.me/submissions/8ac3254e-a94f-4c1a-8e4a-6bfa3cbc62a7

import Definitions.hex_3b.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ModelShortOf
import Definitions.hex_71.hex_36.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BiaddOfCube
import Definitions.hex_9b.hex_da.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AddIntG
import Mathlib
import Definitions.hex_93.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FunctionalEquationSeries_CoeffZLMono
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Theorems.hex_8b.hex_ce.Thm_Formalism_MainNotions_Ext_biaddOfCube_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.GL3Theta.cube D) : Formalism.MainNotions.GL3Theta.beBiadd D := by
  intro p _ cc δ g hA
  exact biaddOfCube_holds p g hA.2.2.2.2 (h p cc δ g hA)
end Formalism.MainNotions.Ext
