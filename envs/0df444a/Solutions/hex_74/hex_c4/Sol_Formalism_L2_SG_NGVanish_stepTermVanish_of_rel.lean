-- Prove2me | solution 1 for Formalism.L2.SG.NGVanish.stepTermVanish_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:38:59.063934+00:00
-- url     : https://prove2.me/submissions/094df8c6-a54a-42e6-8185-11383ed73ac5

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Theorems.hex_1b.hex_83.Thm_Formalism_L2_SG_NGVanish_stepTermVanish_of_form
import Theorems.hex_42.hex_ae.Thm_Formalism_L2_SG_NGVanish_formNGC_of_rel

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGVanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGVanish
theorem _root_.solution (h : FormRelC) : StepTermVanish :=
  stepTermVanish_of_form (formNGC_of_rel h)
end Formalism.L2.SG.NGVanish
