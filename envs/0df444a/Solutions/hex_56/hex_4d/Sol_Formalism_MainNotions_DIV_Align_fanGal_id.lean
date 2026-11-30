-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Align.fanGal_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:55.179968+00:00
-- url     : https://prove2.me/submissions/05504c3e-1bdd-4d8e-8b3b-2e52fcc0dfec

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Theorems.hex_44.hex_4e.Thm_Formalism_MainNotions_DIV_Align_fanAt_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Align
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Align
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (PL : PrinLevF Fm) : FanGal Fm PL := fun _ _ _ => fanAt_id _ _ _
end Formalism.MainNotions.DIV.Align
