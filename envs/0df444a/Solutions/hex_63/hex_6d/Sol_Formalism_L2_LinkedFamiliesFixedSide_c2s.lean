-- Prove2me | solution 1 for Formalism.L2.LinkedFamiliesFixedSide.c2s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:54.964904+00:00
-- url     : https://prove2.me/submissions/ec20f7cf-846e-403a-9057-90edf06c555b

import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
import Theorems.hex_ea.hex_ee.Thm_Formalism_L2_LinkedFamiliesFixedSide_c2sk
import Theorems.hex_77.hex_2a.Thm_Formalism_L2_LinkedFamiliesAligned_c2s
import Theorems.hex_83.hex_ef.Thm_Formalism_L2_LinkedFamiliesKernelFrame_c2s
import Theorems.hex_42.hex_54.Thm_Formalism_L2_LinkedFamiliesOneLevel_c2s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2
namespace Formalism.L2
namespace LinkedFamiliesFixedSide
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : LinkedFamiliesFixedSide Fm) : LinkedFamiliesLevelClass Fm := (LinkedFamiliesFixedSide.c2sk h).c2s
end LinkedFamiliesFixedSide
end Formalism.L2
