-- Prove2me | solution 1 for Formalism.MainNotions.Ext.Lw.splitsF_g_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:44:44.388171+00:00
-- url     : https://prove2.me/submissions/a09b794d-f716-4008-9f05-7eb690dd86d6

import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_2c.hex_48.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLz
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Theorems.hex_ed.hex_df.Thm_Formalism_MainNotions_J_splitsF_g


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.Ext.Lw
theorem _root_.solution (D : D7) : ∀ j, StandardLattice.SplitsF D (D.host.g j) := fun j => J.splitsF_g D j
end Formalism.MainNotions.Ext.Lw
