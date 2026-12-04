-- Prove2me | solution 1 for Formalism.MainNotions.Ext.Lw.rank_conditions_of_lowest_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:45:24.049796+00:00
-- url     : https://prove2.me/submissions/72f63eb5-a4d3-477b-b5c8-d4dac89ca415

import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_2c.hex_48.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLz
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Theorems.hex_7c.hex_f6.Thm_Formalism_MainNotions_Ext_Lw_rank_conditions_iff_lowest_space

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), StandardLattice.Mu0Tie (Fm.D x i) u) : RankTiesF Fm :=
  (rank_conditions_iff_lowest_space Fm).2 h
end Formalism.MainNotions.Ext.Lw
