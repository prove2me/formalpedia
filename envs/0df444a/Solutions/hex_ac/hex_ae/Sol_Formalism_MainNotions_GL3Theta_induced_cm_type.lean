-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.induced_cm_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:01:00.515685+00:00
-- url     : https://prove2.me/submissions/d6445b60-3acc-42ce-952b-ee8746975133

import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_ca.hex_ed.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_InducedCmType
import Theorems.hex_32.hex_23.Thm_Formalism_MainNotions_UnusedSlot33_second_proposition_every_localisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3Theta
theorem _root_.solution (D : D7) : InducedCMType D := by
  intro τ a

  have hmem : embT D τ ∈ Formalism.MainNotions.GlobalTheoryTheory.PhiEmb D := ⟨((D.eTau τ : D.R.Psi) : D.R.GG), (D.eTau τ).2, rfl⟩
  exact (Formalism.MainNotions.UnusedSlot33.second_proposition_every_localisation D).2.1 _ hmem _ a.2
end Formalism.MainNotions.GL3Theta
