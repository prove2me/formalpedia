-- Prove2me | solution 1 for Formalism.MainNotions.Ext.transInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:20.58035+00:00
-- url     : https://prove2.me/submissions/8ef3eac2-5f89-447d-9131-50e0b8cf230b

import Definitions.hex_6f.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IdealLattice
import Definitions.hex_a9.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SigmaStarUniq
import Definitions.hex_de.hex_42.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LemmaTwoThreeOfSiegelBound
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_cc.hex_57.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TransInvOf
import Theorems.hex_81.hex_6b.Thm_Formalism_MainNotions_Ext_lamOf_lat
import Theorems.hex_18.hex_f3.Thm_Formalism_MainNotions_Ext_delta_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.Ext
theorem _root_.solution (HI : IdealLattice) (HD : DiscrNe) (HS : SigmaStarEx) (HT : TransInvLat) (D : D7) : StandardLatticesGL3.transInv D := by
  intro cc δ hC x ω m hm hx hω
  obtain ⟨⟨hc, -⟩, hd12⟩ := hC
  have hδ : δ ≠ 0 := delta_ne HI HD D cc hc δ hd12
  obtain ⟨w₁, w₂, hw, hL⟩ := lamOf_lat HI D cc hc δ hδ
  rw [hL] at hx hω ⊢
  have hspec := Classical.epsilon_spec (HS w₁ w₂ hw)
  exact HT w₁ w₂ hw _ hspec.2.2.2 x ω m hm hx hω
end Formalism.MainNotions.Ext
