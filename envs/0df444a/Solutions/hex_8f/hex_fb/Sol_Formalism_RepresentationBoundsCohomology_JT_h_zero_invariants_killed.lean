-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.h_zero_invariants_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:46.802048+00:00
-- url     : https://prove2.me/submissions/1cbbf879-7ca6-4909-8201-815579a9b01f

import Definitions.hex_59.hex_c6.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_WachTwistTheoremFromTorsionBound
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Definitions.hex_62.hex_94.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroSplitAllPlaces
import Definitions.hex_56.hex_9a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocBK
import Definitions.hex_57.hex_6c.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_HZeroInvariantsKilled
import Theorems.hex_02.hex_c5.Thm_Formalism_RepresentationBoundsCohomology_JT_transport
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : HZeroInvariantsKilled := by
  intro ℓ _ O _ G _ A _ _ ρA Dw Dat b w m U hsurj h z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨x, rfl⟩ := hsurj z hz
  rw [← transport (ℓ := ℓ) O b, h0 ℓ w m h1 h2 h3 U h4 h5 Dat h6 h7 h8 h9 h10 x, map_zero]
end Formalism.RepresentationBoundsCohomology.JT
