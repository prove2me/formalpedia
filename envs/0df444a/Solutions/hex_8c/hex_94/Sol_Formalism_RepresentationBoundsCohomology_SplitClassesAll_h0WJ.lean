-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.h0WJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:56.789043+00:00
-- url     : https://prove2.me/submissions/578532f1-e1cb-4d4c-9028-08687248787f

import Definitions.hex_a0.hex_e4.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWInputsStatement
import Definitions.hex_62.hex_08.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_HZeroFromWFull
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Definitions.hex_0d.hex_c9.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_Imports
import Definitions.hex_de.hex_9b.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_WFromFirstPredicates
import Theorems.hex_5e.hex_f8.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_h_zero_from_w_inputs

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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JW Polynomial
open scoped TensorProduct
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : HZeroFromWJumpsStatement := by
  intro ℓ _ D w m J h
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3, -, -, b6, b7, b8, b9, b10⟩ := h_zero_from_w_inputs ℓ D w m (jumpsDualTwist J) a3
  exact ⟨a1, a2, b1, b2, b3, b6, b7, b8, b9, b10⟩
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
