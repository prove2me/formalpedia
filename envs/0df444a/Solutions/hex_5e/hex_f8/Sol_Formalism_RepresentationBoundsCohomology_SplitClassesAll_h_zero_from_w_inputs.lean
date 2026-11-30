-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.h_zero_from_w_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:53:27.51913+00:00
-- url     : https://prove2.me/submissions/4a899ca2-94c5-4478-aeab-d90ed3dfaf19

import Definitions.hex_a0.hex_e4.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWInputsStatement
import Definitions.hex_62.hex_08.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_HZeroFromWFull
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Definitions.hex_0d.hex_c9.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_Imports
import Definitions.hex_de.hex_9b.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_WFromFirstPredicates
import Theorems.hex_b0.hex_d3.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_h_zero_from_w_full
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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JW Polynomial
open scoped TensorProduct
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : HZeroFromWInputsStatement := by
  intro ℓ _ D w m Uτ hIn
  apply hIn
  intro R r L En M0 h0 W A Y' F FH hA hY1 hY2 ρ Sτ Pp Sp Cm Bm hX hP hS hB hHT h0U hne infm infX X
    hInf hT4 hUn hFl hLES hD hw hm
  subst hD hw hm
  exact h_zero_from_w_full ℓ R r L En M0 h0 W A Y' F FH hA hY1 hY2 ρ Sτ Pp Sp Cm Bm Uτ hX hP hS hB hHT h0U hne infm infX X
    hInf hT4 hUn hFl hLES
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
