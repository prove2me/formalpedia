-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.mem_W_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:28:20.760388+00:00
-- url     : https://prove2.me/submissions/640b136d-acae-42df-956c-e46e3971539f

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Theorems.hex_47.hex_e6.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_W_even
import Theorems.hex_0e.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_vec
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_2c.hex_86.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_w


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (j : ℤ) (l : Fin (segN X.F j)) (hl : l.val < r) :
    (segLL X.F j).vec l = true := by
  have hW : X.F.IsW j (segE X.F j l) := (TE.dict_w hX.valid l).mpr hl
  rw [comb_vec]
  exact comb_W_even X.F j hX.valid _ (segE_mem X.F j l) hW
end Formalism.MainNotions.SelectionLemmas.Pf
