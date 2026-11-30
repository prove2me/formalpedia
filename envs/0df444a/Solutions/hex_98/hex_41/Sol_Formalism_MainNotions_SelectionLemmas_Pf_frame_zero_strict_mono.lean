-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.frame_zero_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:16:57.083046+00:00
-- url     : https://prove2.me/submissions/e19303a5-1e6b-4ae2-9bb7-d3b46399674f

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_38.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_zero_le_eFr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (j : ℤ) : X.F.fr (j - 1) 0 < X.F.fr j 0 := by
  have h1 := hX.valid.2.2.2.1 (j - 1)
  rw [sub_add_cancel] at h1
  exact lt_of_le_of_lt (fr_zero_le_eFr hX.valid (j - 1)) h1
end Formalism.MainNotions.SelectionLemmas.Pf
