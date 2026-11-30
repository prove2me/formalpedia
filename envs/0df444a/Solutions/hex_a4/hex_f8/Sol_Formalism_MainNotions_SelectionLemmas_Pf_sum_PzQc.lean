-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_PzQc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:18:55.595349+00:00
-- url     : https://prove2.me/submissions/97fa3670-0662-41c8-a040-b967147b3f51

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_aa.hex_ef.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ
import Theorems.hex_98.hex_41.Thm_Formalism_MainNotions_SelectionLemmas_Pf_frame_zero_strict_mono
import Theorems.hex_77.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_eFr_strictMono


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
theorem _root_.solution (hX : X.Hyp p K) (j v : ℤ) (hv : v ≤ X.F.fr j (r - 1)) :
    X.Pz p K j v * X.Qc p K j = p ^ (X.F.dist (j + 1) v + X.Rj p K (j + 1)) := by
  have h := Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ hX j
  have h0 := frame_zero_strict_mono hX j
  have hm : X.F.fr j (r - 1) < X.F.fr (j + 1) (r - 1) := eFr_strictMono hX.valid (by omega : j < j + 1)
  unfold Dat.Pz Dat.Qc
  rw [← pow_add]
  congr 1
  unfold Frames.dist
  omega
end Formalism.MainNotions.SelectionLemmas.Pf
