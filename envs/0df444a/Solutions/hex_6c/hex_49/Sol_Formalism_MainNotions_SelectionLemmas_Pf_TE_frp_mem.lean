-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.frp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:42:36.995045+00:00
-- url     : https://prove2.me/submissions/a7c9709b-2eeb-401c-b355-bde16e029187

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Mathlib
import Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
import Theorems.hex_33.hex_79.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_fr_le
import Theorems.hex_d1.hex_36.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_fr_prev_lt
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hV : F.Valid L₁ N₁) (j : ℤ) (i' : ℕ) (h : i' < r) : F.fr (j - 1) i' ∈ F.letters j := by
  obtain ⟨_, _, _, _, hTT, _⟩ := id hV
  unfold Frames.letters
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨fr_le hV (j - 1) 0 i' (by omega) h, ?_⟩, (hTT (j - 1) i' h).1⟩
  have h1 := fr_le hV (j - 1) i' (r - 1) (by omega) (by omega)
  have h2 := fr_prev_lt hV j
  have h3 := fr_le hV j 0 (r - 1) (by omega) (by omega)
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf.TE
