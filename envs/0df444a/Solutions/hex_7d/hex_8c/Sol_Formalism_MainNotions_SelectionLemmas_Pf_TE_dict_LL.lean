-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.dict_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:42:14.413375+00:00
-- url     : https://prove2.me/submissions/7f914c02-1939-421d-8e84-6d7ec0cd4ce9

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Mathlib
import Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
import Theorems.hex_19.hex_3d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_early
import Theorems.hex_2c.hex_86.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_w
import Theorems.hex_7c.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_mem_LLset_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Dict
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
private theorem segE_mem_lemma_6 (J : ℤ) (i : Fin (segN F J)) : segE F J i ∈ F.letters J :=
  ((F.letters J).orderIsoOfFin rfl i).2
end Dict
end Formalism.MainNotions.SelectionLemmas.Pf.TE
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hV : F.Valid L₁ N₁) (i : Fin (segN F j)) :
    segE F j i ∈ F.LLset j ↔ r ≤ i.val ∧ i.val < segN F j - r := by
  rw [mem_LLset_iff hV, dict_w hV, dict_early hV]
  have hm := segE_mem_lemma_6 j i
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨not_lt.mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hm, not_lt.mpr h1, h2⟩
end Formalism.MainNotions.SelectionLemmas.Pf.TE
