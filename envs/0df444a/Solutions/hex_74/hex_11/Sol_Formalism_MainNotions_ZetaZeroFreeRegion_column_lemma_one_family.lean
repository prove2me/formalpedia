-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.column_lemma_one_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:47:25.639817+00:00
-- url     : https://prove2.me/submissions/4c0c2e7c-f583-4023-a55c-968d49f677f6

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_18.hex_97.Thm_Formalism_MainNotions_GlobalTheoryTheory_jntF_one_lt
import Theorems.hex_88.hex_67.Thm_Formalism_MainNotions_GlobalTheoryTheory_jntF_lt
import Theorems.hex_ae.hex_0a.Thm_Formalism_MainNotions_TaylorLogMetric_first_hypothesis_of_lifting
import Theorems.hex_f1.hex_dd.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_first_hypothesis_of_lifting
import Theorems.hex_61.hex_29.Thm_Formalism_MainNotions_flipTwoThree_first_hypothesis_of_lifting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution (Fm : DFamP) (ε0 C₄ C₅ : ℝ)
    (h : ∀ ε h0 h1, UnusedSlot33.ConclusionOnFamily (Fm ε h0 h1) C₄ C₅) : ZetaZeroFreeRegion.FamilyLemmaOneOne Fm ε0 := by
  intro ε h0 h1 _
  refine ⟨max 2 ((Fm ε h0 h1).x1 + 1), Formalism.MainNotions.GlobalTheoryTheory.jntF_one_lt _, ?_⟩
  intro x hx i
  exact ZetaZeroFreeRegion.first_hypothesis_of_lifting _ (h ε h0 h1 x (Formalism.MainNotions.GlobalTheoryTheory.jntF_lt hx) i).1
end _root_.Formalism.MainNotions.ZetaZeroFreeRegion
end Formalism.MainNotions.GlobalTheoryTheory
