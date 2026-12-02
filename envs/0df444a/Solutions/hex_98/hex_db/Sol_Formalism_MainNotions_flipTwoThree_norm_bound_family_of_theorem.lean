-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.norm_bound_family_of_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:16:09.256459+00:00
-- url     : https://prove2.me/submissions/deaa9820-ab74-4f83-b36d-563a3145877d

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_d9.hex_de.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_restriction_dimension_of_division
import Theorems.hex_56.hex_c7.Thm_Formalism_MainNotions_flipTwoThree_restriction_dimension_of_division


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
namespace _root_.Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C : ℝ) (h : product_first_zeroth_parts.ConclusionOnFamily Fm C)
    (hS : SettingEventually Fm) : flipTwoThree.admF6 Fm := by
  obtain ⟨xa, ha⟩ := h
  obtain ⟨xb, hb⟩ := hS
  refine ⟨max xa xb, ?_⟩
  intro x hx hx1 i
  exact flipTwoThree.restriction_dimension_of_division _ (fun u => (ha x (le_trans (le_max_left _ _) hx) i u
    (hb x (le_trans (le_max_right _ _) hx) hx1 i u)).2.2.2.2.2.1)
end _root_.Formalism.MainNotions.flipTwoThree
end Formalism.MainNotions.GlobalTheoryTheory
