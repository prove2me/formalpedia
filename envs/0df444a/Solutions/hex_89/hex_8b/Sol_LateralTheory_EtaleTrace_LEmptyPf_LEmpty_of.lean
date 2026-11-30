-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LEmptyPf.LEmpty_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:40.859853+00:00
-- url     : https://prove2.me/submissions/ee5c0620-ea4b-49ef-af56-d5a1ca6ce4de

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_fa.hex_ac.Def_Development_EtaleCohomology_EtaleTrace_LEmptyPf
import Theorems.hex_09.hex_99.Thm_LateralTheory_EtaleTrace_LEmptyPf_sec_subsingleton
import Theorems.hex_aa.hex_f6.Thm_LateralTheory_EtaleTrace_LEmptyPf_pos_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LEmptyPf
namespace LateralTheory.EtaleTrace.LEmptyPf
theorem _root_.solution : LateralTheory.EtaleTrace.LPdCut.LEmpty := by
  intro a5 a9 R _ X hX F n
  refine ⟨fun a b => ?_⟩
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact ((a9 R F).1 _ n h).elim a b
  · obtain ⟨e, -⟩ := (a9 R F).2
    have := sec_subsingleton X F
    exact (e X).symm.injective (Subsingleton.elim _ _)
  · rw [pos_zero a5 X F n h a, pos_zero a5 X F n h b]
end LateralTheory.EtaleTrace.LEmptyPf
