-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.product_first_zeroth_parts_iff_wach_and_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:29:01.375567+00:00
-- url     : https://prove2.me/submissions/5402e163-39a5-4eb0-9d33-293bb3ab8577

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) :
    product_first_zeroth_parts D HW F ↔ WachCharacterisation D HW F ∧ WachTwistLocalTheory D HW F := by
  constructor
  · intro h
    exact ⟨fun l _ K s LL g => (h l K s LL g).1, fun l _ K s LL g => (h l K s LL g).2⟩
  · rintro ⟨a, b⟩ l _ K s LL g
    exact ⟨a l K s LL g, b l K s LL g⟩
end Formalism.MainNotions.DeltaInvariantLattices
