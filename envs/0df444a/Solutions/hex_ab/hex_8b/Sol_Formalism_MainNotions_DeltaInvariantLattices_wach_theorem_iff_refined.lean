-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.wach_theorem_iff_refined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:32.31376+00:00
-- url     : https://prove2.me/submissions/ac054873-abc2-41dd-b7cf-5fba7fe22b20

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Theorems.hex_04.hex_e3.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_first_iff_free_monoidal
import Theorems.hex_86.hex_00.Thm_Formalism_MainNotions_DeltaInvariantLattices_product_first_zeroth_parts_iff_wach_and_twist
import Theorems.hex_78.hex_7b.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_theorem_iff_properties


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (C : CmpOf D.loc D.locA HW F) :
    thm1 D HW F C ↔ (WachLatticeFreeGlobal D HW F ∧ WachLatticeMonoidalGlobal D HW F) ∧ P2 D HW F ∧ P3 D HW F C ∧ P4 D HW F C ∧
      P5 D HW F ∧ P6 D HW F ∧ P7 D HW F ∧ P8 D HW F ∧ P9 D HW F ∧ (WachCharacterisation D HW F ∧ WachTwistLocalTheory D HW F) := by
  rw [wach_theorem_iff_properties, wach_first_iff_free_monoidal, product_first_zeroth_parts_iff_wach_and_twist]
end Formalism.MainNotions.DeltaInvariantLattices
