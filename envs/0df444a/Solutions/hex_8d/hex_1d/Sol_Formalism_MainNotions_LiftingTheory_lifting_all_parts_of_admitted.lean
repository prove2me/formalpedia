-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifting_all_parts_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:04:16.612336+00:00
-- url     : https://prove2.me/submissions/04d1be4d-bcb6-4534-a84f-e7f21e61cd97

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_a4.hex_8b.Thm_Formalism_MainNotions_LiftingTheory_lifting_case_B_of_hypotheses
import Theorems.hex_ce.hex_5d.Thm_Formalism_MainNotions_LiftingTheory_lifting_case_A_of_admitted
import Theorems.hex_6b.hex_93.Thm_Formalism_MainNotions_LiftingTheory_lifting_bracket_units_times_powers
import Theorems.hex_77.hex_ff.Thm_Formalism_MainNotions_LiftingTheory_lifting_descent_to_subfields
import Theorems.hex_9c.hex_82.Thm_Formalism_MainNotions_LiftingTheory_lifting_exponent_shapes
import Theorems.hex_83.hex_c1.Thm_Formalism_MainNotions_LiftingTheory_wach_statement_case_A
import Theorems.hex_84.hex_7f.Thm_Formalism_MainNotions_LiftingTheory_wach_statement_case_B


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : admitted D HW F Cm) : LiftTheoremAllCases D HW F 23 32 32 := by
  obtain ⟨a1, a2, -, -, a5, a6, -, -, a9, -, a11, -, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    a23⟩ := h
  have hB : LiftTheoremCaseB D HW F := lifting_case_B_of_hypotheses D HW F a1 a2 a5 a6 a11 a13 a14 a15 a17 a21 a22 a23
    (wach_statement_case_B D HW F a2 a16)
  have hA : LiftTheoremCaseA D HW F := lifting_case_A_of_admitted D HW F a2 a5 a6 a9 a13 a14 a15 a18 a19 a21 a22 a23
    (wach_statement_case_A D HW F a9 a16)
  exact ⟨hA, hB, lifting_bracket_units_times_powers D HW F, lifting_exponent_shapes D HW F, lifting_descent_to_subfields D HW F hA hB a20⟩
end Formalism.MainNotions.LiftingTheory
