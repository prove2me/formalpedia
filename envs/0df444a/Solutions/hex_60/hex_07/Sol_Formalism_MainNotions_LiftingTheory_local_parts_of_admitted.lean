-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.local_parts_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:04:17.738392+00:00
-- url     : https://prove2.me/submissions/c79432aa-f7c1-400e-91ed-448ad43bdb0c

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_2f.hex_d0.Thm_Formalism_MainNotions_LiftingTheory_opnJumpsQuot_holds
import Theorems.hex_bd.hex_12.Thm_Formalism_MainNotions_LiftingTheory_gamma_equation_clause_of_uniformizer
import Theorems.hex_12.hex_6e.Thm_Formalism_MainNotions_LiftingTheory_lattice_clause_every_situation
import Theorems.hex_6b.hex_93.Thm_Formalism_MainNotions_LiftingTheory_lifting_bracket_units_times_powers
import Theorems.hex_9c.hex_82.Thm_Formalism_MainNotions_LiftingTheory_lifting_exponent_shapes
import Theorems.hex_5d.hex_80.Thm_Formalism_MainNotions_LiftingTheory_truncation_of_uniformizer_clause
import Theorems.hex_f7.hex_d1.Thm_Formalism_MainNotions_LiftingTheory_wach_first_clause_of_admitted
import Theorems.hex_a4.hex_55.Thm_Formalism_MainNotions_LiftingTheory_wach_second_and_result_of_admitted
import Theorems.hex_3f.hex_55.Thm_Formalism_MainNotions_LiftingTheory_wach_statement_of_admitted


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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : admitted D HW F Cm) :
    ConclusionL D HW F ∧ ConclusionW D HW F ∧ WachAnnihilatorAll D HW F ∧ WachExponentRecursionAll D HW F ∧ WachResultConstant D HW F 10 ∧ ConclusionH D HW F ∧ ExistsUnitClasses D HW F ∧ LiftBracketR D HW F ∧
      LiftExponentShapes D HW F 23 32 32 := by
  have a9 : adm9 D HW F := h.2.2.2.2.2.2.2.2.1
  have a22 : adm22 D HW F := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a23 : adm23 D HW F := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := wach_second_and_result_of_admitted D HW F Cm h (opnJumpsQuot_holds D HW F a22 a23)
  exact ⟨lattice_clause_every_situation D HW F, wach_statement_of_admitted D HW F Cm h, wach_first_clause_of_admitted D HW F Cm h, hW.1, hW.2, gamma_equation_clause_of_uniformizer D HW F a9,
    truncation_of_uniformizer_clause D HW F a9, lifting_bracket_units_times_powers D HW F, lifting_exponent_shapes D HW F⟩
end Formalism.MainNotions.LiftingTheory
