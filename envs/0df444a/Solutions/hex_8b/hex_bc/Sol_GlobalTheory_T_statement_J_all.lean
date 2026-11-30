-- Prove2me | solution 1 for GlobalTheory.T.statement_J_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:08:27.167541+00:00
-- url     : https://prove2.me/submissions/b71bda31-904d-4479-b5ac-e3a7485fa113

import Mathlib
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAllStatement
import Theorems.hex_bb.hex_26.Thm_GlobalTheory_JumpStatement_holds_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, AdmissibleParameterJ.JumpBoundClosedForm D := by
  first | exact @GlobalTheory.JumpStatement.holds_all | exact GlobalTheory.JumpStatement.holds_all | (intros; apply GlobalTheory.JumpStatement.holds_all <;> assumption)
end _root_.GlobalTheory.T
