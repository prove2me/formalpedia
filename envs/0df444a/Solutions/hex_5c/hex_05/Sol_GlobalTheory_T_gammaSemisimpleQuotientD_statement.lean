-- Prove2me | solution 1 for GlobalTheory.T.gammaSemisimpleQuotientD_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:07:18.391346+00:00
-- url     : https://prove2.me/submissions/2a036445-783f-4141-b7dd-7b07a38ab660

import Mathlib
import Definitions.hex_54.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleConsequencesPoleQuotient
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleConsequencesPoleQuotientStatement
import Theorems.hex_c2.hex_b0.Thm_GlobalTheory_NL_WachModulePoleQuotient_wachModule_consequences_poleQuotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), gammaSemisimpleQuotientGlobal D HW F := by
  first | exact @GlobalTheory.NL.WachModulePoleQuotient.wachModule_consequences_poleQuotient | exact GlobalTheory.NL.WachModulePoleQuotient.wachModule_consequences_poleQuotient | (intros; apply GlobalTheory.NL.WachModulePoleQuotient.wachModule_consequences_poleQuotient <;> assumption)
end _root_.GlobalTheory.T
