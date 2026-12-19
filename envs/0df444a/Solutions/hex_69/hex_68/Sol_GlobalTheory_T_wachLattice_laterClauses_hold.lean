-- Prove2me | solution 1 for GlobalTheory.T.wachLattice_laterClauses_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:05:10.745323+00:00
-- url     : https://prove2.me/submissions/a32fe3b2-4b77-4fe0-b586-f02e156ee5bc

import Mathlib
import Definitions.hex_37.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHold
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_c8.hex_3d.Thm_GlobalTheory_NL_wach_used_clauses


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
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), DeltaInvariantNormBound D HW F Cm := by
  first | exact @GlobalTheory.NL.wach_used_clauses | exact GlobalTheory.NL.wach_used_clauses | (intros; apply GlobalTheory.NL.wach_used_clauses <;> assumption)
end _root_.GlobalTheory.T
