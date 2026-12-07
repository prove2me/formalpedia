-- Prove2me | solution 1 for GlobalTheory.T.monodromy_irreducible_elementary_weightModification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:35:52.831108+00:00
-- url     : https://prove2.me/submissions/b4e2ec98-e4a2-4823-82b9-af0a48eb9c87

import Mathlib
import Definitions.hex_c5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyIrreducibleElementaryWeightModification
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_26.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyIrreducibleElementaryWeightModificationStatement
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_PMon_modStep_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ModStep := by
  first | exact @GlobalTheory.PMon.modStep_holds | exact GlobalTheory.PMon.modStep_holds | (intros; apply GlobalTheory.PMon.modStep_holds <;> assumption)
end _root_.GlobalTheory.T
