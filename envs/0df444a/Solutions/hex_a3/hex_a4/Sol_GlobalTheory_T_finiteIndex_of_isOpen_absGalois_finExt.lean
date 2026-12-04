-- Prove2me | solution 1 for GlobalTheory.T.finiteIndex_of_isOpen_absGalois_finExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:18:12.120751+00:00
-- url     : https://prove2.me/submissions/7bc0b7ce-f280-46eb-b592-82a73a93ff03

import Mathlib
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexOfIsOpenAbsGaloisFinExt
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ef.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexOfIsOpenAbsGaloisFinExtStatement
import Theorems.hex_d8.hex_7a.Thm_GlobalTheory_OpenFiniteIndex_finiteIndex_of_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (H : Subgroup ↥(GK K)), IsOpen (H : Set ↥(GK K)) → H.FiniteIndex := by
  first | exact @GlobalTheory.OpenFiniteIndex.finiteIndex_of_isOpen | exact GlobalTheory.OpenFiniteIndex.finiteIndex_of_isOpen | (intros; apply GlobalTheory.OpenFiniteIndex.finiteIndex_of_isOpen <;> assumption)
end _root_.GlobalTheory.T
