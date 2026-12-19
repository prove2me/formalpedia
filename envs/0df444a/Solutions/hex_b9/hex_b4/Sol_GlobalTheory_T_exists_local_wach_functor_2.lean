-- Prove2me | solution 2 for GlobalTheory.T.exists_local_wach_functor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T06:50:58.405945+00:00
-- url     : https://prove2.me/submissions/9695a8b7-b944-4413-a767-c1817ee913b2

import Mathlib
import Definitions.hex_49.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalWachFunctor
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_01.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalWachFunctorStatement
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_e6.hex_7b.Thm_GlobalTheory_HWL_Assembly_exists_wach


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → FaithH AI → WachEx AI → ∃ H : LocHW l P, ∃ F : LocFon l P AI H, Nonempty (LocCmpT l P AI H F) := by
  first | exact @GlobalTheory.HWL.Assembly.exists_wach | exact GlobalTheory.HWL.Assembly.exists_wach | (intros; apply GlobalTheory.HWL.Assembly.exists_wach <;> assumption)
end _root_.GlobalTheory.T
