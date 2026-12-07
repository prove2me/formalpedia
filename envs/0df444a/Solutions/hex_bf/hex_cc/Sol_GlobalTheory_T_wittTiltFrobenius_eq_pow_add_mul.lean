-- Prove2me | solution 1 for GlobalTheory.T.wittTiltFrobenius_eq_pow_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:35.095846+00:00
-- url     : https://prove2.me/submissions/09edea81-9a2a-4516-8999-b846ad4d367e

import Mathlib
import Definitions.hex_88.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTiltFrobeniusEqPowAddMul
import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTiltFrobeniusEqPowAddMulStatement
import Theorems.hex_72.hex_ca.Thm_GlobalTheory_FrobCong_sigma_eq_pow_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (w : Wq l a), ∃ x : Wq l a, sigma l a w = w ^ l + (l : Wq l a) * x := by
  first | exact @GlobalTheory.FrobCong.sigma_eq_pow_add | exact GlobalTheory.FrobCong.sigma_eq_pow_add | (intros; apply GlobalTheory.FrobCong.sigma_eq_pow_add <;> assumption)
end _root_.GlobalTheory.T
