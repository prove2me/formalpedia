-- Prove2me | solution 1 for GlobalTheory.T.algClosure_tensor_bcris_to_bdR_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:54.768989+00:00
-- url     : https://prove2.me/submissions/7b26b169-c32a-4924-aa8a-66ff6fbad119

import Mathlib
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjective
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_13.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjectiveStatement
import Theorems.hex_e1.hex_f0.Thm_GlobalTheory_MemLoc_TensorInj_tensorInj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (c : Core l), c.TensorInj := by
  first | exact @GlobalTheory.MemLoc.TensorInj.tensorInj | exact GlobalTheory.MemLoc.TensorInj.tensorInj | (intros; apply GlobalTheory.MemLoc.TensorInj.tensorInj <;> assumption)
end _root_.GlobalTheory.T
