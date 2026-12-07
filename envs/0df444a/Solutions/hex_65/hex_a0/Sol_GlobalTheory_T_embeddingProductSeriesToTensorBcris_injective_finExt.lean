-- Prove2me | solution 1 for GlobalTheory.T.embeddingProductSeriesToTensorBcris_injective_finExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:12:11.885132+00:00
-- url     : https://prove2.me/submissions/388b2251-a3bd-48f3-84e3-d1ec1fb408c9

import Mathlib
import Definitions.hex_bd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingProductSeriesToTensorBcrisInjectiveFinE
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_ac.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingProductSeriesToTensorBcrisInjectiveFinEStatement
import Theorems.hex_6a.hex_49.Thm_GlobalTheory_BKReal_IBInj_iB_injective_finExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (LL : FinExt l) (t : Wq l a →ₐ[ℤ_[l]] ↥(OL LL)) (ϖ : PiSys l e), Function.Injective (ϖ.iB t ↥LL.1) := by
  first | exact @GlobalTheory.BKReal.IBInj.iB_injective_finExt | exact GlobalTheory.BKReal.IBInj.iB_injective_finExt | (intros; apply GlobalTheory.BKReal.IBInj.iB_injective_finExt <;> assumption)
end _root_.GlobalTheory.T
