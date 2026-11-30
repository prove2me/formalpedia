-- Prove2me | solution 1 for GlobalTheory.T.locally_free_summand_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:28:02.673657+00:00
-- url     : https://prove2.me/submissions/8fba0140-ab32-418c-a961-e30ddc68c29d

import Mathlib
import Definitions.hex_19.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterion
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
import Theorems.hex_e2.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Num_summand_of_locFree_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {V : Type} [AddCommGroup V] [Module Ω V] (U : Submodule Ω V) (N m : ℕ) (L : AddSubgroup V), LocFree R N L → (LocFree R m (L.map U.mkQ.toAddMonoidHom) → Summand L U) ∧ (Summand L U → LocFree R (Module.finrank Ω U) (L.comap U.subtype.toAddMonoidHom) ∧ LocFree R (N - Module.finrank Ω U) (L.map U.mkQ.toAddMonoidHom)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.summand_of_locFree_quot | exact GlobalTheory.CompanionTheory.Ar.Num.summand_of_locFree_quot | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.summand_of_locFree_quot <;> assumption)
end _root_.GlobalTheory.T
