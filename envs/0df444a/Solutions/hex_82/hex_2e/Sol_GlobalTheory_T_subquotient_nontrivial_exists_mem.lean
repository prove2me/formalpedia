-- Prove2me | solution 1 for GlobalTheory.T.subquotient_nontrivial_exists_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:06:25.094643+00:00
-- url     : https://prove2.me/submissions/74524aea-60c4-470b-ad91-95e0e66c90fd

import Mathlib
import Definitions.hex_f7.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientNontrivialExistsMem
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_10.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientNontrivialExistsMemStatement
import Theorems.hex_1f.hex_80.Thm_GlobalTheory_CompanionTheory_SubQuotNe_exists_mem_not_mem_of_subQuot_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M W X : Type} [Group M] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ M W) (σ : Representation ℂ M X) (S T : Subrepresentation ρ), Nonempty ((subQuot S T).Equiv σ) → Nontrivial X → ∃ s ∈ S.toSubmodule, s ∉ T.toSubmodule := by
  first | exact @GlobalTheory.CompanionTheory.SubQuotNe.exists_mem_not_mem_of_subQuot_equiv | exact GlobalTheory.CompanionTheory.SubQuotNe.exists_mem_not_mem_of_subQuot_equiv | (intros; apply GlobalTheory.CompanionTheory.SubQuotNe.exists_mem_not_mem_of_subQuot_equiv <;> assumption)
end _root_.GlobalTheory.T
