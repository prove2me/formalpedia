-- Prove2me | solution 1 for GlobalTheory.T.exists_arithFrobenius_embedding_perm_cmConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:45:40.102059+00:00
-- url     : https://prove2.me/submissions/4e0aab55-1334-4757-85a1-fe4fad81d94e

import Mathlib
import Definitions.hex_0b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithFrobeniusEmbeddingPermCmConj
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithFrobeniusEmbeddingPermCmConjStatement
import Theorems.hex_86.hex_73.Thm_GlobalTheory_FrobEmb_exists_frobPerm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization Formalism.L2.Host GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime], ¬ (l : ℤ) ∣ NumberField.discr E → ∃ σ : Equiv.Perm (E →+* PadicAlgCl l), IsFrobPerm σ ∧ ∀ τ, σ (cj τ) = cj (σ τ) := by
  first | exact @GlobalTheory.FrobEmb.exists_frobPerm | exact GlobalTheory.FrobEmb.exists_frobPerm | (intros; apply GlobalTheory.FrobEmb.exists_frobPerm <;> assumption)
end _root_.GlobalTheory.T
