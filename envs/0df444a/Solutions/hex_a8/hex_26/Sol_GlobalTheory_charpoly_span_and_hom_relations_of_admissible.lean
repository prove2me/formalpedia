-- Prove2me | solution 1 for GlobalTheory.charpoly_span_and_hom_relations_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:05:28.757652+00:00
-- url     : https://prove2.me/submissions/ea31f23a-a21b-42eb-9070-f88f5fa3138c

import Mathlib
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Definitions.hex_0f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolySpanAndHomRelationsOfAdmissible
import Theorems.hex_a4.hex_a1.Thm_Formalism_MainNotions_LargeLevelLemmas_eigenspace_lemma_clause
import Theorems.hex_68.hex_7d.Thm_Formalism_MainNotions_LargeLevelLemmas_relation_lemma_clause
import Theorems.hex_c7.hex_40.Thm_Formalism_MainNotions_LargeLevelLemmas_span_lemma_clause


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i), TruncatedSeriesCountingIdentities.admG1 i r → LargeLevelLemmas.CharpolyCoeffsLemmaFamily i r ∧ LargeLevelLemmas.SpanQuotientLemma i r ρ π ∧ LargeLevelLemmas.HomRelationsLemmaAllChoices i r ρ π :=
  fun _ i r ρ π h => ⟨LargeLevelLemmas.span_lemma_clause i r h, LargeLevelLemmas.eigenspace_lemma_clause i r ρ π, LargeLevelLemmas.relation_lemma_clause i r ρ π⟩
end GlobalTheory
