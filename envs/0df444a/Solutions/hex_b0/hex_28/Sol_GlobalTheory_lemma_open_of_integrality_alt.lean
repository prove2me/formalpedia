-- Prove2me | solution 1 for GlobalTheory.lemma_open_of_integrality_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:36:49.418491+00:00
-- url     : https://prove2.me/submissions/ebb7a8e1-d6da-4a02-8cdf-ab6c27c952e5

import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaOpenOfIntegrality
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_58.hex_ba.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TypePrimeLemmasTheorem
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_1f.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GaloisConditionFourOf
import Definitions.hex_20.hex_45.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LemmaOpenOfIntegrality
import Theorems.hex_a4.hex_a1.Thm_Formalism_MainNotions_LargeLevelLemmas_eigenspace_lemma_clause
import Theorems.hex_68.hex_7d.Thm_Formalism_MainNotions_LargeLevelLemmas_relation_lemma_clause
import Theorems.hex_c7.hex_40.Thm_Formalism_MainNotions_LargeLevelLemmas_span_lemma_clause
import Theorems.hex_04.hex_b7.Thm_Formalism_MainNotions_N_galois_condition_one_of_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (D : D7) (h41 : _root_.Formalism.MainNotions.SumRepresentations.provisionFortyOne D) : TypePrimeCongruences.CongruenceModules.SupplierRemainingLemmas D :=
  fun i _ _ _ r ρ hr =>
    ⟨LargeLevelLemmas.span_lemma_clause i r (_root_.Formalism.MainNotions.N.galois_condition_one_of_alt D i r h41 hr),
      fun π _ _ => ⟨LargeLevelLemmas.eigenspace_lemma_clause i r ρ π, LargeLevelLemmas.relation_lemma_clause i r ρ π⟩⟩
end GlobalTheory
