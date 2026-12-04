-- Prove2me | solution 1 for GlobalTheory.T.cohomology_vanishing_short_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:33:04.425535+00:00
-- url     : https://prove2.me/submissions/88358cef-dd72-4c75-b756-501a7fb8d287

import Mathlib
import Definitions.hex_d3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingShortExact
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_5b.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingShortExactStatement
import Theorems.hex_53.hex_b4.Thm_GlobalTheory_CompanionTheory_Cohomology_subsingleton_H_of_ses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} (α : F₁ ⟶ F₂)
    (β : F₂ ⟶ F₃), (∀ T, Function.Injective (α.app T).hom) → (∀ T, Function.Exact (α.app T).hom (β.app T).hom) →
    (∀ T, Function.Surjective (β.app T).hom) → (∀ n, Subsingleton (CH.H F₂ n)) → (∀ n, Subsingleton (CH.H F₃ n)) →
    ∀ n, Subsingleton (CH.H F₁ n) := by
  first | exact @GlobalTheory.CompanionTheory.Cohomology.subsingleton_H_of_ses | exact GlobalTheory.CompanionTheory.Cohomology.subsingleton_H_of_ses | (intros; apply GlobalTheory.CompanionTheory.Cohomology.subsingleton_H_of_ses <;> assumption)
end _root_.GlobalTheory.T
