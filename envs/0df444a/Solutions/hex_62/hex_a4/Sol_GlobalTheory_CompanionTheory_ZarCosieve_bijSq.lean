-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZarCosieve.bijSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:22:47.299686+00:00
-- url     : https://prove2.me/submissions/7141f8d8-0bf1-4b1a-be96-172e9cb4b019

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_43.hex_e1.Thm_GlobalTheory_CompanionTheory_ZarCosieve_zarCov
import Theorems.hex_2e.hex_6c.Thm_GlobalTheory_CompanionTheory_ZarCosieve_bij_restrict
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZarCosieve
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q' : ObjectProperty (Thick (nlFun γ p X q κ))}
namespace GlobalTheory.CompanionTheory.ZarCosieve
theorem _root_.solution (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (hQ : Used Q₀) (𝒱 : Set X.Opens) (h : St Q₀ 𝒱 ≤ Q')
    (h' : Q' ≤ St Q₀ {sSup 𝒱}) (hc : ∀ T T' : Thick (nlFun γ p X q κ), (T ⟶ T') → Q' T → Q₀ T' → Q' T')
    (a b : IdF (sP Q').A) (ha : LocI a) (hb : LocI b) (j : ℕ) :
    Function.Bijective ((CH.Mor.restrict (sq a b) (ObjectProperty.ιOfLE h)).pull j) :=
  bij_restrict h _ (zarCov Q₀ hQ 𝒱 h' hc _ fun T _ f hf hq => ⟨locSq a b ha hb T f hf hq⟩) j
end GlobalTheory.CompanionTheory.ZarCosieve
