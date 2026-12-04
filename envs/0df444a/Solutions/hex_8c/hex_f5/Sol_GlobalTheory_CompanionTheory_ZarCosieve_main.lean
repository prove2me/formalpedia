-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZarCosieve.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:17:20.838279+00:00
-- url     : https://prove2.me/submissions/9c78d763-26ba-4b11-b9c8-6095161582c8

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_89.hex_2e.Thm_GlobalTheory_CompanionTheory_ZarCosieve_locI_fil
import Theorems.hex_59.hex_48.Thm_GlobalTheory_CompanionTheory_ZarCosieve_bij_of_eq
import Theorems.hex_62.hex_a4.Thm_GlobalTheory_CompanionTheory_ZarCosieve_bijSq
import Theorems.hex_07.hex_7e.Thm_GlobalTheory_CompanionTheory_ZarCosieve_bijO
import Theorems.hex_14.hex_6a.Thm_GlobalTheory_CompanionTheory_ZarCosieve_eq_fil
import Theorems.hex_37.hex_21.Thm_GlobalTheory_CompanionTheory_ZarCosieve_eq_o
import Theorems.hex_43.hex_69.Thm_GlobalTheory_CompanionTheory_ZarCosieve_bij_std
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_6f.hex_8a.Thm_CrystallineSemistableComparison_Pb_incl_std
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
open GlobalTheory.CompanionTheory.ZarCosieve
namespace GlobalTheory.CompanionTheory.ZarCosieve
theorem _root_.solution : ∀ {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (hQ : Used Q₀)
    (𝒱 : Set X.Opens) (Q' : ObjectProperty (Thick (nlFun γ p X q κ))) (h : St Q₀ 𝒱 ≤ Q') (h' : Q' ≤ St Q₀ {sSup 𝒱})
    (hc : ∀ T T' : Thick (nlFun γ p X q κ), (T ⟶ T') → Q' T → Q₀ T' → Q' T') (j : ℕ),
    (∀ r r' : ℤ, Function.Bijective (((incl h).sq (incl_fil h r) (incl_fil h r')).pull j)) ∧
    (∀ (r r' : Option ℤ) (c c' : R), Function.Bijective (((incl h).sq (incl_std h r c) (incl_std h r' c')).pull j)) ∧
    Function.Bijective ((incl h).o.pull j) := by
  intro O R _ _ I γ p X q κ Q₀ hQ 𝒱 Q' h h' hc j
  refine ⟨fun r r' => ?_, fun r r' c c' => ?_, ?_⟩
  · exact bij_of_eq _ _ (eq_fil h r r') j (bijSq Q₀ hQ 𝒱 h h' hc _ _ (locI_fil r) (locI_fil r') j)
  · exact bij_std Q₀ hQ 𝒱 h h' hc r r' c c' j
  · exact bij_of_eq _ _ (eq_o h) j (bijO Q₀ hQ 𝒱 h h' hc j)
end GlobalTheory.CompanionTheory.ZarCosieve
