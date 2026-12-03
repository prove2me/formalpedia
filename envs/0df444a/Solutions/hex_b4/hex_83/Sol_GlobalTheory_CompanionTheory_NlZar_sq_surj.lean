-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.sq_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:57:10.690262+00:00
-- url     : https://prove2.me/submissions/a1c0af02-92d9-4443-b865-cd2472f67d5b

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
universe w v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution (a b : IdF A) {T' L : C} (l : T' ⟶ L) (d : A.obj T')
    (h : ∀ y ∈ a.S L, ∃ (n : ℕ), ∃ x ∈ a.S T', (A.map l).hom (d ^ n) * y = (A.map l).hom x)
    (y : (sq a b).obj L) : ∃ (n : ℕ) (x : (sq a b).obj T'),
      (sqAct a b).ρ _ ((A.map l).hom (d ^ n)) y = ((sq a b).map l).hom x := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
  obtain ⟨n, x, hx, e⟩ := h z hz
  refine ⟨n, sqMk a b x hx, Subtype.ext ?_⟩
  change Ideal.Quotient.mk _ ((A.map l).hom (d ^ n)) * Ideal.Quotient.mk _ z = Ideal.Quotient.mk _ ((A.map l).hom x)
  rw [← map_mul, e]
end GlobalTheory.CompanionTheory.NlZar
