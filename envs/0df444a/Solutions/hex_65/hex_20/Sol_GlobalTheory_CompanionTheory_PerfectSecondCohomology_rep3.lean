-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.rep3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:17.155507+00:00
-- url     : https://prove2.me/submissions/870645b2-a8a9-489f-b432-20706e15ded4

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_d8.hex_5d.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_Rep_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k] {C : Type} [Category.{0} C]
  {F : C ⥤ CommAlgCat.{0} R} {F' : C ⥤ CommAlgCat.{0} k} (m : BC F F')
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution [Finite C] [∀ T T' : C, Finite (T ⟶ T')] : Rep (R := R) k (c3 m) :=
  Rep.pi k _ fun T ↦ Rep.pi k _ fun T' ↦ Rep.pi k _ fun T'' ↦ Rep.pi k _ fun T''' ↦ Rep.pi k _ fun _ ↦
    Rep.pi k _ fun _ ↦ Rep.pi k _ fun _ ↦ m.bij T'''
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
