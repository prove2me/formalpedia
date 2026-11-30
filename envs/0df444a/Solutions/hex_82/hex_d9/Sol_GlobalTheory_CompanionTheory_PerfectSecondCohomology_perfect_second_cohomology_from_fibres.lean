-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.perfect_second_cohomology_from_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:00.88914+00:00
-- url     : https://prove2.me/submissions/9e527069-8f23-4628-8098-20355535526c

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_33.hex_b4.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_core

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
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution : PerfectH2FromFibres := by
  intro R _ P _ _ F g hP _ hV hBC hW
  haveI : Finite Pᵒᵖ := Finite.of_equiv P Opposite.equivToOpposite
  haveI : ∀ T T' : Pᵒᵖ, Finite (T ⟶ T') := fun _ _ ↦ inferInstance
  exact core F g hP hV hBC hW
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
