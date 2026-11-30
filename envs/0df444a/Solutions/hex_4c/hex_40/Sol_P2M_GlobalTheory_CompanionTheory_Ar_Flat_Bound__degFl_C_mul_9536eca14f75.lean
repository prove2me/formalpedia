-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__degFl_C_mul_9536eca14f75
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:54:55.840236+00:00
-- url     : https://prove2.me/submissions/692e6e92-8f4b-41ed-b5f8-687a8e5114a1

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Definitions.hex_59.hex_2f.Def_Development_AutomorphicSpectrum_RootSurvey_GeometrySurvey_ExistsTopDegreeCoefficientFormAndEqOnTopForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
theorem _root_.solution (a : ℝ) (Q : RP Ψ N) : degFl (C a * Q) = a * degFl Q := by
  unfold degFl
  simp only [coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring
end GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
