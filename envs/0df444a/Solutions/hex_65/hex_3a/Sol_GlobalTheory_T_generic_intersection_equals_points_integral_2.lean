-- Prove2me | solution 2 for GlobalTheory.T.generic_intersection_equals_points_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:29:51.553897+00:00
-- url     : https://prove2.me/submissions/d0c8bc30-7a8f-4dd6-866f-a98bdb16ae0a

import Mathlib
import Definitions.hex_0e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericIntersectionEqualsPointsIntegral
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_e3.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericIntersectionEqualsPointsIntegralStatement
import Theorems.hex_ca.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_curvatureIntegral_eq_genericIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
theorem _root_.solution : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (I : IFamily ℚ ι), IsFieldIntersection I → ∀ (D : ℕ) (P : Ideal (MRing ι)) (L : Fin D → HermLine ι), IsArithVar P (D + 1) → (∀ j, IsSmoothHerm (L j)) → ptsIntegral P (pot L) (fun _ => 1) = (I (P.map (MvPolynomial.map (Int.castRingHom ℚ))) D fun j => (L j).a : ℤ) := by
  first
  | exact (fun hh1 => (GlobalTheory.CompanionTheory.Ar.PB.curvatureIntegral_eq_genericIntersection hh1))
  | (intros; exact (fun hh1 => (GlobalTheory.CompanionTheory.Ar.PB.curvatureIntegral_eq_genericIntersection hh1)))
  | (apply GlobalTheory.CompanionTheory.Ar.PB.curvatureIntegral_eq_genericIntersection <;> first | assumption | infer_instance)
