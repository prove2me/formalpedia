-- Prove2me | solution 2 for PositivityTheory.HtPt.Ce.trTo_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:18.650598+00:00
-- url     : https://prove2.me/submissions/c4868893-a78f-44df-bc1f-079ac9caec3e

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {k : Type} [CommRing k]
theorem solution {κ : Type} {m n : ℕ} (h : n ≤ m) (P : MvPolynomial κ k) :
    trTo k κ h (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
