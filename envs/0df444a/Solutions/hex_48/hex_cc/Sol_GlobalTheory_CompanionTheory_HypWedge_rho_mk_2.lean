-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HypWedge.rho_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:34:15.700552+00:00
-- url     : https://prove2.me/submissions/0571fba7-02b5-4e63-92bd-92899c4bb9f5

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_9e.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormComponentOfWedgeClassZero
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
open KaehlerDifferential
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HypWedge
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
theorem solution (c : cechDeRhamTotalCocyclesTwo F) : rho F (Hyp2.mk F c) = H2.mk F (fn2 F c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
