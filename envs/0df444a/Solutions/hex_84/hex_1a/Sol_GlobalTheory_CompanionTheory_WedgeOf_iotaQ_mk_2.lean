-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WedgeOf.iotaQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:41.971356+00:00
-- url     : https://prove2.me/submissions/402e3abf-9bfd-4ece-bd01-f8fe44e43bf5

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_12.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IotaQInjective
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeOf
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
theorem solution (f : Z1 F) : iotaQ F (H1.mk F f) = Submodule.Quotient.mk f.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
