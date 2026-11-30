-- Prove2me | solution 1 for GlobalTheory.ThetaShiftProofs.be_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:34:30.41586+00:00
-- url     : https://prove2.me/submissions/d74d7751-50d4-48c4-86d0-f7c4027f08bd

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BeTransSymmOfWitData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaShiftProofs
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k}
namespace GlobalTheory.ThetaShiftProofs
theorem _root_.solution (a : ArcIn D l β k b) (y : a.D₀.X) : 0 ≤ a.be y y := by
  by_cases hy : y = 0
  · subst hy; simp
  · exact (a.be_pos y hy).le
end GlobalTheory.ThetaShiftProofs
