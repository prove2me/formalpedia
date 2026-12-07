-- Prove2me | solution 2 for PositivityTheory.Xgf.OntoKer.trHom_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:41.92005+00:00
-- url     : https://prove2.me/submissions/1c9cdbd1-c8e1-4317-ac4e-aad516e4cb19

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
theorem solution {S X : Scheme.{0}} {G : Over S} [GrpObj G] {a b : X ⟶ S} (h : a = b) (x : Over.mk a ⟶ G) :
    (trHom h x).left = x.left := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
