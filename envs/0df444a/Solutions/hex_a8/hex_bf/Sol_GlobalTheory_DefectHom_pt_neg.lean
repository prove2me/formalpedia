-- Prove2me | solution 1 for GlobalTheory.DefectHom.pt_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:32:04.292463+00:00
-- url     : https://prove2.me/submissions/6d3de143-e6c4-40c0-a930-f2e9cf9c30ad

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_a2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetrySecondDifferenceEqCubicalRatioStatement
import Definitions.hex_44.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauPeriodValNegCubicalRatioStatement
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomEvenDefectBimultiplicativePeriods
import Theorems.hex_ef.hex_ea.Thm_GlobalTheory_DefectHom_c_neg
import Theorems.hex_23.hex_97.Thm_GlobalTheory_PsiEvenPull_c_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.DefectHom
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.DefectHom
theorem _root_.solution (D : DegPre R) (a : D.X) : toUnit (TK R) ≫ D.c (-a) = (toUnit (TK R) ≫ D.c a)⁻¹ := by
  rw [c_neg, GrpObj.comp_inv]
end GlobalTheory.DefectHom
