-- Prove2me | solution 1 for GlobalTheory.SpanFrame.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:23:06.863352+00:00
-- url     : https://prove2.me/submissions/e43f2137-62aa-411b-b03f-d2c2f3f06a7c

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNoCommonZero
import Definitions.hex_c9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyProjCoordsConvergentCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanFrame
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.AmpleSpan
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
namespace GlobalTheory.SpanFrame
theorem _root_.solution {Z Y : Scheme.{0}} (x : Y ⟶ Z) {V : Z.Opens} (h : ⊤ ≤ x ⁻¹ᵁ V) :
    ∃ x' : Y ⟶ V.toScheme, x' ≫ V.ι = x :=
  ⟨IsOpenImmersion.lift V.ι x (by rintro _ ⟨p, rfl⟩; exact ⟨⟨x p, h trivial⟩, rfl⟩), IsOpenImmersion.lift_fac _ _ _⟩
end GlobalTheory.SpanFrame
