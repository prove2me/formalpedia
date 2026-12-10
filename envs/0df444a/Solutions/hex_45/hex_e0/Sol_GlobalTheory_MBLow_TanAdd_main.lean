-- Prove2me | solution 1 for GlobalTheory.MBLow.TanAdd.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:12:44.500985+00:00
-- url     : https://prove2.me/submissions/95df74a9-e1bd-48dd-ae85-5d1786f468aa

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_53.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentRelationAdditiveScaling
import Theorems.hex_a2.hex_39.Thm_GlobalTheory_MBLow_TanAdd_tanRel_mul
import Theorems.hex_66.hex_b1.Thm_GlobalTheory_MBLow_TanAdd_tanRel_scale
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.TanAdd
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))}
  {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
namespace GlobalTheory.MBLow.TanAdd
theorem _root_.solution : AllV fun {V} _ _ _ {D} {A} {G} _ _ U => (∀ (y y' : epsR V ⟶ G) (gm gm' gm'' : GtPt D.toPre (epsR V)), TanRel U.toUnifPre y gm → TanRel U.toUnifPre y' gm' → GtPt.IsAdd gm gm' gm'' → TanRel U.toUnifPre (y * y') gm'') ∧ ∀ (c : V) (y : epsR V ⟶ G) (gm gm' : GtPt D.toPre (epsR V)), TanRel U.toUnifPre y gm → GtPt.IsPull (epsScale V c).left gm gm' → TanRel U.toUnifPre (epsScale V c ≫ y) gm' :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ U => ⟨tanRel_mul U.toUnifPre, tanRel_scale U.toUnifPre⟩
end GlobalTheory.MBLow.TanAdd
