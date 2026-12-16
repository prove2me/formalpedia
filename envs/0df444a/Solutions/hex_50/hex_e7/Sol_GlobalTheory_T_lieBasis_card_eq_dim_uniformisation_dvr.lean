-- Prove2me | solution 1 for GlobalTheory.T.lieBasis_card_eq_dim_uniformisation_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:01:44.575765+00:00
-- url     : https://prove2.me/submissions/aa9772ad-d0e7-464f-ad72-21cb3922d9d0

import Mathlib
import Definitions.hex_d6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisCardEqDimUniformisationDvr
import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_f7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationPointsAddPullTangent
import Definitions.hex_b6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorLiftsToDegenerationPoint
import Definitions.hex_78.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationTangentPointUniqueLift
import Definitions.hex_53.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentRelationAdditiveScaling
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPointOfIffThick
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisCardEqDimUniformisationDvrStatement
import Theorems.hex_10.hex_02.Thm_GlobalTheory_LieRankUnif_card_eq_g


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (IsLocalRing.maximalIdeal V)) (A : PolAV (Sp (FractionRing V))) (G : Over (Sp V)) [GrpObj G] [IsCommMonObj G] (U : UnifPre (IsLocalRing.maximalIdeal V) D A G) (n : ℕ) (y : Fin n → (epsR V ⟶ G)), IsLieBasis y → n = A.g := by
  first | exact @GlobalTheory.LieRankUnif.card_eq_g | exact GlobalTheory.LieRankUnif.card_eq_g | (intros; apply GlobalTheory.LieRankUnif.card_eq_g <;> assumption)
end _root_.GlobalTheory.T
