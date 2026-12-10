-- Prove2me | solution 1 for GlobalTheory.LieIndex.fg_eigLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:45:43.131898+00:00
-- url     : https://prove2.me/submissions/90e3363e-46f2-416a-9765-6d5ccad92b4d

import Mathlib
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPointDimOne
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebra
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLattices
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegEigLatEqOfIso
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_3b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOfLeOfISupIndep
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_7e.hex_ca.Thm_GlobalTheory_T_lieLattice_fg_and_span_eq_top_ringOfIntegers
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap GlobalTheory.FlatCM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieIndex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LieIndex
theorem _root_.solution {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) {Λ : Type} [CommRing Λ] (act : OAct Λ P.A)
    (τ : Λ →+* 𝓞 K) : (F.eigLat act τ).FG :=
  (GlobalTheory.T.lieLattice_fg_and_span_eq_top_ringOfIntegers K P F).1.of_le (Submodule.span_mono fun _ ⟨u, h, _⟩ => ⟨u, h⟩)
end GlobalTheory.LieIndex
