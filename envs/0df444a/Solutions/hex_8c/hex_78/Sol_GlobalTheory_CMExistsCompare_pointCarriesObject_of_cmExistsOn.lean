-- Prove2me | solution 1 for GlobalTheory.CMExistsCompare.pointCarriesObject_of_cmExistsOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:05:13.178439+00:00
-- url     : https://prove2.me/submissions/6f54c599-e3a6-491f-ae5e-e00144d8783d

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TensorObjectExistence
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_4a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmDatumFormSqrtNegDPurePeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsTenBaseChange
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmExistsOnOfPointCarriesObject
import Theorems.hex_a5.hex_6c.Thm_GlobalTheory_CMExistsCompare_exists_image
import Theorems.hex_3a.hex_50.Thm_GlobalTheory_CMExistsCompare_embeddedConcl_of_subfieldConcl
import Theorems.hex_06.hex_f7.Thm_GlobalTheory_CMExistsCompare_subfieldConcl_of_exp
import Theorems.hex_60.hex_4d.Thm_GlobalTheory_CMExistsCompare_embeddedConcl_of_inclusion
import Theorems.hex_77.hex_2b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TensorObjectExistence_isExpAt_of_familyUnif
import Theorems.hex_92.hex_5d.Thm_GlobalTheory_LevCover_exists_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke.TensorObjectExistence
noncomputable section
open GlobalTheory GlobalTheory.CMExistsCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CMExistsCompare
theorem _root_.solution (hU : N1c) (h : CMExistsOn (1 ≤ ·)) : PointCarriesObject := by
  intro E _ _ _ H D l Xo K' _ _ κ σ' x D' g ty Pe hP e Z hpq hρ hx _ _ hty he
  refine embeddedConcl_of_inclusion hpq Z (fun κ x e hκ hx he => ?_) hρ hx he
  obtain ⟨FU⟩ := hU E H D l Xo (algebraMap (KA l) ℂ) g ty hpq rfl hty
  obtain ⟨i, P, hP', rfl⟩ := FU.onto x hx
  obtain ⟨k, _, -, -, hk⟩ := exists_image σ'
  have he' := isExpAt_of_familyUnif FU i P hP'
  exact embeddedConcl_of_subfieldConcl hκ (fun a => (hk _).2 ⟨a, rfl⟩) he
    (subfieldConcl_of_exp he he' ⟨he'.2.2.1, he'.2.2.2.1, he'.2.1, FU.ex_diff i P hP'⟩
      (fun Z' => h E H D l Xo g ty FU i P hP' Z' k inferInstance hpq) Z)
end GlobalTheory.CMExistsCompare
