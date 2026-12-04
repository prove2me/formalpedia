-- Prove2me | solution 1 for GlobalTheory.Ex.Specialise.detCond_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:48.954748+00:00
-- url     : https://prove2.me/submissions/7d48024d-2972-42bb-b590-68b8c70db3fb

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisationExtendsOverDvrGoodReductionStatement
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_45.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnitOfPowEqOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMaps
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_CM_PAT_exists_pullback
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_DetSpread_detCond_of_dense
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Specialise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.Ex.Specialise
theorem _root_.solution {B : Scheme.{0}} (T : CM.PAT H B) {C κ : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field κ]
    [IsAlgClosed κ] [CharZero κ] (S : ValuationSubring C) (res : S →+* κ) (s : Sp S ⟶ B) (r : S)
    (hr : r ^ 2 = -(H.d : S)) (h : DetCond D T.t.act (spMap S.subtype ≫ s) (r : C)) :
    DetCond D T.t.act (spMap res ≫ s) (res r) := by
  obtain ⟨T', n, -⟩ := CM.PAT.exists_pullback E H _ _ s T
  have key : ∀ (K : Type) [Field K] (x : Sp K ⟶ Sp S) (ρ : K), DetCond D T'.t.act x ρ ↔ DetCond D T.t.act (x ≫ s) ρ :=
    fun K _ x ρ => forall_congr' fun τ => by
      rw [LiePull.lieMult_pull _ _ _ _ _ s n.φ T.t.act T'.t.act n.cart n.act,
        LiePull.lieMult_pull _ _ _ _ _ s n.φ T.t.act T'.t.act n.cart n.act]
  haveI : IsReduced (Sp S) := inferInstanceAs (IsReduced (Spec (CommRingCat.of S)))
  refine (key _ _ _).1 (DetSpread.detCond_of_dense E H D (Sp S) T'.t.G T'.g T'.t.act S (𝟙 _) r T'.dim hr ?_ κ _ res
    (Category.comp_id _))
  have hd : DenseRange (spMap S.subtype) := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical S.subtype).2
    (by rw [(RingHom.injective_iff_ker_eq_bot S.subtype).1 Subtype.val_injective]; exact bot_le)
  exact hd.mono fun q hq => ⟨C, inferInstance, inferInstance, inferInstance, _, S.subtype, hq, Category.comp_id _,
    (key _ _ _).2 h⟩
end GlobalTheory.Ex.Specialise
