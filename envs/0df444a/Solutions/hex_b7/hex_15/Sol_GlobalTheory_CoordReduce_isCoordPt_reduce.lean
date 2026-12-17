-- Prove2me | solution 1 for GlobalTheory.CoordReduce.isCoordPt_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:00:31.455646+00:00
-- url     : https://prove2.me/submissions/d7d0f631-d254-44f2-b50a-0bad2ff1fc4e

import Mathlib
import Definitions.hex_18.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistEqResc
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsArcFamilyPointWithFramesProof
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Definitions.hex_2b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPoint
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_80.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsCoordsRelabelledTwistedDataSeries
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_45.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnitOfPowEqOne
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCoordPtLocal
import Theorems.hex_c1.hex_09.Thm_GlobalTheory_CoordReduce_exists_isCoordPt_local
import Theorems.hex_50.hex_bc.Thm_GlobalTheory_CoordReduce_isCoordPt_map
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_57.hex_a6.Thm_GlobalTheory_CoordSep_coord_exists_unique_separate
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_52.hex_73.Thm_GlobalTheory_Ex_Specialise_exists_res_eq_mul
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_dd.hex_c9.Thm_GlobalTheory_RelabelCoords_isCoordPt_unit_mul
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LocM GlobalTheory.LocM.FJ GlobalTheory.Toroidal GlobalTheory.Ex
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LocM.MultiPt
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.CoordReduce
namespace GlobalTheory.CoordReduce
theorem _root_.solution : ∀ (h₁ : Out.Laws) (h₂ : Out.Laws2) {B : Scheme.{0}} [IsLocallyNoetherian B] (P : Out.PolAV B)
    {C κ : Type} [Field C] [IsAlgClosed C] [Field κ] [IsAlgClosed κ] (S : ValuationSubring C) (res : S →+* κ)
    {s : Sp S ⟶ B} {x : Sp C ⟶ B} {y : Sp κ ⟶ B} (hx : spMap S.subtype ≫ s = x) (hy : spMap res ≫ s = y)
    {m : ℕ}, 3 ≤ m → IsUnit (m : S) → ∀ {J : Type} (p : J → (Over.mk s ⟶ P.A)), (∀ i, p i ^ m ^ 2 = 1) →
    (∀ z : Over.mk y ⟶ P.A, z ^ m ^ 2 = 1 →
      ∃ i, (Over.homMk (spMap res) hy : Over.mk y ⟶ Over.mk s) ≫ p i = z) →
    ∀ (z : Over.mk s ⟶ P.A) (v : J → S),
    IsCoordPt P m (fun i => (Over.homMk (spMap S.subtype) hx : Over.mk x ⟶ Over.mk s) ≫ p i)
      ((Over.homMk (spMap S.subtype) hx : Over.mk x ⟶ Over.mk s) ≫ z) (fun i => fnOf (v i : C)) →
    (∃ i, res (v i) ≠ 0) →
    IsCoordPt P m (fun i => (Over.homMk (spMap res) hy : Over.mk y ⟶ Over.mk s) ≫ p i)
      ((Over.homMk (spMap res) hy : Over.mk y ⟶ Over.mk s) ≫ z) fun i => fnOf (res (v i)) := by
  intro h₁ h₂ B _ P C κ _ _ _ _ S res s x y hx hy m hm hu J p hp ho z v H hv
  have hk : Odd m := H.1
  obtain ⟨w, hw⟩ := exists_isCoordPt_local h₁ h₂ P s hk hu p hp z
  have hC := isCoordPt_map h₂ P S.subtype hx hp hw
  have hK := isCoordPt_map h₂ P res hy hp hw
  have hmC : (m : C) ≠ 0 := by
    have := hu.map S.subtype
    rw [map_natCast] at this
    exact this.ne_zero
  have hmκ : (m : κ) ≠ 0 := by
    have := hu.map res
    rw [map_natCast] at this
    exact this.ne_zero
  have pw : ∀ {K : Type} [CommRing K] (j : S →+* K) {x' : Sp K ⟶ B} (hx' : spMap j ≫ s = x') (i : J),
      ((Over.homMk (spMap j) hx' : Over.mk x' ⟶ Over.mk s) ≫ p i) ^ m ^ 2 = 1 := by
    intro K _ j x' hx' i
    rw [← MonObj.comp_pow, hp i, MonObj.comp_one]
  obtain ⟨-, U₂, -, -⟩ := CoordSep.coord_exists_unique_separate h₁ C B P x m hk hmC J _ (pw S.subtype hx)
  obtain ⟨c, hc⟩ := (U₂ _ (fun i => (w i : C)) (fun i => (v i : C)) hC).1 H
  obtain ⟨-, -, -, U₄⟩ := CoordSep.coord_exists_unique_separate h₁ κ B P y m hk hmκ J _ (pw res hy)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (U₄ hm ho _ _ (fun i => res (w i)) hK hK).2
  obtain ⟨d, hd, hd'⟩ := Specialise.exists_res_eq_mul S res (c := c) (fun i => congrFun hc i) hv ⟨i, hi⟩
  refine RelabelCoords.isCoordPt_unit_mul ((IsUnit.mk0 d hd).map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom).unit
    (fun i => ?_) hK
  rw [IsUnit.unit_spec, hd' i]
  exact map_mul _ _ _
end GlobalTheory.CoordReduce
