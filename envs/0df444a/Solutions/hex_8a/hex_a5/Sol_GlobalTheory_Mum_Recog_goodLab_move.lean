-- Prove2me | solution 1 for GlobalTheory.Mum.Recog.goodLab_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:45:01.607846+00:00
-- url     : https://prove2.me/submissions/9a1415e5-fab1-4b02-a9b5-c69961ef82a4

import Mathlib
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLabRankOne
import Definitions.hex_93.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsInducedAllEmbeddingsOfGalois
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_67.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullback
import Definitions.hex_25.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisationGeneratingSectionPullbackLocalBase
import Definitions.hex_b5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecondIffFirstAndRest
import Definitions.hex_64.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueLineGen
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIsIffPull
import Theorems.hex_17.hex_b2.Thm_GlobalTheory_Mum_Recog_exists_ptHom
import Theorems.hex_eb.hex_76.Thm_GlobalTheory_Mum_Recog_tr_bij
import Theorems.hex_2f.hex_e0.Thm_GlobalTheory_Mum_Recog_tr_equiv
import Theorems.hex_d1.hex_34.Thm_GlobalTheory_Mum_Recog_tr_add
import Theorems.hex_cc.hex_4a.Thm_GlobalTheory_Mum_Recog_tr_weil
import Theorems.hex_d3.hex_39.Thm_GlobalTheory_Mum_Recog_exists_weilQkIs
import Theorems.hex_49.hex_8f.Thm_GlobalTheory_Mum_Recog_weilQkIs_unique
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_80.hex_6f.Thm_GlobalTheory_ArcPull_pullGt_injective
import Theorems.hex_31.hex_fc.Thm_GlobalTheory_Balanced_gtExt_injective
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_60.hex_43.Thm_GlobalTheory_OneBasis_TabMap_exists_ptHom
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a9.hex_30.Thm_GlobalTheory_TwistSplit_tr_add
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Recog
open GlobalTheory.LabTrans GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.Ex
variable {R W : Type} [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] {φ : R →+* W}
  {A : PolAV (Sp (FractionRing R))} {A' : PolAV (Sp (FractionRing W))} {a : A'.A.left ⟶ A.A.left}
  {F F' : Type} [Field F] [Field F'] [Algebra (FractionRing R) F] [Algebra (FractionRing R) F']
  [Algebra (FractionRing W) F']
variable {R W : Type} [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] {φ : R →+* W} {I : Ideal R} {D : DegData R I}
  {D' : DegPre W} (hD : IsPullDeg φ D.toPre D') {F F' : Type} [Field F] [Field F'] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R) F'] [Algebra (FractionRing W) F'] (c : Compat φ F') (em : F →ₐ[FractionRing R] F')
  (hB' : D'.TauBimult) {A : PolAV (Sp (FractionRing R))} {A' : PolAV (Sp (FractionRing W))} {a : A'.A.left ⟶ A.A.left}
namespace GlobalTheory.Mum.Recog
theorem _root_.solution [CharZero R] [IsAlgClosed F] [IsAlgClosed F'] (ha : IsFib φ A A' a)
    (f : ∀ k, QkPt D.toPre F k → (TFK (R := R) F ⟶ A.A)) (f' : ∀ k, QkPt D' F' k → (TFK (R := W) F' ⟶ A'.A))
    (hf : ∀ k, 1 ≤ k → ∀ p, (f' k (tr hD c em hB' p)).left ≫ a = spMap em.toRingHom ≫ (f k p).left) :
    GoodLab D.toPre A F f ↔ GoodLab D' A' F' f' := by
  have hB := D.tau_bimult
  obtain ⟨ε, hε, iε, oε, wε⟩ := exists_ptHom ha c em
  have e : ∀ k, 1 ≤ k → ∀ p, f' k (tr hD c em hB' p) = ε (f k p) := fun k hk p => (hε _ _).2 (hf k hk p)
  have s : ∀ k, 1 ≤ k → ∀ p' : QkPt D' F' k, ∃ p, tr hD c em hB' p = p' := fun k hk => (tr_bij hD c em hB' hk).2
  have pw : ∀ (k : ℕ) (x : TFK (R := R) F ⟶ A.A), ε x ^ k = 1 ↔ x ^ k = 1 := fun k x => by
    rw [← map_pow, ← map_one ε, iε.eq_iff]
  have lev : ∀ (k m N : ℕ) (p : QkPt D.toPre F k) (q : QkPt D.toPre F N),
      ((tr hD c em hB' q).y = m • (tr hD c em hB' p).y ∧ (tr hD c em hB' q).g = (tr hD c em hB' p).g) ↔
        (q.y = m • p.y ∧ q.g = p.g) := fun k m N p q => by
    refine and_congr ?_ ?_
    · show hD.xe.symm q.y = m • hD.xe.symm p.y ↔ _
      rw [← map_nsmul, hD.xe.symm.injective.eq_iff]
    · show pullGt hD _ c (gtExt _ _ _ q.g) = pullGt hD _ c (gtExt _ _ _ p.g) ↔ _
      rw [(pullGt_injective hD _ c).eq_iff]
      exact ⟨fun h => GlobalTheory.ArcExt.gtExt_injective _ _ h, fun h => h ▸ rfl⟩
  constructor
  · intro G
    refine ⟨fun k hk p' => ?_, fun k hk x' hx => ?_, fun k hk p' q' => ?_, fun k hk p' q' r' h => ?_,
      fun k hk p' q' z h => ?_, fun k m N hk hm hN p' q' hy hg => ?_⟩
    · obtain ⟨p, rfl⟩ := s k hk p'
      rw [e k hk, pw]; exact G.pow k hk p
    · obtain ⟨x, rfl⟩ := oε k hk x' hx
      obtain ⟨p, hp⟩ := G.onto k hk x ((pw k x).1 hx)
      exact ⟨tr hD c em hB' p, by rw [e k hk, hp]⟩
    · obtain ⟨p, rfl⟩ := s k hk p'
      obtain ⟨q, rfl⟩ := s k hk q'
      rw [e k hk, e k hk, iε.eq_iff, tr_equiv]; exact G.eqv k hk p q
    · obtain ⟨p, rfl⟩ := s k hk p'
      obtain ⟨q, rfl⟩ := s k hk q'
      obtain ⟨r, rfl⟩ := s k hk r'
      rw [e k hk, e k hk, e k hk, ← map_mul, G.add k hk p q r ((tr_add hD c em hB' p q r).1 h)]
    · obtain ⟨p, rfl⟩ := s k hk p'
      obtain ⟨q, rfl⟩ := s k hk q'
      obtain ⟨w, hw⟩ := exists_weilQkIs p q
      have h₁ := (tr_weil hD c em hB' hk p q w).2 hw
      obtain rfl : z = Units.map em.toRingHom.toMonoidHom w :=
        Units.ext (weilQkIs_unique hB' hk h h₁)
      rw [e k hk, e k hk]
      exact (wε k _ _ (G.pow k hk p) (G.pow k hk q) w).1 (G.weil k hk p q w hw)
    · have hN1 : 1 ≤ N := hN ▸ Nat.mul_pos hk hm
      obtain ⟨p, rfl⟩ := s k hk p'
      obtain ⟨q, rfl⟩ := s N hN1 q'
      obtain ⟨hy', hg'⟩ := (lev k m N p q).1 ⟨hy, hg⟩
      rw [e k hk, e N hN1, G.level k m N hk hm hN p q hy' hg']
  · intro G
    refine ⟨fun k hk p => ?_, fun k hk x hx => ?_, fun k hk p q => ?_, fun k hk p q r h => ?_,
      fun k hk p q z h => ?_, fun k m N hk hm hN p q hy hg => ?_⟩
    · rw [← pw, ← e k hk]; exact G.pow k hk _
    · obtain ⟨p', hp'⟩ := G.onto k hk (ε x) ((pw k x).2 hx)
      obtain ⟨p, rfl⟩ := s k hk p'
      exact ⟨p, iε (by rw [← e k hk, hp'])⟩
    · rw [← iε.eq_iff, ← e k hk, ← e k hk, G.eqv k hk, tr_equiv]
    · apply iε
      rw [map_mul, ← e k hk, ← e k hk, ← e k hk]
      exact G.add k hk _ _ _ ((tr_add hD c em hB' p q r).2 h)
    · have h' : WeilQkIs D' F' k (tr hD c em hB' p) (tr hD c em hB' q)
          ((Units.map em.toRingHom.toMonoidHom z : F'ˣ) : F') := (tr_weil hD c em hB' hk p q z).2 h
      have H := G.weil k hk _ _ _ h'
      rw [e k hk, e k hk] at H
      have a₁ : f k p ^ k = 1 := (pw k _).1 (by rw [← e k hk]; exact G.pow k hk _)
      have a₂ : f k q ^ k = 1 := (pw k _).1 (by rw [← e k hk]; exact G.pow k hk _)
      exact (wε k _ _ a₁ a₂ z).2 H
    · have hN1 : 1 ≤ N := hN ▸ Nat.mul_pos hk hm
      apply iε
      rw [← e k hk, ← e N hN1]
      obtain ⟨hy', hg'⟩ := (lev k m N p q).2 ⟨hy, hg⟩
      exact G.level k m N hk hm hN _ _ hy' hg'
end GlobalTheory.Mum.Recog
