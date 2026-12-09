-- Prove2me | solution 1 for GlobalTheory.LevelReduction.exists_isReduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:04:26.520612+00:00
-- url     : https://prove2.me/submissions/ea16e0aa-2d2e-4b00-a77f-30937b878710

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_47.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOneOfCovolumeIdentity
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExists
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_e7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPart
import Theorems.hex_ff.hex_3d.Thm_GlobalTheory_LevelReduction_exists_isLevLift
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_0c.hex_1d.Thm_GlobalTheory_GeoActCompare_map_mem_smul_top
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top
import Theorems.hex_27.hex_f1.Thm_GlobalTheory_Member_finCong_iff_half_and_kfHalf
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_11.hex_62.Thm_GlobalTheory_RecDict_exists_isLevelK
import Theorems.hex_ac.hex_9c.Thm_GlobalTheory_RecDict_finHom_inv_mulVec_mem
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_85.hex_2e.Thm_GlobalTheory_T_exists_lattice_automorphism_mod_halfLevel
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_55.hex_f3.Thm_GlobalTheory_UnifEvery_Ind_isLevLift
import Theorems.hex_ac.hex_ce.Thm_GlobalTheory_UnifEvery_Ind_mul
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_UnifEvery_Ind_unique
import Theorems.hex_19.hex_6f.Thm_GlobalTheory_UnifEvery_finHom_mul
import Theorems.hex_21.hex_a9.Thm_GlobalTheory_UnifEvery_ind_of_isLevLift
import Theorems.hex_b6.hex_6d.Thm_GlobalTheory_UnifEvery_ind_one_iff
import Theorems.hex_cf.hex_fd.Thm_GlobalTheory_UnifEvery_mem_levSet_one
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelReduction
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open Formalism.L2.DIV (oToS idS frGL St pullFr)
open Formalism.IndefR.Lev (finE swapAE EAf)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.LevSplit GlobalTheory.IdemSupport GlobalTheory.ParahoricLift GlobalTheory.GeoActCompare
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
variable {Dw : Datum H}
open GlobalTheory.UnifEvery
namespace GlobalTheory.LevelReduction
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (V : Formalism.BasicNotions.TH.HSp D) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (@HSpace.rank D.host.E _ _ D.host.cmStar V) → D.host.E)), LatEmb V ι → ∃ red : GlobalTheory.IndefiniteRowSideFullHecke.LiftedCharacterResidue.stabLat V →* GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.LevelAut Dw l, GlobalTheory.LevDesc.IsReduction V ι red := by
  intro D H Dw l V ι hι
  have hs : ∀ k : GlobalTheory.IndefiniteRowSideFullHecke.LiftedCharacterResidue.stabLat V, (k : GA D V) ∈ GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V 1 := fun k =>
    mem_levSet_one.2 ⟨k.2.1, fun z hz => (k.2.2 z).2 hz⟩
  have hs' : ∀ {k : GA D V}, k ∈ GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V 1 → k ∈ GlobalTheory.IndefiniteRowSideFullHecke.LiftedCharacterResidue.stabLat V := fun {k} h =>
    ⟨h.1, fun z => ⟨fun hz => by
      have := GlobalTheory.RecDict.finHom_inv_mulVec_mem V k (mem_levSet_one.1 h).2 _ hz
      rwa [← finHom_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec] at this,
      (mem_levSet_one.1 h).2 z⟩⟩
  choose r hr using fun k : GlobalTheory.IndefiniteRowSideFullHecke.LiftedCharacterResidue.stabLat V => GlobalTheory.T.exists_lattice_automorphism_mod_halfLevel D V H Dw l ι hι k (hs k)
  have hi : ∀ k, Ind V l ι (r k) k := fun k => ⟨hs k, hr k⟩
  obtain ⟨Kf, hK, -⟩ := GlobalTheory.RecDict.exists_isLevelK D V l.M
  have hone := ind_one_iff hι hK ((GlobalTheory.Member.finCong_iff_half_and_kfHalf D H l V).2 Kf hK)
  refine ⟨MonoidHom.mk' r fun a b => (hi (a * b)).unique hι ((hi a).mul hι (hi b)), fun γ => ?_, fun k => ⟨fun h => ?_,
    fun h => ?_⟩, fun k a ha => ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_isLevLift l V ι hι γ
    have h := ind_of_isLevLift hι hκ
    exact ⟨⟨κ, hs' h.1⟩, (hi _).unique hι h⟩
  · have h1 : r k = 1 := h
    exact ⟨k.2, ((hone k).1 (h1 ▸ hi k)).2⟩
  · exact (hi k).unique hι ((hone k).2 ⟨k.2.1, h.2⟩)
  · obtain ⟨w, hw, e⟩ := ((hi k).isLevLift hι).2.2 a ha _ (map_mem_smul_top (liftLa (r k)) ha) (liftLa_spec _ a)
    exact ⟨-w, neg_mem hw, by rw [neg_nsmul, ← e, neg_sub]; rfl⟩
end GlobalTheory.LevelReduction
