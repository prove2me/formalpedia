-- Prove2me | solution 2 for GlobalTheory.FrameMatch.frames_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:23.143082+00:00
-- url     : https://prove2.me/submissions/310179e8-bf67-4a7c-8834-949f995e4fc3

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHomLatticeIffFrameStabilizerActMem
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralAdelicElementExists
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_aa.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryMatchingFramesAtNonconjugatePlaces
import Theorems.hex_f0.hex_42.Thm_GlobalTheory_FrameMatch_redFn_mul_intGL
import Theorems.hex_8f.hex_fe.Thm_GlobalTheory_FrameMatch_frGL_mul
import Theorems.hex_19.hex_a2.Thm_GlobalTheory_FrameMatch_exists_intGL_of_isFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_cf.hex_38.Thm_GlobalTheory_GardingVec_list_prod_mem
import Theorems.hex_ba.hex_f8.Thm_GlobalTheory_ParahoricLift_exists_isIdemAt
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_ParahoricLift_exists_local_lift
import Theorems.hex_f5.hex_45.Thm_GlobalTheory_ParahoricLift_prod_map_single
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_ParahoricLift_redFn_list_prod
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1a.hex_9d.Thm_GlobalTheory_StabLatInv_isFrame_mul_of_mem_St
import Theorems.hex_36.hex_1d.Thm_GlobalTheory_StdFrames_exists_frame_std
import Theorems.hex_4a.hex_5f.Thm_GlobalTheory_StdFrames_exists_isIdemAt
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.FrameMatch
set_option maxHeartbeats 1000000
namespace GlobalTheory.FrameMatch
theorem _root_.solution : ∀ {D : D7} (V : HSp D) (Pg : Finset (Pl D.host.E)), (∀ PP ∈ Pg, ∀ PP' ∈ Pg, ¬ IsConjPl (D := D) PP PP') → ∀ β₁ β₂ : GL (Fin V.rank) (EAf D), IsFrame β₁ (Formalism.L2.Herm.crdLat V V.L0) → IsFrame β₂ (Formalism.L2.Herm.crdLat V V.L0) → ∃ u ∈ GfC V, IsFrame (finE V u * β₁) (Formalism.L2.Herm.crdLat V V.L0) ∧ ∀ PP ∈ Pg, ∀ x, redFn (finE V u * β₁) PP x = redFn β₂ PP x := by
  classical
  intro D V Pg hPg β₁ β₂ h₁ h₂
  obtain ⟨m, hm⟩ := exists_intGL_of_isFrame h₁ h₂

  obtain ⟨β₀, ⟨c, h₀⟩, -⟩ := GlobalTheory.StdFrames.exists_frame_std V
  have hB : IsBaseFrame V β₁ (Formalism.L2.Herm.crdLat V V.L0) (1 ^ c) := ⟨h₁, h₀.2⟩

  have hloc : ∀ PP, ∃ κ : GA D V, κ ∈ GfC V ∧ finE V κ ∈ St β₁ ∧
      (PP ∈ Pg → redFn β₁ PP (finE V κ) = Formalism.UG.bc (resS D.host.F PP) m) ∧
      ∀ P', P' ≠ PP → (PP ∈ Pg → ¬ IsConjPl (D := D) PP P') → redFn β₁ P' (finE V κ) = 1 := by
    intro PP
    by_cases hPP : PP ∈ Pg
    · obtain ⟨e, he⟩ := GlobalTheory.ParahoricLift.exists_isIdemAt (hPg PP hPP PP hPP)
      obtain ⟨κ, -, k1, k2, k3, k4⟩ :=
        GlobalTheory.ParahoricLift.exists_local_lift hB he (Formalism.UG.bc (resS D.host.F PP) m)
      exact ⟨κ, k1, k2, fun _ => k3, fun P' hP' hc => k4 P' hP' (hc hPP)⟩
    · refine ⟨1, Subgroup.one_mem _, ?_, fun h => absurd h hPP, fun P' _ _ => ?_⟩
      · rw [map_one]
        exact Subgroup.one_mem _
      · rw [map_one]
        exact blockDiagonalExtendByOnePrimeField_one (St β₁) (redAt β₁ P')
  choose κ hκG hκS hκR hκO using hloc
  have hprod := GlobalTheory.ParahoricLift.redFn_list_prod V β₁ (Pg.toList.map κ) (by
    intro g hg
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
    exact hκS b)

  have hred : ∀ PP ∈ Pg, redFn β₁ PP (finE V (Pg.toList.map κ).prod) = Formalism.UG.bc (resS D.host.F PP) m := by
    intro PP hPP
    have hs := GlobalTheory.ParahoricLift.prod_map_single (Finset.nodup_toList Pg) (Finset.mem_toList.2 hPP)
      (fun b => redFn β₁ PP (finE V (κ b)))
      (fun b hb => hκO b PP (Ne.symm hb) (fun hbP => hPg b hbP PP hPP))
    rw [hprod.2 PP, List.map_map]
    exact hs.trans (hκR PP hPP)
  obtain ⟨z, hz⟩ := MonoidHom.mem_range.1 hprod.1
  refine ⟨(Pg.toList.map κ).prod, (GfC V).list_prod_mem (by
    intro g hg
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
    exact hκG b), GlobalTheory.StabLatInv.isFrame_mul_of_mem_St β₁ _ _ h₁ hprod.1, ?_⟩
  intro PP hPP x
  have hz' : Formalism.UG.bc (resS D.host.F PP) z = Formalism.UG.bc (resS D.host.F PP) m := by
    rw [← redFn_frGL β₁ PP z, hz]
    exact hred PP hPP
  rw [← hz, frGL_mul, hm, redFn_mul_intGL, redFn_mul_intGL, hz']
end GlobalTheory.FrameMatch
