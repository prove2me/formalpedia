-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.LevAutSup.lev_isAut_maxCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T05:00:07.710492+00:00
-- url     : https://prove2.me/submissions/faae0358-c151-451f-960f-8903ae48182e

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAutLinTransl
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_5c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartanStatement
import Definitions.hex_f9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoPlaneEisensteinStrip
import Definitions.hex_6a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanMaxCompactContainedStatement
import Definitions.hex_4c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanConjugateInvariantStatement
import Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedFlagPositiveQThird
import Theorems.hex_72.hex_f3.Thm_GlobalTheory_ThK_DescB_LevAutSup_lev_isAut_all
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_Mem_Lift_DCalc_skew
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_64.hex_55.Thm_GlobalTheory_PlaneFrame_frame_dual_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5e.hex_2f.Thm_GlobalTheory_T_adapted_plane_complement_cartan
import Theorems.hex_5a.hex_22.Thm_GlobalTheory_T_cartan_max_compact_contained
import Theorems.hex_86.hex_65.Thm_GlobalTheory_ThK_DescB_NextStep_skew_sp
import Theorems.hex_b8.hex_66.Thm_GlobalTheory_ThK_DescB_PrimeSplit_skew_sp
import Theorems.hex_3f.hex_3f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_skew
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.LevAutSup
namespace GlobalTheory.ThK.DescB.LevAutSup
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → 1 ≤ G.q →
    ∀ (d₁ : ℕ) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
      (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))), H'.IsAdapted σ B G.W (sp 0) i₀ i₁ →
      (∀ i < G.p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) →
      ∀ S : Submodule ℂ (UA σ G.W.J → ℂ), S ≤ thetaSpanV B G X om R Rf ⊔ thetaSpanV' B G X om' R Rf →
      ∀ (hσ : ∀ x, σ (σ x) = x) (c : E) (hc : c ≠ 0), σ c = -c → ∀ j ≤ G.p,
      ∃ K : Subgroup (GAd σ (c • (sp j).J.map σ)), IsMaxCpt σ (c • (sp j).J.map σ) K ∧
        (∀ x ∈ K, (toGAd hσ (sp j).J hc).symm x ∈ KInf σ (sp j) B.emb) ∧
        ∀ f ∈ Lev B X a a' H' sp pl S j, IsAut σ (c • (sp j).J.map σ) K (fun x => f ((toGAd hσ (sp j).J hc).symm x)) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM hq d₁ H' i₀ i₁ sp pl hH hiso S hS hσ c hc hσc j hj
  have hB := hM.triple.base
  have hW := hM.triple.geo.hW
  have hsk := GlobalTheory.ThK.DescB.PrimeSplit.skew_sp hσ B hW.skew hH hiso
  have hcart : ∀ w, IsCartan (Complex.I • (sp j).J.map (B.emb w).1) ((sp j).θ w) := by
    rcases j with _ | i
    · obtain ⟨π, hπ, -⟩ := GlobalTheory.PlaneFrame.frame_dual_gram F E σ B _ G.W _ _ d₁ (sp 0) H' i₀ i₁ hB.cm hW hH
      exact GlobalTheory.T.adapted_plane_complement_cartan F E σ B hB _ d₁ G.W (sp 0) H' i₀ i₁ _ _ hW hH π hπ
    · exact (hiso i (by omega)).2.2.2.2.2.2.2.cartan
  obtain ⟨K, hK, hKle⟩ := GlobalTheory.T.cartan_max_compact_contained F E σ hσ B hB _ (sp j) (hsk j hj) hcart c hc hσc
  exact ⟨K, hK, hKle, fun f hf => lev_isAut_all hKP F E σ B a a' G X om om' R Rf hM hq d₁ H' i₀ i₁ sp pl hH hiso
    S hS hσ c hc hσc j hj f hf K hKle⟩
end GlobalTheory.ThK.DescB.LevAutSup
