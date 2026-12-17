-- Prove2me | solution 1 for GlobalTheory.LatJet.An.chart_of_hilbertBlumenthal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:13:55.074575+00:00
-- url     : https://prove2.me/submissions/81e5b02e-cdb0-4be9-89ec-948cb210d9c8

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_25.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplexStatement
import Definitions.hex_d0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLiftNilpotentStatement
import Definitions.hex_c4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLocalFactorizationStatement
import Definitions.hex_e8.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothDetGeneratedCoverStatement
import Definitions.hex_12.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOfHilbertBlumenthal
import Theorems.hex_84.hex_50.Thm_GlobalTheory_LatJet_An_jetRing_local_nil
import Theorems.hex_36.hex_f1.Thm_GlobalTheory_LatJet_An_exists_smooth_modulus_point
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_c8.hex_23.Thm_GlobalTheory_ArcUnique_IsFibre_cancel
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_FamRep_IsTM_cancel
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_be.hex_df.Thm_GlobalTheory_KeyLine_IsLinePt_cancel
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_11.hex_38.Thm_GlobalTheory_MorAlg_IsPull_cancel
import Theorems.hex_13.hex_d6.Thm_GlobalTheory_ParameterRoot_cancel
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_e2.hex_eb.Thm_GlobalTheory_RealMult_Obj_IsPullBy_cancel
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_RealMult_Obj_exists_isPullBy
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_RepUniq_NoZero_cancel
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_e2.hex_d7.Thm_GlobalTheory_SiegelPointUnique_TriplePB_cancel
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7e.hex_50.Thm_GlobalTheory_T_exists_smooth_det_generated_cover
import Theorems.hex_92.hex_95.Thm_GlobalTheory_T_exists_smooth_local_factorization
import Theorems.hex_46.hex_85.Thm_GlobalTheory_T_level_structure_lift_nilpotent
import Theorems.hex_64.hex_ea.Thm_GlobalTheory_T_nonempty_level_structure_complex
import Theorems.hex_56.hex_6d.Thm_GlobalTheory_ThetaAffineGlue_IsMap_cancel
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_ThetaCocycle_PullsBack_cancel
import Theorems.hex_44.hex_8e.Thm_GlobalTheory_ThetaSpecialise_PSec_cancel
import Theorems.hex_5b.hex_d6.Thm_GlobalTheory_TraitDataOfIntrinsic_map_comp
import Theorems.hex_3f.hex_7f.Thm_GlobalTheory_UU_IsCPMap_cancel
import Theorems.hex_97.hex_ff.Thm_GlobalTheory_ZH_CrdIso_cancel
import Theorems.hex_89.hex_d6.Thm_GlobalTheory_ZM_TMap_cancel
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An
namespace GlobalTheory.LatJet.An
theorem _root_.solution : GlobalTheory.Published.HilbertBlumenthal → Chart := by
  intro H F _ _ _ 𝔠 I _ n J X'
  obtain ⟨hloc, hπ, hnil⟩ := jetRing_local_nil I n J
  let π : J.B →ₐ[ℂ] ℂ := { J.π with commutes' := hπ }
  obtain ⟨X₀, i₀, h₀⟩ := Obj.exists_isPullBy X' (spMap (π : J.B →+* ℂ))
  obtain ⟨α₀⟩ := GlobalTheory.T.nonempty_level_structure_complex F 𝔠 3 (by norm_num) X₀
  obtain ⟨β⟩ := GlobalTheory.T.level_structure_lift_nilpotent F 𝔠 3 (by norm_num) J.B π hnil X' X₀ i₀ h₀ α₀
  obtain ⟨M, s, U, V, b, φ, ι₀, hφ, hV, hb, hbs⟩ := exists_smooth_modulus_point H.1 F 𝔠 J.B X' β
  obtain ⟨B, _, _, _, g, j, hg⟩ := GlobalTheory.T.exists_smooth_local_factorization _ ι₀ M s V _ hV J.B b hb hbs
  obtain ⟨X₁, φ₁, h₁⟩ := Obj.exists_isPullBy U g
  rw [← hg] at hφ
  obtain ⟨ψ, hψ, -⟩ := hφ.cancel h₁
  obtain ⟨B', _, _, _, X₂, δ, k, j', q, hq, hk⟩ := GlobalTheory.T.exists_smooth_det_generated_cover F 𝔠 B J.B j X₁
  have e : spMap (j : B →+* J.B) = spMap (j' : B' →+* J.B) ≫ spMap (k : B →+* B') := by
    rw [← hk]
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]; rfl
  rw [e] at hψ
  obtain ⟨ψ', hψ', -⟩ := hψ.cancel hq
  exact ⟨B', _, _, inferInstance, X₂, δ, j', ψ', hψ'⟩
end GlobalTheory.LatJet.An
