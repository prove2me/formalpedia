-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.LevRatInv.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:24.887937+00:00
-- url     : https://prove2.me/submissions/e4b44c29-2035-4d5e-b80c-268772dac3e9

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTwoLaws
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkewStatement
import Definitions.hex_c7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLeviStatement
import Definitions.hex_da.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerDecomp
import Theorems.hex_5b.hex_bb.Thm_GlobalTheory_ThK_DescB_LevRatInv_det_ne_zero_of_cartan
import Theorems.hex_10.hex_a4.Thm_GlobalTheory_ThK_DescB_LevRatInv_gen_inv
import Theorems.hex_da.hex_eb.Thm_GlobalTheory_ThK_DescB_LevRatInv_inv_span
import Theorems.hex_df.hex_34.Thm_GlobalTheory_ThK_DescB_LevRatInv_inv_alphaSpan
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_ThK_DescB_LevRatInv_plane_facts
import Theorems.hex_e8.hex_f3.Thm_GlobalTheory_ThK_DescB_LevRatInv_polData_of_polMatch
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_f6.hex_63.Thm_GlobalTheory_HeckeObjectExamples_sigma_invol
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_LeviLine_sigma_invol
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_14.hex_ac.Thm_GlobalTheory_T_isotropic_plane_restricted_skew
import Theorems.hex_87.hex_65.Thm_GlobalTheory_T_theta_lift_left_invariant
import Theorems.hex_03.hex_89.Thm_GlobalTheory_T_triple_adapted_plane_theta_integral
import Theorems.hex_15.hex_69.Thm_GlobalTheory_ThK_DescB_NextStep_exists_levi_of
import Theorems.hex_86.hex_65.Thm_GlobalTheory_ThK_DescB_NextStep_skew_sp
import Theorems.hex_b8.hex_66.Thm_GlobalTheory_ThK_DescB_PrimeSplit_skew_sp
import Theorems.hex_b9.hex_f8.Thm_GlobalTheory_ThK_DescB_lev_succ
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_ThK_DescB_lev_zero
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.LevRatInv
open GlobalTheory.LeviLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DescB.LevRatInv
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → 1 ≤ G.q →
    ∀ (d₁ : ℕ) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
      (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))), H'.IsAdapted σ B G.W (sp 0) i₀ i₁ →
      (∀ i < G.p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) → ∀ k, k + 1 + 1 ≤ G.p →
      ∀ f ∈ Lev B X a a' H' sp pl (thetaSpanV B G X om R Rf) k, ∀ fa fb : UA σ (sp k).J → ℂ,
        SplitZ (sp (k + 1)) (pl k) X.α X.β ((a' : ℝ) / 2) (zb a k) f fa fb →
      ∀ h ∈ finK σ (sp k) B.emb, (∀ h₁ : UA σ (sp (k + 1)).J, ∃ m : UA σ (sp k).J, IsLevi (W₁ := sp (k + 1)) (pl k) 1 h₁ m) →
      ∀ g : UA σ (sp (k + 1)).J → ℂ, (∀ h₁ m, IsLevi (W₁ := sp (k + 1)) (pl k) 1 h₁ m → g h₁ = fa (m * h)) →
      ∀ γ ∈ ratU σ (sp (k + 1)).J, ∀ h₁, g (γ * h₁) = g h₁ := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM hq d₁ H' i₀ i₁ sp pl hH hiso k hk f hf fa fb hs h _ hex g hg
  have hB := hM.triple.base
  have hcm := hB.cm
  have hσ : ∀ x, σ (σ x) = x := sigma_invol hcm
  have hsk := GlobalTheory.ThK.DescB.NextStep.skew_sp hσ B hM.triple.geo.hW.skew hH hiso
  have hzj : ∀ j, j + 1 ≤ G.p → (a' : ℝ) / 2 < zb a j := fun j hj => by
    have e := hM.triple.geo.eBig
    have hn : a' + 2 * (j + 1) < a := by omega
    have hr : ((a' + 2 * (j + 1) : ℕ) : ℝ) < a := by exact_mod_cast hn
    unfold zb
    push_cast at hr ⊢
    linarith
  have hlev : ∀ j, j ≤ k → ∀ f ∈ Lev B X a a' H' sp pl (thetaSpanV B G X om R Rf) j,
      ∀ γ ∈ ratU σ (sp j).J, ∀ x, f (γ * x) = f x := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [lev_zero]
      have hI0 := hiso 0 (by omega)
      have w : InfinitePlace F := Classical.arbitrary _
      refine inv_alphaSpan (χa := X.α) (χb := X.β) ?_
        (GlobalTheory.ThK.DescB.NextStep.exists_levi_of hcm hM.triple.geo.hW.skew hH.xx hH.yy hH.xy hH.orth)
        (GlobalTheory.T.triple_adapted_plane_theta_integral F E σ B a a' G X om om' hM.triple d₁ (sp 0) H' i₀ i₁ hH)
        (GlobalTheory.T.isotropic_plane_restricted_skew F E σ hσ _ _ G.W (sp 0) H' hM.triple.geo.hW.skew hH.xx hH.yy hH.xy hH.orth hH.gram
          (det_ne_zero_of_cartan _ (hI0.2.2.2.2.2.2.1 w))) _ _ ?_
      · have hlt := hM.triple.geo.lt
        have : (a' : ℝ) < a := by exact_mod_cast hlt
        linarith
      · refine inv_span _ ?_
        rintro f ⟨Φ, Φ', -, hm, rfl⟩
        exact (GlobalTheory.T.theta_lift_left_invariant hK F E σ B a a' G X om om' hM.triple d₁ (sp 0) H' i₀ i₁ hH).1 Φ
          (polData_of_polMatch B G X R Rf hm)
    | succ j ih =>
      intro hj
      rw [lev_succ]
      have hI := hiso j (by omega)
      obtain ⟨p1, p2, p3⟩ := plane_facts B hB (hsk j (by omega)) hI
      exact inv_alphaSpan (hzj j (by omega)) p1 p2 p3 _ _ (ih (by omega))
  obtain ⟨p1, p2, p3⟩ := plane_facts B hB (hsk k (by omega)) (hiso k (by omega))
  exact gen_inv (hzj k (by omega)) p1 p2 p3 (hlev k le_rfl f hf) hs h hex hg
end GlobalTheory.ThK.DescB.LevRatInv
