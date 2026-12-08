-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.GenGrowth.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:00:42.620257+00:00
-- url     : https://prove2.me/submissions/2ec9b38a-b1c0-46e2-9951-96625c3acf4f

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_a6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightWittEmbeddingLeConstMul
import Definitions.hex_39.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermGrowth
import Theorems.hex_16.hex_cc.Thm_GlobalTheory_ThK_DescB_GenGrowth_exists_proj
import Theorems.hex_a1.hex_d3.Thm_GlobalTheory_ThK_DescB_GenGrowth_one_mem_kInf
import Theorems.hex_32.hex_93.Thm_GlobalTheory_ThK_DescB_GenGrowth_growth_block
import Theorems.hex_c6.hex_18.Thm_GlobalTheory_ThK_DescB_GenGrowth_gram_rel
import Theorems.hex_c0.hex_d2.Thm_GlobalTheory_ThK_DescB_GenGrowth_exists_hom_move
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a4.hex_a4.Thm_GlobalTheory_LeviUniqueCartan_det_ne_zero_of_isCartan
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_52.Thm_GlobalTheory_ThK_GLTwo_IsAdapted_isHypPlane
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_exists_leviHom
import Theorems.hex_3f.hex_3f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_skew
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_ThK_GLTwo_IsIsoPlane_isHypPlane
import Theorems.hex_3a.hex_13.Thm_GlobalTheory_UnitaryVol_det_ne_zero_of_isCartan
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.GenGrowth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DescB.GenGrowth
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E), B.IsGood σ →
    ∀ (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (P : Plane E n n₁), (∀ i j, σ (Y.J j i) = -Y.J i j) →
      IsIsoPlane σ B P Y Y₁ →
      ∀ (c : E) (hc : c ≠ 0), σ c = -c →
      ∀ fa : UA σ Y.J → ℂ, (∀ K : Subgroup (GAd σ (c • Y.J.map σ)), (∀ x ∈ K, (toGAd hσ Y.J hc).symm x ∈ KInf σ Y B.emb) →
        IsAutOn σ (c • Y.J.map σ) ((unip σ Y P).map (toGAd hσ Y.J hc).toMonoidHom) K (fun x => fa ((toGAd hσ Y.J hc).symm x))) →
      ∀ h ∈ finK σ Y B.emb, (∀ h₁ : UA σ Y₁.J, ∃ m : UA σ Y.J, IsLevi (W₁ := Y₁) P 1 h₁ m) →
      ∀ g : UA σ Y₁.J → ℂ, (∀ h₁ m, IsLevi (W₁ := Y₁) P 1 h₁ m → g h₁ = fa (m * h)) →
      ∃ N : ℕ, ∀ l : List (ℝ → GAd σ (c • Y₁.J.map σ)), (∀ γ ∈ l, IsRealLine σ (c • Y₁.J.map σ) γ) →
        ∃ C : ℝ, ∀ x, ‖l.foldr lineDer (fun x => g ((toGAd hσ Y₁.J hc).symm x)) x‖ ≤ C * (height σ (c • Y₁.J.map σ) x : ℝ) ^ N := by
  intro F E _ _ _ _ _ σ hσ B hB n n₁ Y Y₁ P hsk hP c hc _ fa hfa h _ _ g hg
  have hd : Y₁.J.det ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact GlobalTheory.LeviUniqueCartan.det_ne_zero_of_isCartan _ _ _ (hP.2.2.2.2.2.2.2 w)
  have hH := GlobalTheory.ThK.GLTwo.IsIsoPlane.isHypPlane hP
  obtain ⟨M₀, -, hM₀, -⟩ := hH.exists_leviHom hσ hsk hd
  obtain ⟨π, p1, p2, p3⟩ := exists_proj hσ hH hsk hd
  obtain ⟨q2, q3⟩ := gram_rel hσ hsk (hH.skew hσ hsk) p2 c
  obtain ⟨N, hN⟩ := (hfa ⊥ fun x hx => by
    rw [Subgroup.mem_bot.1 hx, map_one]; exact one_mem_kInf Y B.emb).growth
  obtain ⟨M, m1, m2, m3⟩ := exists_hom_move hσ Y.J Y₁.J hc M₀
  refine ⟨N, fun l hl => ?_⟩
  have hgf : (fun x => g ((toGAd hσ Y₁.J hc).symm x)) = fun x => fa ((toGAd hσ Y.J hc).symm (M x * toGAd hσ Y.J hc h)) :=
    funext fun x => by rw [hg _ _ (hM₀ _), map_mul, m1, MulEquiv.symm_apply_apply]
  have hM : ∀ x, (matHom _ σ _ (M x)).1 =
      adMat F (1 - P.ι * π) + adMat F P.ι * (matHom _ σ _ x).1 * adMat F π := fun x => by
    rw [m2, m3, p3 _ _ (hM₀ _)]
    rfl
  rw [hgf]
  exact growth_block (f := fun x => fa ((toGAd hσ Y.J hc).symm x)) hB.cm p1 q2 q3 M hM (toGAd hσ Y.J hc h) hN l hl
end GlobalTheory.ThK.DescB.GenGrowth
