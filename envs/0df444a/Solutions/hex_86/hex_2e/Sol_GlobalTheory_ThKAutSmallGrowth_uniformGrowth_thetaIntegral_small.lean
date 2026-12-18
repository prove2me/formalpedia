-- Prove2me | solution 1 for GlobalTheory.ThKAutSmallGrowth.uniformGrowth_thetaIntegral_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:53:24.437149+00:00
-- url     : https://prove2.me/submissions/cdf03e98-7797-4039-b40f-4fc725650f79

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAlongRealLineBoundStatement
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftPolynomialGrowthBoundStatement
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelModerateGrowth
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_0e.hex_05.Thm_Formalism_L2_Indef_IndefColsR_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7e.hex_30.Thm_GlobalTheory_T_theta_lift_along_real_line_bound
import Theorems.hex_ad.hex_9d.Thm_GlobalTheory_T_theta_lift_polynomial_growth_bound
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKAutSmallGrowth
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
namespace GlobalTheory.ThKAutSmallGrowth
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
      ∃ N : ℕ, ∀ l : List (ℝ → GAd σ (c • G.W.J.map σ)), (∀ γ ∈ l, IsRealLine σ (c • G.W.J.map σ) γ) → ∃ C : ℝ, ∀ g, ‖l.foldr lineDer (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) g‖ ≤ C * (height σ (c • G.W.J.map σ) g : ℝ) ^ N := by
  intro F E _ _ _ _ _ σ hσ B a a' G X om om' hKP hT c hc hcs Φ hΦ
  obtain ⟨N, hN⟩ := GlobalTheory.T.theta_lift_polynomial_growth_bound F E σ hσ B a a' G X om om' hKP hT c hc hcs
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨Φ₁, h1, e⟩ : ∃ Φ₁ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, l.foldr lineDer (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) =
      fun x => G.M'.I om' Φ₁ ((toGAd hσ G.W.J hc).symm x) := by
    induction l with
    | nil => exact ⟨Φ, hΦ, rfl⟩
    | cons γ l ih =>
      obtain ⟨Φ₂, h2, e2⟩ := ih (fun γ' hγ' => hl γ' (List.mem_cons_of_mem _ hγ'))
      obtain ⟨Φ₃, h3, e3⟩ := GlobalTheory.T.theta_lift_along_real_line_bound F E σ hσ B a a' G X om om' hKP hT c hc hcs Φ₂ h2 γ (hl γ List.mem_cons_self)
      exact ⟨Φ₃, h3, by rw [List.foldr_cons, e2, e3]⟩
  obtain ⟨C, hC⟩ := hN Φ₁ h1
  exact ⟨C, fun g => by rw [e]; exact hC g⟩
end GlobalTheory.ThKAutSmallGrowth
