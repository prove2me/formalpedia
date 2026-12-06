-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UnipCocompact.closure_radSet_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:27.503562+00:00
-- url     : https://prove2.me/submissions/da3ec86f-fb16-47b9-be32-2b9a063e72ac

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Definitions.hex_6b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentOfIsWittFrame
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_3b.hex_31.Thm_GlobalTheory_BadShare_Basic_adj_adj
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_bd.hex_51.Thm_GlobalTheory_TwoStepUnipotent_st_one
import Theorems.hex_20.hex_85.Thm_GlobalTheory_UnipFlagCore_adj_adj
import Theorems.hex_e0.hex_a7.Thm_GlobalTheory_UnipFlagCore_adj_mat
import Theorems.hex_3f.hex_6c.Thm_GlobalTheory_UnipFlagCore_adj_mul
import Theorems.hex_ab.hex_92.Thm_GlobalTheory_UnipFlagCore_exists_dual
import Theorems.hex_b2.hex_be.Thm_GlobalTheory_UnipFlagCore_fam_st
import Theorems.hex_de.hex_28.Thm_GlobalTheory_UnipFlagCore_idem_complete
import Theorems.hex_52.hex_ce.Thm_GlobalTheory_UnipFlagCore_mem_radSet_iff
import Theorems.hex_d3.hex_66.Thm_GlobalTheory_UnipFlagCore_raise_le
import Theorems.hex_5c.hex_3a.Thm_GlobalTheory_UnipFlagCore_raise_mul
import Theorems.hex_17.hex_81.Thm_GlobalTheory_UnipFlagCore_raise_st
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnipCocompact
open GlobalTheory.UnipFlagCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
namespace GlobalTheory.CompanionTheory.UnipCocompact
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) {X : Matrix (Fin n) (Fin r) E}
    (hC : LinearIndependent E Xᵀ) (h0 : cT (σ : E →+* E) X * J * X = 0) {g : HA (AF F) σ J}
    (hg : g ∈ Subgroup.closure (radSet σ J X Fin.val)) : g ∈ radSet σ J X Fin.val := by
  obtain ⟨L, hL, hLL⟩ := exists_dual hσ hJ X hC h0
  have hd : ∀ j : Fin r, (j : ℕ) < r := fun j => j.2
  have he := idem_complete hσ hJ X L hL h0 hLL
  have hs := fam_st (adj_mul hσ hJ) (adj_adj hσ hJ) (idem (F := F) X L) (Fin.val : Fin r → ℕ) r
  have h1 := GlobalTheory.TwoStepUnipotent.st_one (adj_mul hσ hJ) (adj_adj hσ hJ)
  rw [mem_radSet_iff hσ hJ X L hL h0 hLL hd]
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact (mem_radSet_iff hσ hJ X L hL h0 hLL hd x).1 hx
  | one => exact (sub_self (1 : Matrix (Fin n) (Fin n) (AF F ⊗[F] E))).symm ▸ zero_mem _
  | mul x y _ _ hx hy =>
    have e : (HA.mat _ σ J (x * y)).1 = (HA.mat _ σ J x).1 * (HA.mat _ σ J y).1 := rfl
    rw [e]
    generalize (HA.mat _ σ J x).1 = a at hx ⊢
    generalize (HA.mat _ σ J y).1 = b at hy ⊢
    have : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
    rw [this]
    exact add_mem (add_mem (raise_le 0 (raise_mul he 0 hx hy)) hx) hy
  | inv x _ hx =>
    have := raise_st (adj_mul hσ hJ) (adj_adj hσ hJ) hs 0 hx
    rwa [map_sub, adj_mat hσ hJ, h1] at this
end GlobalTheory.CompanionTheory.UnipCocompact
