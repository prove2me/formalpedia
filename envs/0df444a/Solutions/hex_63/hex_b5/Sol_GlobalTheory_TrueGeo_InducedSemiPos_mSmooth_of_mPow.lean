-- Prove2me | solution 1 for GlobalTheory.TrueGeo.InducedSemiPos.mSmooth_of_mPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:44:56.922479+00:00
-- url     : https://prove2.me/submissions/0c4c4ec7-a367-49b3-991d-ac4ea8e6a0fa

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_77.hex_31.Thm_GlobalTheory_ProjVar_Var_mPow_h
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_d1.hex_a9.Thm_GlobalTheory_ProjVar_Var_wt_mPow
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open Set Filter Topology GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedSemiPos
open Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ : Y.Dv} {m : Met Y σ Δ} {k : ℕ}
namespace GlobalTheory.TrueGeo.InducedSemiPos
theorem _root_.solution (hk : k ≠ 0) (h : mSmooth Y σ _ (mPow Y σ Δ k m)) : mSmooth Y σ Δ m := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  refine ⟨fun y hy => ?_, fun g => ?_⟩
  · have h₁ := mem_eqnSet Δ y
    have h₂ := (Met.mem_posSet_iff (CartierDiv.IsEqn.nsmul h₁ k)).1 (h.1 hy)
    rw [mPow_h h₁] at h₂
    exact lt_of_le_of_ne (m.nonneg _ _) fun e => h₂.ne' (by rw [← e, zero_pow hk])
  · refine AnRead.SmoothOn.congr (f := fun y => (k : ℝ)⁻¹ * (mPow Y σ Δ k m).wt (g ^ k) y)
      (fun c => contDiffOn_const.mul ((h.2 (g ^ k)).mono
        (fun _ hz => ⟨trivial, CartierDiv.IsEqn.nsmul hz.2 k⟩) c)) fun y hy => ?_
    rw [wt_mPow hy.2, inv_mul_cancel_left₀ hk']
end GlobalTheory.TrueGeo.InducedSemiPos
