-- Prove2me | solution 1 for GlobalTheory.TrueGeo.InducedSemiPos.smooth_psh_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:48:53.703463+00:00
-- url     : https://prove2.me/submissions/018cee31-a69b-446f-ae86-fb9521a17f6f

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_68.hex_84.Thm_GlobalTheory_ProjVar_Var_Met_smoothOn_of_cover
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a3.hex_60.Thm_GlobalTheory_ProjVar_Var_mSmooth_mPsh_iff_semiPos
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_1a.hex_8b.Thm_GlobalTheory_ProjVar_Var_smoothOn_zero
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ea.hex_75.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviV_const_mul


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
theorem _root_.solution {L : LB Y.X} {r : L.ι → Y.Fnˣ} (hp : Presents Δ L r) {φ : Weight Y.str σ L}
    (hφ : φ.IsSmooth (Y.an σ)) (t : ℝ)
    (h : ∀ i, ∀ y ∈ ptsIn Y.str σ (L.U i), Real.exp (-t) * m.h (r i) y = Real.exp (-φ.φ i y)) :
    mSmooth Y σ Δ m ∧ (mPsh Y σ Δ m 0 ↔ φ.SemiPos (Y.an σ)) := by
  have h₁ (i y) (hy : y ∈ ptsIn Y.str σ (L.U i)) : m.h (r i) y = Real.exp (t - φ.φ i y) := by
    rw [sub_eq_add_neg, Real.exp_add, ← h i y hy, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h₂ (i y) (hy : y ∈ ptsIn Y.str σ (L.U i)) : m.wt (r i) y = 1 * φ.φ i y + -t := by
    rw [Met.wt, h₁ i y hy, Real.log_exp]
    ring
  have hs : mSmooth Y σ Δ m := Met.smoothOn_of_cover isOpen_univ
    (fun y _ => by
      have hi := mem_pick φ.isLB y
      rw [Met.mem_posSet_iff (ptsIn_subset_eqnSet hp _ hi), h₁ _ y hi]
      exact Real.exp_pos _)
    (fun i => isOpen_ptsIn (L.U i)) (fun y => ⟨_, mem_pick φ.isLB y⟩) (ptsIn_subset_eqnSet hp) fun i =>
    AnRead.SmoothOn.congr (f := fun y => 1 * φ.φ i y + -t)
      (fun c => (contDiffOn_const.mul ((hφ i).mono inter_subset_right c)).add contDiffOn_const)
      fun y hy => h₂ i y hy.2
  refine ⟨hs, ?_⟩
  rw [hs.mPsh_iff_semiPos smoothOn_zero hp]
  refine forall₂_congr fun i c => forall₂_congr fun y hy => forall_congr' fun ξ => ?_
  refine iff_of_eq (congrArg (0 ≤ ·) ((AlgChart.levi_congr (c := (Y.an σ).chart c) (isOpen_ptsIn (L.U i))
    hy.1 hy.2 (g := fun z => 1 * φ.φ i z + -t) (fun z hz => (add_zero _).trans (h₂ i z hz)) ξ).trans ?_))
  refine (congrArg Complex.re (ReciprocityTheory.L2DbarEstimates.Y.leviV_const_mul (hφ.contDiffAt_two hy.1 hy.2) 1 (-t) ξ)).trans ?_
  rw [Complex.ofReal_one, one_mul]
  rfl
end GlobalTheory.TrueGeo.InducedSemiPos
