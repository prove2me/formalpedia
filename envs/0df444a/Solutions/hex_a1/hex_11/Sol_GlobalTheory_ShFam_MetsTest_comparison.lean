-- Prove2me | solution 1 for GlobalTheory.ShFam.MetsTest.comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:55.633458+00:00
-- url     : https://prove2.me/submissions/5c3c2a92-1d78-43a7-9d0a-be681a63dd7b

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
import Theorems.hex_5e.hex_a0.Thm_GlobalTheory_ShFam_MetsTest_gram_some
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f4.hex_26.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_gram_posDef
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_LieMet_IsBlockMetric_gram_posDef
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_posDef
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c5.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_gram_posDef
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TrueGeo
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetsTest
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
  {σ σ' : κ.c.F →+* ℂ} {y : CxPts (genStr s.T.Z) σ}
namespace GlobalTheory.ShFam.MetsTest
theorem _root_.solution {C : ℝ} (h : x.IsMuExp C) (hy : ¬ LiesIn y (genBd s.T.Z)) (R : ℝ)
    (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (t : D.what₂.Tau) (v : Fin (S.Dw.mult (DV.tauEmb D t)) → ℂ) :
    x.r σ y ^ (-C) * (star v ⬝ᵥ x.gram y g _ *ᵥ v).re ≤ (star v ⬝ᵥ (x.eigMetAt σ (some R)).gram y g _ *ᵥ v).re ∧
      (star v ⬝ᵥ (x.eigMetAt σ (some R)).gram y g _ *ᵥ v).re ≤ x.r σ y ^ C * (star v ⬝ᵥ x.gram y g _ *ᵥ v).re := by
  obtain ⟨h1, h2⟩ := h.2 σ y hy g _ v
  have hr : 1 ≤ x.r σ y := (Real.one_le_exp zero_le_one).trans (x.exp_le_r σ y)
  have h3 : 1 ≤ x.r σ y ^ C := Real.one_le_rpow hr h.1
  have h4 : x.r σ y ^ (-C) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.2 h.1)
  have h5 : 0 ≤ (star v ⬝ᵥ x.gram y g _ *ᵥ v).re := (Complex.nonneg_iff.1 ((x.gram_posDef g _).posSemidef.dotProduct_mulVec_nonneg v)).1
  obtain ⟨w0, w1⟩ := x.wt_mem (σ := σ) (y := y) R
  rw [gram_some, mix, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 w1) (mul_nonneg (sub_nonneg.2 h3) h5),
    mul_nonneg (sub_nonneg.2 w1) (mul_nonneg (sub_nonneg.2 h4) h5), mul_le_mul_of_nonneg_left h1 w0,
    mul_le_mul_of_nonneg_left h2 w0]
end GlobalTheory.ShFam.MetsTest
