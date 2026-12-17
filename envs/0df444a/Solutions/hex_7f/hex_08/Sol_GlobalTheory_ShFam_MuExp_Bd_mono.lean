-- Prove2me | solution 1 for GlobalTheory.ShFam.MuExp.Bd.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:24:35.881643+00:00
-- url     : https://prove2.me/submissions/ac94810e-c224-4330-bea6-d8d3b947e5e1

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_81.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodgeStatement
import Definitions.hex_d7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugatePointGramStatement
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Theorems.hex_14.hex_51.Thm_GlobalTheory_ShFam_MuExp_quad_nonneg
import Theorems.hex_f4.hex_33.Thm_GlobalTheory_ShFam_MuExp_one_le_r
import Theorems.hex_8c.hex_3a.Thm_GlobalTheory_ShFam_MuExp_mul_pow_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f4.hex_26.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_gram_posDef
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_LieMet_IsBlockMetric_gram_posDef
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_22.hex_70.Thm_GlobalTheory_SelfCube_quad_nonneg
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_posDef
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c5.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_gram_posDef
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MuExp
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
variable (x : ToroidalCompactificationData s)
namespace GlobalTheory.ShFam.MuExp
namespace Bd
theorem _root_.solution {σ : κ.c.F →+* ℂ} {C C' : ℝ} {k k' : ℕ} (h : Bd x σ C k) (hC : C ≤ C') (hC' : 0 ≤ C')
    (hk : k ≤ k') : Bd x σ C' k' := fun y hy g τ v => by
  have hC0 := mul_pow_le hC hC' hk (one_le_r x σ y)
  have q0 := quad_nonneg (x.gram_posDef g τ) v
  have q1 := quad_nonneg ((x.hodge σ).pos y g τ) v
  obtain ⟨a, b⟩ := h y hy g τ v
  exact ⟨a.trans (mul_le_mul_of_nonneg_right hC0 q1), b.trans (mul_le_mul_of_nonneg_right hC0 q0)⟩
end Bd
end GlobalTheory.ShFam.MuExp
