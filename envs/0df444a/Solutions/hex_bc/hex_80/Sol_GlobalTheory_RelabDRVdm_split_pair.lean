-- Prove2me | solution 1 for GlobalTheory.RelabDRVdm.split_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:19:30.448129+00:00
-- url     : https://prove2.me/submissions/1dc80a6a-36cf-473c-8230-a765c6f2eadc

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
import Theorems.hex_73.hex_ff.Thm_GlobalTheory_RelabDRVdm_cond_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDRVdm
open Classical
variable {D : D7} (O : Setup D)
namespace GlobalTheory.RelabDRVdm
theorem _root_.solution (τ : D.what₂.Tau) (a b : Fin O.N) :
    (if (GlobalTheory.RelabDR.rootL O (τ, a)).1 = (GlobalTheory.RelabDR.rootL O (τ, b)).1 ∧
        ((GlobalTheory.RelabDR.rootL O (τ, a)).2 : ℕ) < (GlobalTheory.RelabDR.rootL O (τ, b)).2 then
      X (GlobalTheory.RelabDR.rootL O (τ, b)) - X (GlobalTheory.RelabDR.rootL O (τ, a)) else 1 :
        MvPolynomial (GlobalTheory.ShFam.Pad.Letter O.S.Dw) ℝ) = gF O τ a b * hF O τ b a := by
  rw [if_congr (cond_iff O τ a b) rfl rfl]
  unfold gF hF
  by_cases h1 : a < b ∧ (b : ℕ) < O.j <;> by_cases h2 : b < a ∧ O.j ≤ (b : ℕ)
  · exact absurd (h1.1.trans h2.1) (lt_irrefl _)
  · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, mul_one]
  · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, one_mul]
  · rw [if_neg (by tauto), if_neg h1, if_neg h2, mul_one]
end GlobalTheory.RelabDRVdm
