-- Prove2me | solution 1 for GlobalTheory.ShFam.MuExp.exists_bd_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:54:29.972377+00:00
-- url     : https://prove2.me/submissions/be058edf-0bdd-4055-a79a-f47312527081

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
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CxPts_compactSpace
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a9.hex_a0.Thm_GlobalTheory_IsArithVar_compactSpace
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_LieMet_IsBlockMetric_gram_posDef
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_Points_PtsOver_compactSpace
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_22.hex_70.Thm_GlobalTheory_SelfCube_quad_nonneg
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_posDef
import Theorems.hex_8b.hex_16.Thm_GlobalTheory_T_gram_bounded_by_hodge
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
theorem _root_.solution (σ : κ.c.F →+* ℂ) (hσ : Formalism.L2.PjFree.GoodEmb κ.c σ) : ∃ (C : ℝ) (k : ℕ), Bd x σ C k := by
  have : CompactSpace (CxPts (genStr s.T.Z) σ) :=
    CxPts.compactSpace σ (ProjSpace.isProjOver_pullback_snd _ s.T.Z.proj)
  have hl := GlobalTheory.T.gram_bounded_by_hodge D A N j S κ s x σ hσ
  choose U hU C k hb using hl
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun y _ => hU y
  refine ⟨∑ y ∈ t, |C y|, ∑ y ∈ t, k y, fun y hy g τ v => ?_⟩
  obtain ⟨y₀, hy₀, hyU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  have hC0 := mul_pow_le (C := C y₀) (C' := ∑ y ∈ t, |C y|) (k := k y₀) (k' := ∑ y ∈ t, k y)
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) hy₀))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hy₀) (one_le_r x σ y)
  have q0 := quad_nonneg (x.gram_posDef g τ) v
  have q1 := quad_nonneg ((x.hodge σ).pos y g τ) v
  obtain ⟨a, b⟩ := hb y₀ y hyU hy g τ v
  exact ⟨a.trans (mul_le_mul_of_nonneg_right hC0 q1), b.trans (mul_le_mul_of_nonneg_right hC0 q0)⟩
end GlobalTheory.ShFam.MuExp
