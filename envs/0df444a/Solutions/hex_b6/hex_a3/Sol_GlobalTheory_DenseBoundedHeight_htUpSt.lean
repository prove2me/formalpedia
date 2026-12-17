-- Prove2me | solution 1 for GlobalTheory.DenseBoundedHeight.htUpSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:39.447807+00:00
-- url     : https://prove2.me/submissions/ec7bf87f-c91a-4d4a-ac64-f2cc2b8c2455

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedOfIsAlgPt
import Definitions.hex_56.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHeightBoundedBelowStatement
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseClosedPointsBoundedHeightStatement
import Definitions.hex_d0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeightStatement
import Definitions.hex_8a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleBounded
import Theorems.hex_67.hex_c9.Thm_GlobalTheory_DenseBoundedHeight_ample_bounded
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_KS_InvField_aux
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_53.hex_3d.Thm_GlobalTheory_Mean4O_OnModel_exists_baseOn
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_68.hex_06.Thm_GlobalTheory_SatLin_aux
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_T_root_height_le_abelian_height
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_ZM_OpenFamily_Covered_dense
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.DenseBoundedHeight
namespace GlobalTheory.DenseBoundedHeight
theorem _root_.solution : Hypotheses2 → HypothesesH → HtUpSt := by
  intro hP hH D O hO _ A T H h c
  obtain ⟨S, hSc, hSd, C1, hC1⟩ := ample_bounded hP hH D O hO c
  choose Cx hCx using GlobalTheory.T.root_height_le_abelian_height hP hH D O hO h.mdl c
  set M : ℝ := ∑ x, |Cx x| * (|C1| + 1) with hM
  have hb : ∀ b ∈ S, ∀ x, |(O.root0 c ∅ x).ht b| ≤ |Cx x| * (|C1| + 1) := fun b hbS x => by
    have h1 := hCx x b (hSc b hbS)
    have h2 : |(O.met.ab c).ht b| ≤ |C1| := (hC1 b hbS).trans (le_abs_self _)
    calc |(O.root0 c ∅ x).ht b| ≤ Cx x * (|(O.met.ab c).ht b| + 1) := h1
      _ ≤ |Cx x| * (|(O.met.ab c).ht b| + 1) := by gcongr; exact le_abs_self _
      _ ≤ |Cx x| * (|C1| + 1) := by gcongr
  have hP' : ∀ b ∈ S, |(O.met.ab c).ht b| ≤ max |C1| M ∧
      ∀ u : D.what₂.Tau → Fin O.N → ℝ, |O.htWt (O.root0 c ∅) u b| ≤ max |C1| M * ‖u‖ := fun b hbS => by
    refine ⟨((hC1 b hbS).trans (le_abs_self _)).trans (le_max_left _ _), fun u => ?_⟩
    show |-(∑ x, u x.1 x.2 * (O.root0 c ∅ x).ht b)| ≤ _
    rw [abs_neg]
    calc |∑ x, u x.1 x.2 * (O.root0 c ∅ x).ht b| ≤ ∑ x, |u x.1 x.2 * (O.root0 c ∅ x).ht b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, ‖u‖ * (|Cx x| * (|C1| + 1)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul]
          have hu : |u x.1 x.2| ≤ ‖u‖ := by
            have a1 : ‖u x.1 x.2‖ ≤ ‖u x.1‖ := norm_le_pi_norm (u x.1) x.2
            have a2 : ‖u x.1‖ ≤ ‖u‖ := norm_le_pi_norm u x.1
            rw [Real.norm_eq_abs] at a1
            exact a1.trans a2
          exact mul_le_mul hu (hb b hbS x) (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖u‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ max |C1| M * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨{y | GlobalTheory.ShFam.Pad.compPt O.s y = c ∧ baseOn O.Φ c y ∈ S}, ?_, max |C1| M, ?_⟩
  · refine (h.aux.dense c _).2 ⟨fun y hy => hy.1, ?_⟩
    have e : baseOn O.Φ c '' {y | GlobalTheory.ShFam.Pad.compPt O.s y = c ∧ baseOn O.Φ c y ∈ S} = S := by
      ext b
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy.2
      · intro hbS
        obtain ⟨y, hy1, hy2⟩ := OnModel.exists_baseOn c (hSc b hbS)
        exact ⟨y, ⟨hy1, hy2 ▸ hbS⟩, hy2⟩
    exact (congrArg Dense e).mpr hSd
  · rintro y ⟨hyc, hyS⟩
    have key : ∀ k, k = c → |(O.met.ab k).ht (baseOn O.Φ k y)| ≤ max |C1| M ∧
        ∀ u : D.what₂.Tau → Fin O.N → ℝ, |O.htWt (O.root0 k ∅) u (baseOn O.Φ k y)| ≤ max |C1| M * ‖u‖ := by
      rintro k rfl
      exact hP' _ hyS
    obtain ⟨k1, k2⟩ := key _ hyc
    refine ⟨?_, fun u => ?_⟩
    · exact (le_of_eq (congrArg abs (h.ht.hA y))).trans k1
    · exact (le_of_eq (congrArg abs (h.ht.h0 u y))).trans (k2 u)
end GlobalTheory.DenseBoundedHeight
