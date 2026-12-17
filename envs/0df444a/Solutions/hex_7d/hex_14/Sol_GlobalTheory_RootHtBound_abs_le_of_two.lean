-- Prove2me | solution 1 for GlobalTheory.RootHtBound.abs_le_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:52:00.293374+00:00
-- url     : https://prove2.me/submissions/d0435a00-e628-4cd4-a419-edd629ab7687

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightDualAndLinearCombStatement
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmplePullbackOfInducedHermitianBundleStatement
import Definitions.hex_6f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleSectionsAvoidClosedPointsStatement
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedBelowOffZeroLocusStatement
import Definitions.hex_7f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeight
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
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
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.ProjVar
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RootHtBound
namespace GlobalTheory.RootHtBound
theorem _root_.solution (n₁ n₂ : ℕ) (c₁ c₂ K a r : ℝ) (hK : 0 ≤ K) (e₁ : -c₁ ≤ n₁ * (K * a) + r)
    (e₂ : -c₂ ≤ n₂ * (K * a) + -r) : |r| ≤ ((max n₁ n₂ : ℕ) * K + |c₁| + |c₂|) * (|a| + 1) := by
  have hKa : 0 ≤ K * |a| := mul_nonneg hK (abs_nonneg a)
  have up (n : ℕ) (hn : n ≤ max n₁ n₂) : (n : ℝ) * (K * a) ≤ ((max n₁ n₂ : ℕ) : ℝ) * (K * |a|) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self a) hK) (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hKa)
  have u₁ := up n₂ (le_max_right _ _)
  have u₀ := up n₁ (le_max_left _ _)
  have hc₁ := neg_abs_le c₁
  have hc₂ := le_abs_self c₂
  have hc₁' := le_abs_self c₁
  have hc₂' := neg_abs_le c₂
  have hM : (0 : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
  have e : ((max n₁ n₂ : ℕ) * K + |c₁| + |c₂|) * (|a| + 1) =
      ((max n₁ n₂ : ℕ) : ℝ) * (K * |a|) + ((max n₁ n₂ : ℕ) * K) + (|c₁| + |c₂|) * |a| + |c₁| + |c₂| := by ring
  have h3 : 0 ≤ (|c₁| + |c₂|) * |a| := by positivity
  rw [e, abs_le]
  constructor <;> linarith
end GlobalTheory.RootHtBound
