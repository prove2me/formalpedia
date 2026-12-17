-- Prove2me | solution 1 for GlobalTheory.LocalLelong.del_mul_dbar_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:05:06.081685+00:00
-- url     : https://prove2.me/submissions/f09957fa-7efb-46ab-a384-ad224bca5650

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_1b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagRationalSections
import Definitions.hex_ba.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIsometricEq
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoFlagsSineSquaredIdentity
import Theorems.hex_f2.hex_34.Thm_GlobalTheory_LocalLelong_delAt_mul_dbarAt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_2b.hex_51.Thm_GlobalTheory_CxForm_delAt_dbarAt_linear_local
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocalLelong
open Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.HermFrame (kappa)
namespace GlobalTheory.LocalLelong
theorem _root_.solution {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (f : M → ℝ) (x : A.Pt)
    {φ₁ φ₀ : V n → ℝ} {g : V n → ℂ} (hg : ContDiffAt ℂ 2 g x.crd)
    (h₁ : ContDiffAt ℝ 2 φ₁ x.crd) (h₀ : ContDiffAt ℝ 2 φ₀ x.crd)
    (e : (fun u => f (x.ch.symm u)) =ᶠ[𝓝 x.crd] fun u => ‖g u‖ ^ 2 * Real.exp (-(φ₁ u - φ₀ u))) :
    kappa • (A.del (A.fn f) x * A.dbar (A.fn f) x) = A.fn f x * (A.ddc (A.fn f) x +
      A.fn f x * ((ofValues (HermFrame.ddc φ₁ x.crd) : Alt n) - ofValues (HermFrame.ddc φ₀ x.crd))) := by
  have hc : x.crd ∈ x.ch.target := x.ch.map_source x.2
  have l₁ (v) (hv : v ∈ x.ch.target) : A.loc (A.fn f) x.1.1 =ᶠ[𝓝 v]
      fun u => algebraMap ℂ (Alt n) (f (x.ch.symm u)) := by
    filter_upwards [x.ch.open_target.mem_nhds hv] with u hu
    rw [HolAtlas.loc, dif_pos hu]
    rfl
  have l₂ : A.loc (A.dbar (A.fn f)) x.1.1 =ᶠ[𝓝 x.crd] dbarAt fun u => algebraMap ℂ (Alt n) (f (x.ch.symm u)) := by
    filter_upwards [x.ch.open_target.mem_nhds hc] with u hu
    rw [HolAtlas.loc, dif_pos hu, ← ((delAt_dbarAt_linear_local n u).2.2.2.1 _ _ (l₁ u hu)).2]
    exact congrArg (dbarAt _) (x.ch.right_inv hu)
  have key := delAt_mul_dbarAt hg h₁ h₀ e
  rw [← ((delAt_dbarAt_linear_local n _).2.2.2.1 _ _ l₂).1, ← ((delAt_dbarAt_linear_local n _).2.2.2.1 _ _ (l₁ _ hc)).1,
    ← ((delAt_dbarAt_linear_local n _).2.2.2.1 _ _ (l₁ _ hc)).2, x.ch.left_inv x.2] at key
  exact key
end GlobalTheory.LocalLelong
