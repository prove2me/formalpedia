-- Prove2me | solution 1 for GlobalTheory.FockJetBound.l1Norm_jetMap_le_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:04.141013+00:00
-- url     : https://prove2.me/submissions/a9409029-6f44-4575-92f6-5c9b7f3f1de2

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_de.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockNormExtremalVectorEqBoundedNat
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstJetOperatorNormCauchyBound
import Theorems.hex_6b.hex_b3.Thm_GlobalTheory_FockJetBound_degree_exp
import Theorems.hex_05.hex_79.Thm_GlobalTheory_FockJetBound_l1Norm_subD_le_mul_pow
import Theorems.hex_74.hex_88.Thm_GlobalTheory_FockJetBound_l1Norm_sharp_le_mul_pow
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_JetPoint_jetMap_eq_sum
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_MvPoly_l1Norm_smul_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.MvPoly
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (sharp)
open GlobalTheory.JetPoint (expL expR)
noncomputable section
open GlobalTheory GlobalTheory.FockJetBound
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.FockJetBound
theorem _root_.solution (J : (DVar ι a b →₀ ℕ) → ℂ) (n : ι → ℕ) {P : Pol ℂ ι a} {d : ℕ} (hP : (sharp n P).IsHomogeneous d)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m, m.degree = d → ‖J m‖ ≤ M) :
    l1Norm (jetMap J n P) ≤ M * (l1Norm P * (a : ℝ) ^ (∑ τ, n τ * a) * (b : ℝ) ^ d) := by
  have hsum : l1Norm (jetMap J n P) ≤ M * l1Norm (subD ℂ ι a b (sharp n P)) := by
    rw [GlobalTheory.JetPoint.jetMap_eq_sum]
    refine (l1Norm_sum_le _ _).trans ?_
    rw [l1Norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ => ?_
    refine (l1Norm_smul_le _ _).trans ?_
    rw [l1Norm_monomial]
    exact mul_le_mul_of_nonneg_right (hM _ (degree_exp hP hμ).2) (norm_nonneg _)
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  refine (l1Norm_subD_le_mul_pow hP).trans ?_
  exact mul_le_mul_of_nonneg_right (l1Norm_sharp_le_mul_pow n P) (pow_nonneg (Nat.cast_nonneg _) _)
end GlobalTheory.FockJetBound
