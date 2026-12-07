-- Prove2me | solution 1 for GlobalTheory.FockJetBound.l1Norm_sharp_le_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:08.104694+00:00
-- url     : https://prove2.me/submissions/44fbd018-7828-4bdd-84f4-38a394ba6a52

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_de.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockNormExtremalVectorEqBoundedNat
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstJetOperatorNormCauchyBound
import Theorems.hex_1e.hex_e4.Thm_GlobalTheory_FockJetBound_l1Norm_det_X_matrix_le
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_be.Thm_GlobalTheory_MvPoly_l1Norm_nonneg
import Theorems.hex_ac.hex_85.Thm_GlobalTheory_MvPoly_l1Norm_prod_pow_le
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (n : ι → ℕ) (P : Pol ℂ ι a) : l1Norm (sharp n P) ≤ l1Norm P * (a : ℝ) ^ (∑ τ, n τ * a) := by
  show l1Norm (P * ∏ τ, frDet ℂ a τ ^ n τ) ≤ _
  refine (l1Norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (l1Norm_nonneg _))
  refine (l1Norm_prod_pow_le Finset.univ (fun τ => frDet ℂ a τ) n (fun _ => (a : ℝ) ^ a)
    (fun τ _ => ?_)).trans (le_of_eq ?_)
  · exact l1Norm_det_X_matrix_le (fun p q => (τ, p, q))
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun τ _ => by ring
end GlobalTheory.FockJetBound
