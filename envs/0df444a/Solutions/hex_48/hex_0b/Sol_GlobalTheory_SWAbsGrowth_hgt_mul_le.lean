-- Prove2me | solution 1 for GlobalTheory.SWAbsGrowth.hgt_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:18:30.83805+00:00
-- url     : https://prove2.me/submissions/31101e31-e368-4f52-9df7-fc13f12784cd

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_b5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMapThetaIdentityAnyWeilData
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionIntegrableAndContinuous
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_2f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelHeightFinitePlaceDoublingEmbeddingLeOne
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Definitions.hex_07.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightIoLe
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_ea.hex_11.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DblVacAtInhabited
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_4f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DblApply
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalSourceActsOnOrientedThetaBySubstitution
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianTermFrameIndependent
import Definitions.hex_8d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelEisensteinDoubledThetaTermsEqLagrangianIntStatement
import Definitions.hex_21.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilLagrangianTermsAbsTsumLeHeightPoly
import Theorems.hex_f7.hex_68.Thm_GlobalTheory_SWAbsGrowth_absE_le_heightGL
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_0a.hex_07.Thm_GlobalTheory_AdelicU_height_mul_le
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_61.hex_2a.Thm_GlobalTheory_Doubling_isCompact_Khat
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7e.hex_35.Thm_GlobalTheory_Grow_exists_height_le_of_isCompact
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a6.hex_f3.Thm_GlobalTheory_SmoothForms_HeightCoset_height_mul_le
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SWAbsGrowth
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero delta)
open scoped NNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SWAbsGrowth
theorem _root_.solution (A : HSp D) (a : GL (Fin A.rank) (AE D)) (ha : IsMaj A a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : GA D (dblSp A),
      (hgt A a (x * y) : ℝ) ≤ hgt A a x * (C * GlobalTheory.Grow.height (dblSp A) y ^ (2 * A.rank)) := by
  haveI := t2Space_adeleRing' (F := D.host.F)
  have hI := GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D A a ha
  have hK := isCompact_Khat A a
  obtain ⟨C, hC⟩ := absE_le_heightGL (isCMExt_host D) A.rank
  obtain ⟨B, hB⟩ := GlobalTheory.Grow.exists_height_le_of_isCompact (dblSp A) hK
  have hB0 : 0 ≤ B := (GlobalTheory.Grow.height_pos _ _).le.trans (hB 1 (one_mem _))
  refine ⟨C * (B * B) ^ (2 * A.rank), by positivity, fun x y => ?_⟩
  obtain ⟨p, k, hk, rfl⟩ := hI x
  obtain ⟨p', k', hk', e⟩ := hI (k * y)
  have h1 : hgt A a (p * k * y) = absA D (aP A p) * absA D (aP A p') := by
    rw [mul_assoc, e, ← mul_assoc, ← Subgroup.coe_mul, hgt_mul A a _ hk', map_mul, map_mul]
  rw [h1, hgt_mul A a _ hk, NNReal.coe_mul]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 : (absA D (aP A p') : ℝ) ≤ C * GlobalTheory.Grow.height (dblSp A) p' ^ (2 * A.rank) := by
    have := hC (Formalism.L2.Theta.matHom (dblSp A) p') (aP A p') rfl
    unfold GlobalTheory.Grow.height
    exact_mod_cast this
  have h3 : GlobalTheory.Grow.height (dblSp A) p' ≤ B * B * GlobalTheory.Grow.height (dblSp A) y := by
    have e' : (p' : GA D (dblSp A)) = k * y * k'⁻¹ := by rw [e, mul_inv_cancel_right]
    have hy := (GlobalTheory.Grow.height_pos _ y).le
    calc _ = GlobalTheory.Grow.height (dblSp A) (k * y * k'⁻¹) := by rw [e']
      _ ≤ GlobalTheory.Grow.height (dblSp A) k * GlobalTheory.Grow.height (dblSp A) y * GlobalTheory.Grow.height (dblSp A) k'⁻¹ :=
        (GlobalTheory.Grow.height_mul_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (GlobalTheory.Grow.height_mul_le _ _ _) (GlobalTheory.Grow.height_pos _ _).le)
      _ ≤ B * GlobalTheory.Grow.height (dblSp A) y * B :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hB k hk) hy) (hB _ (inv_mem hk')) (GlobalTheory.Grow.height_pos _ _).le
          (by positivity)
      _ = _ := by ring
  rw [mul_assoc, ← mul_pow]
  exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (GlobalTheory.Grow.height_pos _ _).le h3 _) C.coe_nonneg)
end GlobalTheory.SWAbsGrowth
