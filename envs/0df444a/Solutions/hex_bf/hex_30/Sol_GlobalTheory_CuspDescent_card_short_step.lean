-- Prove2me | solution 1 for GlobalTheory.CuspDescent.card_short_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:38:44.224112+00:00
-- url     : https://prove2.me/submissions/4210e19b-e85c-4d02-b73c-27822658a908

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_58.hex_28.Thm_GlobalTheory_CuspDescent_card_le_of_class
import Theorems.hex_f4.hex_ba.Thm_GlobalTheory_CuspDescent_mul_card_le
import Theorems.hex_dc.hex_da.Thm_GlobalTheory_CuspDescent_sqLen_sub
import Theorems.hex_e1.hex_f4.Thm_GlobalTheory_CuspDescent_sqLen_smul
import Theorems.hex_77.hex_b0.Thm_GlobalTheory_CuspDescent_firstMinimumSq_le_latticeVectorSqLengthAtFrame
import Theorems.hex_79.hex_92.Thm_GlobalTheory_CuspDescent_card_short_le
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_0c.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_la1_pos_of_mem_dom
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_03.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlagSpanBounds_maj_nonneg
import Theorems.hex_0d.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicThreshold_c_pos
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_65.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_maj_nonneg
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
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
open GlobalTheory GlobalTheory.CuspDescent
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.CuspDescent
theorem _root_.solution (hF : FlowMajSt) (hr : 0 < r) {n : ℕ}
    (hn : ∀ M : ℕ, ∃ cl : X.Λ → Fin n → ZMod M, ∀ v w, cl v = cl w → ∃ u, v - w = (M : ℤ) • u)
    {δ : ℝ} (hδ : 0 < δ) (horth : ∀ x ∈ X.dom, ∀ v w : X.Λ,
      sqLen X x v < δ → sqLen X x w < δ → herm X.Gm (v : Fin r → E) w = 0)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) {ξ : X.Λ} (hξ : X.IsIso (ξ : Fin r → E))
    (hshort : 16 * ((2 * 4 ^ n : ℕ) : ℝ) ^ 2 * sqLen X x ξ < δ) {s : X.Ψ → ℂ} (hy : X.flow ξ s x ∈ X.dom)
    (hm : ∀ τ, X.maj (X.flow ξ s x) τ (Data.emb τ.1 ξ) =
      16 * ((2 * 4 ^ n : ℕ) : ℝ) ^ 2 * X.maj x τ (Data.emb τ.1 ξ)) :
    2 * {v | sqLen X (X.flow ξ s x) v < δ}.ncard ≤ {v | sqLen X x v < δ}.ncard := by
  have hK : 0 < 2 * 4 ^ n := by positivity
  have hK1 : (1 : ℝ) ≤ ((2 * 4 ^ n : ℕ) : ℝ) := by exact_mod_cast hK
  have hξ0 : ξ ≠ 0 := fun h => hξ.2.2 (congrArg Subtype.val h)
  have h0 : 0 < sqLen X x ξ := (Real.sqrt_pos.1 (AR.Inst.la1_pos_of_mem_dom X hr hx)).trans_le (firstMinimumSq_le_latticeVectorSqLengthAtFrame X hx hξ0)
  have hξ' : sqLen X (X.flow ξ s x) ξ = 16 * ((2 * 4 ^ n : ℕ) : ℝ) ^ 2 * sqLen X x ξ := by
    unfold sqLen
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hm]
    ring
  have hle : ∀ v, sqLen X (X.flow ξ s x) v < δ → sqLen X x v ≤ sqLen X (X.flow ξ s x) v := by
    intro v hv
    have h1 := horth _ hy v ξ hv (hξ' ▸ hshort)
    refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (IsotropicThreshold.c_pos X τ).le
    rw [(hF E r X).1 ξ hξ x hx s hy τ _ (by rw [hermC_emb, h1, map_zero]), hm]
    refine le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ?_)
    have h2 := MajorantOperators.maj_nonneg hx τ (Data.emb τ.1 (ξ : Fin r → E))
    exact sub_nonneg.mpr (le_mul_of_one_le_left h2 (by nlinarith))
  have h1 := mul_card_le (sqLen X x) (sqLen X (X.flow ξ s x)) (sqLen_sub X hx) (sqLen_smul X x) (sqLen_sub X hy)
    (sqLen_smul X _) δ (2 * 4 ^ n) ξ h0 hshort hξ' hK hle (card_short_le X hr hn hδ hx).1
  obtain ⟨cl, hcl⟩ := hn 4
  have h2 := (card_le_of_class (by norm_num) cl hcl (sqLen X (X.flow ξ s x)) (sqLen_sub X hy) (sqLen_smul X _) δ (δ / 4)
    (by push_cast; linarith) (card_short_le X hr hn (by positivity) hy).1).2
  calc _ ≤ 2 * (4 ^ n * {v | sqLen X (X.flow ξ s x) v < δ / 4}.ncard) := Nat.mul_le_mul_left 2 h2
    _ ≤ _ := by rwa [← mul_assoc]
end GlobalTheory.CuspDescent
