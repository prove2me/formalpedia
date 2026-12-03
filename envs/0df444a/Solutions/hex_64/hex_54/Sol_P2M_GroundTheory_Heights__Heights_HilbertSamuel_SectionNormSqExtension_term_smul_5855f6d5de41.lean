-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_term_smul_5855f6d5de41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:27:07.847563+00:00
-- url     : https://prove2.me/submissions/c6ac8fea-a6b1-4d10-9cf8-e7fa4d2bc9f0

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Theorems.hex_41.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_wt_ne_zero_3ca0dc18bfb7
import Theorems.hex_67.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_norm_ev_smul_80337ef58d9e
import Theorems.hex_1b.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Nd_smul_b711f6478a43
import Theorems.hex_66.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_norm_pow_eq_wt_5fde4cd000ab
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution {F : MRing ι} {a b : K → ℕ} (hF : IsMultiHomog F a) (t : K → ℤ)
    (hab : ∀ k, (a k : ℤ) = b k + t k) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (x : (Σ k, ι k) → ℂ) :
    ‖ev F (fun p => c p.1 * x p)‖ ^ 2 / Nd b (fun p => c p.1 * x p) =
      wt c (fun k => 2 * t k) * (‖ev F x‖ ^ 2 / Nd b x) := by
  have hw : wt c (fun k => 2 * (a k : ℤ)) = wt c (fun k => 2 * (b k : ℤ)) * wt c (fun k => 2 * t k) := by
    unfold wt
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_add₀ (norm_ne_zero_iff.mpr (hc k))]
    congr 1
    simp only [hab k]
    ring
  rw [norm_ev_smul hF, Nd_smul, prod_norm_pow_eq_wt, prod_norm_pow_eq_wt, hw, mul_assoc,
    mul_div_mul_left _ _ (wt_ne_zero hc _), mul_div_assoc]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
