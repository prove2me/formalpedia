-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_smul_b12d06e8da6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:46.706356+00:00
-- url     : https://prove2.me/submissions/dc1ecdb7-cc49-4232-94c5-5e5716a8a8fe

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Theorems.hex_41.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_wt_ne_zero_3ca0dc18bfb7
import Theorems.hex_64.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_term_smul_5855f6d5de41
import Theorems.hex_1d.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_h_pow_smul_a7e1cfa8404a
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
theorem _root_.solution {m : ℕ} {A : HermLine ι} {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι}
    {F : Finset (MRing ι × (K → ℕ))} (he : ∀ c k, (e c k : ℤ) = d c k + m * A.a k)
    (hG : ∀ c j, IsMultiHomog (G c j) (e c)) (hF : ∀ p ∈ F, IsMultiHomog p.1 p.2)
    {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (x : (Σ k, ι k) → ℂ) :
    Sf d G A m F (fun p => c p.1 * x p) = Sf d G A m F x := by
  set lam := wt c (fun k => 2 * ((m : ℤ) * A.a k)) with hlam
  have hQ : Qf d G (fun p => c p.1 * x p) = lam * Qf d G x := by
    unfold Qf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => term_smul (hG c' j) _ (he c') hc x
  have hR : Rf d (fun p => c p.1 * x p) = Rf d x := by
    unfold Rf
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [term_smul (homog_chartMon c' (d c')) (0 : K → ℤ) (fun k => by simp) hc x]
    simp [wt]
  have hE : Ef A m F (fun p => c p.1 * x p) = lam * Ef A m F x := by
    unfold Ef
    rw [h_pow_smul A m hc x, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [term_smul (hF p hp) (0 : K → ℤ) (fun k => by simp) hc x]
    simp [wt]
  unfold Sf
  rw [hQ, hE, hR, h_pow_smul A m hc x, ← mul_add, mul_left_comm, mul_div_mul_left _ _ (wt_ne_zero hc _)]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
