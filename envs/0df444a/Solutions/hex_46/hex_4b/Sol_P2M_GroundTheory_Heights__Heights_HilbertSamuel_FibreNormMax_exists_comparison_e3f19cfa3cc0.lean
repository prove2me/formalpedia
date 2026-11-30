-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_comparison_e3f19cfa3cc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:24.570939+00:00
-- url     : https://prove2.me/submissions/feb13d6b-127a-4151-8bab-3b4d58ed94b0

import Mathlib
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_2a.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormMax
import Theorems.hex_33.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_exists_lower_7419cbd357e6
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {m : ℕ} (e : K → ℕ)
    (L : Fin m → MRing ι) (hL : ∀ j, IsMultiHomog (L j) e)
    (h0 : ∀ z ∈ mcPts P, ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0)
    (a : K → ℤ) (q : ℕ) (b : K → ℕ) (hb : ∀ k, (b k : ℤ) = q * e k - a k) (i : ∀ k, ι k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ mcPts P,
      (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).h z * ‖eval z (map (Int.castRingHom ℂ) (secOf i b))‖ ≤
        C * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ ^ q := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_lower hP e L hL h0
  refine ⟨max 1 (δ⁻¹ ^ q), le_max_left _ _, fun z hz => ?_⟩
  have hn : ∀ k, 0 < ‖(fun i => z ⟨k, i⟩)‖ := fun k => by
    obtain ⟨i, hi⟩ := hz.1 k
    exact norm_pos_iff.mpr fun h => hi (congrFun h i)
  have hh0 : (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).h z = ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ a k := rfl
  have hW : ‖eval z (map (Int.castRingHom ℂ) (secOf i b))‖ ≤ ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ b k := by
    simp only [secOf, map_prod, map_pow, map_X, eval_X, norm_prod, norm_pow]
    exact Finset.prod_le_prod (fun k _ => pow_nonneg (norm_nonneg _) _) fun k _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun i => z ⟨k, i⟩) (i k)) _
  have hk : ∀ k, ‖(fun i => z ⟨k, i⟩)‖ ^ a k * ‖(fun i => z ⟨k, i⟩)‖ ^ b k =
      (‖(fun i => z ⟨k, i⟩)‖ ^ e k) ^ q := fun k => by
    rw [← zpow_natCast _ (b k), ← zpow_add₀ (hn k).ne', ← pow_mul,
      show a k + (b k : ℤ) = ((e k * q : ℕ) : ℤ) by push_cast; linarith [hb k], zpow_natCast]
  have hprod : (∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ a k) * ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ b k =
      (∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k) ^ q := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ => hk k, Finset.prod_pow]
  have hh0n : 0 ≤ ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ a k := Finset.prod_nonneg fun k _ => zpow_nonneg (norm_nonneg _) _
  have hE : ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k ≤ δ⁻¹ * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ := by
    rw [le_inv_mul_iff₀ hδ0]
    exact hδ z hz
  have hE0 : 0 ≤ ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k := Finset.prod_nonneg fun k _ => pow_nonneg (norm_nonneg _) _
  calc (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) a).h z * ‖eval z (map (Int.castRingHom ℂ) (secOf i b))‖
      ≤ (∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ a k) * ∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ b k := by
        rw [hh0]; exact mul_le_mul_of_nonneg_left hW hh0n
    _ = (∏ k, ‖(fun i => z ⟨k, i⟩)‖ ^ e k) ^ q := hprod
    _ ≤ (δ⁻¹ * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖) ^ q := pow_le_pow_left₀ hE0 hE _
    _ = δ⁻¹ ^ q * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ ^ q := mul_pow _ _ _
    _ ≤ max 1 (δ⁻¹ ^ q) * ‖fun j => eval z (map (Int.castRingHom ℂ) (L j))‖ ^ q :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormMax
