-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_lower_c1c230e75b6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:14.098627+00:00
-- url     : https://prove2.me/submissions/0ce1a1ad-ab34-4a42-9432-76e11739c2b3

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_3b.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sub_b34a72b8a17a
import Theorems.hex_f6.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sum_154e68654664
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_46.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
import Theorems.hex_9f.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
import Theorems.hex_6a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d
import Theorems.hex_46.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_vanish_ad991e944a82
import Theorems.hex_41.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_form_of_mem_chartRingZ_91d68050c7c5
import Theorems.hex_9f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_chartForm_d71c34732528
import Theorems.hex_fc.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_coeffNorm_nonneg_c2b85fb1c0f0
import Theorems.hex_ea.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45
import Theorems.hex_e6.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_zpow_combine_ccce44e4d91c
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
theorem _root_.solution (y : (Σ k, ι k) → Ω) (A : HermLine ι) (q : ℕ) (w : Fin q → Ω)
    (hw : ∀ j, w j ∈ chartLat y A.a 1) (hgen : KH.GeneratesOn y A.a w)
    (hsm : ∀ j, IsSmallH (mCoordIdeal y) y A 1 (w j)) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ mcPts (mCoordIdeal y), (∀ k i, ‖z ⟨k, i⟩‖ ≤ ‖z ⟨k, c k⟩‖) →
      (∀ k, z ⟨k, c k⟩ ≠ 0) → ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k ≤ M * A.h z := by
  obtain ⟨u, hu, hsum⟩ := hgen c hc
  choose δu U hU hUv using fun j => exists_form_of_mem_chartRingZ y c hc (hu j)
  have hw' : ∀ j, w j * ∏ k, y ⟨k, c k⟩ ^ (-A.a k) ∈ chartRingZ y c := fun j => by
    have := hw j c hc
    simp only [Nat.cast_one, one_mul] at this
    exact this
  choose N δw g hg hdeg hgv using fun j => exists_chartForm y c hc A.a (hw' j)
  set D : K → ℕ := fun k => ∑ j, (δu j k + δw j k) with hD
  have hle : ∀ j k, δu j k + δw j k ≤ D k := fun j k =>
    Finset.single_le_sum (f := fun j => δu j k + δw j k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  set Φ : MRing ι := chartMon c D - ∑ j, U j * g j * chartMon c (fun k => D k - (δu j k + δw j k)) with hΦ
  have hΦh : IsMultiHomog Φ D := homog_sub (homog_chartMon c D) (homog_sum _ fun j _ =>
    homog_congr (homog_mul (homog_mul (hU j) (hg j)) (homog_chartMon c _)) fun k => by
      have := hle j k
      simp only [Pi.add_apply]
      omega)
  have hterm : ∀ j, aeval y (U j * g j * chartMon c (fun k => D k - (δu j k + δw j k))) =
      u j * (w j * ∏ k, y ⟨k, c k⟩ ^ (-A.a k)) * ∏ k, y ⟨k, c k⟩ ^ D k := by
    intro j
    rw [map_mul, map_mul, hUv j, hgv j, aeval_chartMon]
    calc u j * (∏ k, y ⟨k, c k⟩ ^ δu j k) * (w j * ∏ k, y ⟨k, c k⟩ ^ N j k) *
          ∏ k, y ⟨k, c k⟩ ^ (D k - (δu j k + δw j k))
        = u j * w j * ∏ k, (y ⟨k, c k⟩ ^ δu j k * y ⟨k, c k⟩ ^ N j k *
            y ⟨k, c k⟩ ^ (D k - (δu j k + δw j k))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          ring
      _ = u j * w j * ∏ k, (y ⟨k, c k⟩ ^ (-A.a k) * y ⟨k, c k⟩ ^ D k) := by
          congr 1
          exact Finset.prod_congr rfl fun k _ => zpow_combine (hc k) (hdeg j k) (hle j k)
      _ = _ := by
          rw [Finset.prod_mul_distrib]
          ring
  have hΦy : aeval y Φ = 0 := by
    rw [hΦ, map_sub, map_sum, aeval_chartMon, Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, hsum,
      one_mul, sub_self]
  refine ⟨∑ j, coeffNorm (U j), Finset.sum_nonneg fun j _ => coeffNorm_nonneg _, ?_⟩
  intro z hz hmax hz0
  have hr : ∀ k, ‖z ⟨k, c k⟩‖ ≠ 0 := fun k => norm_ne_zero_iff.mpr (hz0 k)
  have hΦz := vanish hz hΦh hΦy
  simp only [hΦ, map_sub, map_sum, map_mul, eval_chartMon, sub_eq_zero] at hΦz
  have hbd : ∏ k, ‖z ⟨k, c k⟩‖ ^ D k ≤
      ∑ j, coeffNorm (U j) * A.h z * ∏ k, (‖z ⟨k, c k⟩‖ ^ (-A.a k) * ‖z ⟨k, c k⟩‖ ^ D k) := by
    have e0 : ∏ k, ‖z ⟨k, c k⟩‖ ^ D k = ‖∏ k, z ⟨k, c k⟩ ^ D k‖ := by
      rw [norm_prod]
      simp only [norm_pow]
    rw [e0, hΦz]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hUz := norm_eval_le hmax (hU j)
    have hgz := hsm j (δw j) (N j) (g j) (chartMon c (N j)) z (hg j) (homog_chartMon c _)
      (fun k => by rw [hdeg j k]; push_cast; ring) (by rw [hgv j, aeval_chartMon]) hz
    rw [eval_chartMon, norm_prod, pow_one] at hgz
    simp only [norm_pow] at hgz
    rw [norm_mul, norm_mul, norm_prod]
    simp only [norm_pow]
    calc _ ≤ (coeffNorm (U j) * ∏ k, ‖z ⟨k, c k⟩‖ ^ δu j k) * ((∏ k, ‖z ⟨k, c k⟩‖ ^ N j k) * A.h z) *
          ∏ k, ‖z ⟨k, c k⟩‖ ^ (D k - (δu j k + δw j k)) := by
          gcongr
          exact mul_nonneg (coeffNorm_nonneg _) (Finset.prod_nonneg fun k _ => pow_nonneg (norm_nonneg _) _)
      _ = coeffNorm (U j) * A.h z * ∏ k, (‖z ⟨k, c k⟩‖ ^ δu j k * ‖z ⟨k, c k⟩‖ ^ N j k *
            ‖z ⟨k, c k⟩‖ ^ (D k - (δu j k + δw j k))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          ring
      _ = _ := by
          congr 1
          exact Finset.prod_congr rfl fun k _ => zpow_combine (hr k) (hdeg j k) (hle j k)
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.prod_mul_distrib] at hbd
  have hPD : 0 < ∏ k, ‖z ⟨k, c k⟩‖ ^ D k :=
    Finset.prod_pos fun k _ => pow_pos (norm_pos_iff.mpr (hz0 k)) _
  have hR : 0 < ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k :=
    Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.mpr (hz0 k)) _
  have hQR : (∏ k, ‖z ⟨k, c k⟩‖ ^ (-A.a k)) * ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (hr k))]
  set M := ∑ j, coeffNorm (U j)
  set PD := ∏ k, ‖z ⟨k, c k⟩‖ ^ D k
  set Q := ∏ k, ‖z ⟨k, c k⟩‖ ^ (-A.a k)
  set R := ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k
  have h1 : 1 ≤ M * A.h z * Q := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have := mul_lt_mul_of_pos_right hlt hPD
    nlinarith
  calc R = R * 1 := (mul_one R).symm
    _ ≤ R * (M * A.h z * Q) := mul_le_mul_of_nonneg_left h1 hR.le
    _ = M * A.h z * (Q * R) := by ring
    _ = M * A.h z := by rw [hQR, mul_one]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
