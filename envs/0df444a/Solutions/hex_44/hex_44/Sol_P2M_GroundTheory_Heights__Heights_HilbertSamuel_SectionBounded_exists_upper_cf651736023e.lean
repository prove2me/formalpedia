-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_upper_cf651736023e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:59.188726+00:00
-- url     : https://prove2.me/submissions/9ceccf8e-ff64-4cba-8df6-68bd92c56b1c

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_3b.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sub_b34a72b8a17a
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_46.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
import Theorems.hex_9f.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
import Theorems.hex_6a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d
import Theorems.hex_46.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_vanish_ad991e944a82
import Theorems.hex_9f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_chartForm_d71c34732528
import Theorems.hex_fc.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_coeffNorm_nonneg_c2b85fb1c0f0
import Theorems.hex_ea.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45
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
theorem _root_.solution (y : (Σ k, ι k) → Ω) (a : K → ℤ) (n : ℕ) {s : Ω} (hs : s ∈ chartLat y a n)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (dg dh : K → ℕ) (g h : MRing ι) (z : (Σ k, ι k) → ℂ),
      IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) = dh k + n * a k) →
      aeval y g = s * aeval y h → z ∈ mcPts (mCoordIdeal y) →
      (∀ k i, ‖z ⟨k, i⟩‖ ≤ ‖z ⟨k, c k⟩‖) → (∀ k, z ⟨k, c k⟩ ≠ 0) →
      ‖eval z (map (Int.castRingHom ℂ) g)‖ ≤
        B * ‖eval z (map (Int.castRingHom ℂ) h)‖ * ∏ k, ‖z ⟨k, c k⟩‖ ^ ((n : ℤ) * a k) := by
  obtain ⟨N, δ, G, hG, hdeg, hGv⟩ := exists_chartForm y c hc (fun k => (n : ℤ) * a k) (hs c hc)
  refine ⟨coeffNorm G, coeffNorm_nonneg G, ?_⟩
  intro dg dh g h z hg hh hd hgy hz hmax hz0
  have hr : ∀ k, ‖z ⟨k, c k⟩‖ ≠ 0 := fun k => norm_ne_zero_iff.mpr (hz0 k)
  have hΨ : IsMultiHomog (G * h - g * chartMon c N) (δ + dh) :=
    homog_sub (homog_mul hG hh) (homog_congr (homog_mul hg (homog_chartMon c N)) fun k => by
      have h1 : (δ k : ℤ) = n * a k + N k := hdeg k
      have h2 := hd k
      have : ((dg k + N k : ℕ) : ℤ) = ((δ k + dh k : ℕ) : ℤ) := by push_cast; linarith
      simp only [Pi.add_apply]
      exact_mod_cast this)
  have hΨy : aeval y (G * h - g * chartMon c N) = 0 := by
    rw [map_sub, map_mul, map_mul, hGv, hgy, aeval_chartMon]
    ring
  have hΨz := vanish hz hΨ hΨy
  simp only [map_sub, map_mul, eval_chartMon, sub_eq_zero] at hΨz
  have hPN : 0 < ∏ k, ‖z ⟨k, c k⟩‖ ^ N k :=
    Finset.prod_pos fun k _ => pow_pos (norm_pos_iff.mpr (hz0 k)) _
  have hδ : ∏ k, ‖z ⟨k, c k⟩‖ ^ δ k =
      (∏ k, ‖z ⟨k, c k⟩‖ ^ ((n : ℤ) * a k)) * ∏ k, ‖z ⟨k, c k⟩‖ ^ N k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hr k),
      show ((δ k : ℕ) : ℤ) = (n : ℤ) * a k + N k from hdeg k]
  have e1 : ‖eval z (map (Int.castRingHom ℂ) g)‖ * ∏ k, ‖z ⟨k, c k⟩‖ ^ N k =
      ‖eval z (map (Int.castRingHom ℂ) G)‖ * ‖eval z (map (Int.castRingHom ℂ) h)‖ := by
    rw [← norm_mul, hΨz, norm_mul, norm_prod]
    simp only [norm_pow]
  have key : ‖eval z (map (Int.castRingHom ℂ) g)‖ * ∏ k, ‖z ⟨k, c k⟩‖ ^ N k ≤
      (coeffNorm G * ‖eval z (map (Int.castRingHom ℂ) h)‖ * ∏ k, ‖z ⟨k, c k⟩‖ ^ ((n : ℤ) * a k)) *
        ∏ k, ‖z ⟨k, c k⟩‖ ^ N k := by
    rw [e1]
    calc _ ≤ (coeffNorm G * ∏ k, ‖z ⟨k, c k⟩‖ ^ δ k) * ‖eval z (map (Int.castRingHom ℂ) h)‖ :=
          mul_le_mul_of_nonneg_right (norm_eval_le hmax hG) (norm_nonneg _)
      _ = _ := by rw [hδ]; ring
  exact le_of_mul_le_mul_right key hPN
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
