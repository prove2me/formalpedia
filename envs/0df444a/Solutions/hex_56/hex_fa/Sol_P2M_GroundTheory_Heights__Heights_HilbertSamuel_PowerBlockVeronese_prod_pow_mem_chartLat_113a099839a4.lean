-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:20:50.499154+00:00
-- url     : https://prove2.me/submissions/adafab0a-04a1-48d6-9b5c-0f95784111df

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
import Theorems.hex_1d.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_chartLat_mul_18b8e6f02236
import Theorems.hex_57.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_one_mem_chartLat_f453aa7d055e
import Theorems.hex_ad.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_pow_mem_chartLat_3834fcdd9824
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {T : Type} (s : Finset T) (x : T → Ω)
    (k : T → ℕ) (m : ℕ) (h : ∀ t ∈ s, k t ≠ 0 → x t ∈ chartLat y a m) :
    ∏ t ∈ s, x t ^ k t ∈ chartLat y a (m * ∑ t ∈ s, k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_chartLat y a
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht, Nat.mul_add]
    have h1 : x t ^ k t ∈ chartLat y a (m * k t) := by
      by_cases hk : k t = 0
      · rw [hk, pow_zero, Nat.mul_zero]
        exact one_mem_chartLat y a
      · exact pow_mem_chartLat (h t (Finset.mem_insert_self t s) hk) _
    exact chartLat_mul h1 (ih fun t' ht' => h t' (Finset.mem_insert_of_mem ht'))
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
