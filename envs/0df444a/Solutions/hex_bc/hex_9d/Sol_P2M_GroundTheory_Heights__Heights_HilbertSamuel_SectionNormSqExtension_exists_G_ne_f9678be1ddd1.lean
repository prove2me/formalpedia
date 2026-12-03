-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_G_ne_f9678be1ddd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:46:37.232721+00:00
-- url     : https://prove2.me/submissions/5a345d05-831d-446f-8f70-2055e10d34f0

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Theorems.hex_66.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_homog_sum_4d2811e26ccc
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m N : ℕ} {v : Fin N → Ω}
    (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v) {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {d e : K → ℕ} {G : Fin N → MRing ι} (he : ∀ k, (e k : ℤ) = d k + m * A.a k)
    (hG : ∀ j, IsMultiHomog (G j) e) (hGy : ∀ j, aeval y (G j) = v j * aeval y (chartMon c d))
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) (hxc : ∀ k, x ⟨k, c k⟩ ≠ 0) :
    ∃ j, eval x (map (Int.castRingHom ℂ) (G j)) ≠ 0 := by
  obtain ⟨u, hu, hsum⟩ := hgen c hc
  simp only [] at hsum
  choose δ U hU hUy using fun j => exists_form_of_mem_chartRingZ y c hc (hu j)
  have hδ : ∀ j k, δ j k ≤ ∑ i, δ i k := fun j k =>
    Finset.single_le_sum (f := fun i => δ i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  set L : K → ℕ := fun k => ∑ i, δ i k with hL
  set F : MRing ι := ∑ j, U j * chartMon c (L - δ j) * G j - chartMon c (L + e) with hF
  have hFh : IsMultiHomog F (L + e) := by
    refine homog_sub (homog_sum _ fun j _ => homog_congr (homog_mul (homog_mul (hU j) (homog_chartMon c _))
      (hG j)) fun k => ?_) (homog_chartMon c _)
    have := hδ j k
    simp only [Pi.add_apply, Pi.sub_apply, hL] at this ⊢
    omega
  have hpow : ∀ k, y ⟨k, c k⟩ ^ (L k + e k) * y ⟨k, c k⟩ ^ (-((m : ℤ) * A.a k)) =
      y ⟨k, c k⟩ ^ (L k + d k) := by
    intro k
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hc k)]
    congr 1
    push_cast
    linarith [he k]
  have e1 : ∀ j, aeval y (U j * chartMon c (L - δ j) * G j) =
      (u j * (v j * ∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * A.a k)))) * ∏ k, y ⟨k, c k⟩ ^ (L k + e k) := by
    intro j
    rw [map_mul, map_mul, hUy j, hGy j, aeval_chartMon, aeval_chartMon]
    have h3 : ∀ k, y ⟨k, c k⟩ ^ δ j k * y ⟨k, c k⟩ ^ (L - δ j) k * y ⟨k, c k⟩ ^ d k =
        y ⟨k, c k⟩ ^ (-((m : ℤ) * A.a k)) * y ⟨k, c k⟩ ^ (L k + e k) := by
      intro k
      rw [mul_comm (y ⟨k, c k⟩ ^ (-((m : ℤ) * A.a k))), hpow k, ← pow_add, ← pow_add]
      congr 1
      have := hδ j k
      simp only [Pi.sub_apply, hL] at this ⊢
      omega
    calc _ = u j * v j * ∏ k, (y ⟨k, c k⟩ ^ δ j k * y ⟨k, c k⟩ ^ (L - δ j) k * y ⟨k, c k⟩ ^ d k) := by
          simp only [Finset.prod_mul_distrib]
          ring
      _ = _ := by
          rw [Finset.prod_congr rfl fun k _ => h3 k, Finset.prod_mul_distrib]
          ring
  have hFy : aeval y F = 0 := by
    rw [hF, map_sub, map_sum, Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_mul, hsum, one_mul,
      aeval_chartMon]
    simp only [Pi.add_apply, sub_self]
  have hFx := vanish hx hFh hFy
  by_contra hne
  push Not at hne
  rw [hF] at hFx
  simp only [map_sub, map_sum, map_mul, hne, mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero,
    eval_chartMon] at hFx
  exact (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hxc k)) hFx
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
