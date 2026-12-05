-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.large_negative_jump_log_kernel_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:37:08.613259+00:00
-- url     : https://prove2.me/submissions/cecccc22-3e87-4251-a563-2714c16dd8b5

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem solution (b U : ℝ) (hb : 1 ≤ b) (hU : 1 ≤ U) :
    IntegrableOn (fun v : ℝ => (1 - Real.exp (-b*v)) / v) (Ioc 0 U) ∧
    (∫ v in Ioc (0 : ℝ) U, (1 - Real.exp (-b*v))/v) ≤
      1 + Real.log U + Real.log b := by
  let K := fun v : ℝ => (1 - Real.exp (-b*v))/v
  let d := b⁻¹
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hd : 0 < d := inv_pos.mpr hb₀
  have hdU : d ≤ U := (inv_le_one_of_one_le₀ hb).trans hU
  have hK (v : ℝ) (hv : 0 < v) : 0 ≤ K v ∧ K v ≤ b ∧ K v ≤ v⁻¹ := by
    have he : Real.exp (-b*v) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb₀.le) hv.le)
    have hl : -b*v + 1 ≤ Real.exp (-b*v) := Real.add_one_le_exp _
    refine ⟨div_nonneg (sub_nonneg.mpr he) hv.le, (div_le_iff₀ hv).2 ?_,?_⟩
    · linarith
    · simpa only [one_div] using
        div_le_div_of_nonneg_right (sub_le_self (1 : ℝ) (Real.exp_nonneg (-b*v))) hv.le
  have hm : Measurable K := by
    dsimp [K]
    fun_prop
  have hc (z : ℝ) (hz : 0 ≤ z) : IntegrableOn (fun _ : ℝ => b) (Ioc 0 z) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mp intervalIntegrable_const
  have hInt : IntegrableOn K (Ioc 0 U) :=
    (hc U hU₀.le).mono_nonneg hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v hv => (hK v hv.1).1))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v hv => (hK v hv.1).2.1))
  refine ⟨hInt,?_⟩
  have hL : IntegrableOn K (Ioc 0 d) := hInt.mono_set (Ioc_subset_Ioc_right hdU)
  have hR : IntegrableOn K (Ioc d U) := hInt.mono_set (Ioc_subset_Ioc_left hd.le)
  have h0 : (0 : ℝ) ∉ [[d,U]] := by rw [uIcc_of_le hdU]; exact fun h => hd.not_ge h.1
  have hi : IntegrableOn (fun v : ℝ => v⁻¹) (Ioc d U) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hdU).mp (intervalIntegrable_inv_iff.mpr (Or.inr h0))
  have hSmall := setIntegral_mono_on hL (hc d hd.le) measurableSet_Ioc
    (fun v hv => (hK v hv.1).2.1)
  have hLarge := setIntegral_mono_on hR hi measurableSet_Ioc (fun v hv => (hK v (hd.trans hv.1)).2.2)
  have hC : (∫ _ in Ioc (0 : ℝ) d, b) = 1 := by
    rw [← intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    exact inv_mul_cancel₀ hb₀.ne'
  have hV : (∫ v in Ioc d U, v⁻¹) = Real.log U + Real.log b := by
    rw [← intervalIntegral.integral_of_le hdU, integral_inv_of_pos hd hU₀,
      Real.log_div hU₀.ne' hd.ne', show Real.log d = -Real.log b from Real.log_inv b, sub_neg_eq_add]
  rw [hC] at hSmall
  rw [hV] at hLarge
  change (∫ v in Ioc (0 : ℝ) U, K v) ≤ _
  have hdis : Disjoint (Ioc 0 d) (Ioc d U) :=
    disjoint_left.2 fun v hv hv' => (not_lt_of_ge hv.2) hv'.1
  rw [← Ioc_union_Ioc_eq_Ioc hd.le hdU,
    setIntegral_union hdis measurableSet_Ioc hL hR]
  linarith
