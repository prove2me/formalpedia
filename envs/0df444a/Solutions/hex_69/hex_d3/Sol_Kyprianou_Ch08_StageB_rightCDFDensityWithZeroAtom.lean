-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.rightCDFDensityWithZeroAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:52:26.990673+00:00
-- url     : https://prove2.me/submissions/321bda63-645a-4d88-a898-df8912719105

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A supported occupation measure is determined by its continuous one-sided
CDF, with the CDF value at zero retained as an atom. -/
theorem solution (U : Measure ℝ) (a : ℝ) (ha : 0 ≤ a) (F D : ℝ → ℝ)
    (hS : U (Icc (0 : ℝ) a)ᶜ = 0)
    (hF : ContinuousOn F (Icc (0 : ℝ) a))
    (hN : ∀ y ∈ Icc (0 : ℝ) a, 0 ≤ F y)
    (hC : ∀ y ∈ Icc (0 : ℝ) a, U (Iic y) = ENNReal.ofReal (F y))
    (hD : ∀ y ∈ Ioo (0 : ℝ) a, HasDerivWithinAt F (D y) (Ioi y) y) :
    U = ENNReal.ofReal (F 0) • Measure.dirac (0 : ℝ) +
      (volume.restrict (Ioo 0 a)).withDensity (fun y => ENNReal.ofReal (D y)) := by
  let R : Measure ℝ := ENNReal.ofReal (F 0) • Measure.dirac (0 : ℝ) +
    (volume.restrict (Ioo 0 a)).withDensity (fun y => ENNReal.ofReal (D y))
  have hFm : MonotoneOn F (Icc (0 : ℝ) a) := by
    intro i hi j hj hij
    have h := measure_mono (Iic_subset_Iic.mpr hij) (μ := U)
    rw [hC i hi, hC j hj] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hN j hj)).mp h
  have hDn : ∀ y ∈ Ioo (0 : ℝ) a, 0 ≤ D y := by
    intro y hy
    have hacc : AccPt y (𝓟 (Ioo y a)) := by
      rw [accPt_principal_iff_nhdsWithin, sdiff_singleton_eq_self ((show y ∉ Ioo y a from fun h => lt_irrefl y h.1))]
      rw [nhdsWithin_Ioo_eq_nhdsGT hy.2]
      infer_instance
    exact HasDerivWithinAt.nonneg_of_monotoneOn hacc ((hD y hy).mono Ioo_subset_Ioi_self)
      (hFm.mono (fun z hz => ⟨hy.1.le.trans hz.1.le, hz.2.le⟩))
  have hUV : U univ = U (Iic a) := by
    have hUu := measure_inter_conull (s := (univ : Set ℝ)) hS
    have hUa := measure_inter_conull (s := Iic a) hS
    have hEq : Iic a ∩ Icc 0 a = Icc 0 a := inter_eq_right.mpr fun _ h => h.2
    rw [univ_inter] at hUu
    rw [hEq] at hUa
    exact hUu.symm.trans hUa
  letI : IsFiniteMeasure U := ⟨by rw [hUV, hC a ⟨ha, le_rfl⟩]; exact ENNReal.ofReal_lt_top⟩
  have hR (y : ℝ) (hy : 0 ≤ y) (hya : y ≤ a) : R (Iic y) = ENNReal.ofReal (F y) := by
    have hDy : ∀ z ∈ Ioo (0 : ℝ) y, HasDerivWithinAt F (D z) (Ioi z) z :=
      fun z hz => hD z ⟨hz.1, hz.2.trans_le hya⟩
    have hDny : ∀ z ∈ Ioo (0 : ℝ) y, 0 ≤ D z := fun z hz => hDn z ⟨hz.1, hz.2.trans_le hya⟩
    have hFy := hF.mono (Icc_subset_Icc_right hya)
    have hI : IntegrableOn D (Ioc (0 : ℝ) y) :=
      intervalIntegral.integrableOn_deriv_right_of_nonneg hFy hDy hDny
    have hnon : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) y)] D := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono hDny
    have hint : (∫ z in (0 : ℝ)..y, D z) = F y - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy hFy hDy
        ⟨hI, by simp [Ioc_eq_empty_of_le hy]⟩
    have hset : volume.restrict (Iic y ∩ Ioo (0 : ℝ) a) = volume.restrict (Ioc 0 y) := by
      by_cases hh : y < a
      · congr 1
        ext z; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_lt hh⟩⟩
      · have hya' : y = a := le_antisymm hya (le_of_not_gt hh)
        subst y
        rw [inter_eq_right.mpr (show Ioo (0 : ℝ) a ⊆ Iic a from fun _ h => h.2.le), restrict_Ioo_eq_restrict_Ioc]
    have hc : (F 0) + (F y - F 0) = F y := add_sub_cancel _ _
    have hm : 0 ≤ F y - F 0 := sub_nonneg.mpr (hFm ⟨le_rfl,ha⟩ ⟨hy,hya⟩ hy)
    dsimp only [R]
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Iic y from hy), smul_eq_mul, mul_one,
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hset,
      ← ofReal_integral_eq_lintegral_ofReal hI hnon, ← intervalIntegral.integral_of_le hy, hint,
      ← ENNReal.ofReal_add (hN 0 ⟨le_rfl,ha⟩) hm, hc]
  have hRS : R (Icc (0 : ℝ) a)ᶜ = 0 := by
    dsimp only [R]
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
      withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl]
    have hz : Ioo (0 : ℝ) a ⊆ Icc 0 a := Ioo_subset_Icc_self
    have he : (Icc (0 : ℝ) a)ᶜ ∩ Ioo 0 a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz',hz''⟩
      exact hz' (hz hz'')
    simp [he, ha]
  apply Measure.ext_of_Iic U R
  intro y
  by_cases hy : y < 0
  · have he : Iic y ∩ Icc (0 : ℝ) a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz,hz'⟩
      exact hy.not_ge (hz'.1.trans hz)
    rw [← measure_inter_conull (s := Iic y) hS, ← measure_inter_conull (s := Iic y) hRS, he, measure_empty, measure_empty]
  · by_cases hya : y ≤ a
    · exact (hC y ⟨le_of_not_gt hy,hya⟩).trans (hR y (le_of_not_gt hy) hya).symm
    · have hEq : Iic y ∩ Icc (0 : ℝ) a = Iic a ∩ Icc 0 a := by
        rw [inter_eq_right.mpr (fun _ h => h.2.trans (le_of_not_ge hya)),
          inter_eq_right.mpr (fun _ h => h.2)]
      rw [← measure_inter_conull (s := Iic y) hS, ← measure_inter_conull (s := Iic y) hRS, hEq,
        measure_inter_conull hS, measure_inter_conull hRS, hC a ⟨ha,le_rfl⟩, hR a ha le_rfl]
