-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertFiniteRatioForcesInfiniteNegativeActivity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:54:38.426939+00:00
-- url     : https://prove2.me/submissions/5df5db9f-545a-487d-8da7-9655d7e05a70

import Theorems.hex_2e.hex_58.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroDriftCP
import Theorems.hex_d7.hex_c1.Thm_levy_foundations_finiteTail
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Finite Bertoin ratio for a noncompound zero-drift BV process forces infinite negative activity. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hDrift : b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hRatio : (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x /
      (∫⁻ y in Ioo (0 : Real) x, nu (Iio (-y)) ∂volume) ∂nu) < ⊤) :
    nu (Iio (0 : Real)) = ⊤ := by
  by_contra hneg
  let C := nu (Iio (0 : Real)) + 1
  have hC0 : C ≠ 0 := by simp [C]
  have hCfin : C ≠ ⊤ := (ENNReal.add_lt_top.mpr
    ⟨lt_top_iff_ne_top.mpr hneg,ENNReal.one_lt_top⟩).ne
  let D (x : Real) := ∫⁻ y in Ioo (0 : Real) x, nu (Iio (-y)) ∂volume
  have hD (x : Real) (hx : 0 < x) : D x ≤ C * ENNReal.ofReal x := by
    calc
      _ ≤ ∫⁻ _ in Ioo (0 : Real) x, C ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact (measure_mono (Iio_subset_Iio (neg_nonpos.mpr hy.1.le))).trans (le_add_right le_rfl)
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
  have hbound (x : Real) (hx : 0 < x) : C⁻¹ ≤ ENNReal.ofReal x / D x := by
    apply (ENNReal.le_div_iff_mul_le (Or.inr (ne_of_gt (ENNReal.ofReal_pos.mpr hx)))
      (Or.inr ENNReal.ofReal_ne_top)).2
    calc
      _ ≤ C⁻¹ * (C * ENNReal.ofReal x) := mul_le_mul_right (hD x hx) _
      _ = _ := ENNReal.inv_mul_cancel_left hC0 hCfin
  have hsmall : nu (Ioo (0 : Real) 1) < ⊤ := by
    have hh : C⁻¹ * nu (Ioo (0 : Real) 1) ≤
        ∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x / D x ∂nu := by
      rw [← Measure.restrict_apply_univ,← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hbound x hx.1
    have hf := hh.trans_lt hRatio
    by_contra! h
    rw [top_le_iff.mp h,ENNReal.mul_top (by simpa using hCfin)] at hf
    exact (lt_irrefl _ hf)
  have hn : ProbabilityTheory.IsLevyMeasure nu :=
    ProbabilityTheory.IsLevyMeasure.isLevyMeasure_iff.mpr ⟨hTriplet.1,hTriplet.2.1⟩
  have ht := levy_foundations_finiteTail nu (IsLevyMeasure.isLevyMeasure_iff.mp hn)
    (show (0 : Real) < 1 by norm_num)
  have htail : nu (Ici (1 : Real)) < ⊤ :=
    (measure_mono (fun x hx => hx.trans (le_abs_self x))).trans_lt ht
  have hcover : (Set.univ : Set Real) ⊆ Iio 0 ∪ {0} ∪ Ioo 0 1 ∪ Ici 1 := by
    intro x _
    rcases lt_trichotomy x 0 with h|h|h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (by simpa using h)))
    · rcases lt_or_ge x 1 with h'|h'
      · exact Or.inl (Or.inr ⟨h,h'⟩)
      · exact Or.inr h'
  have hmass : nu univ < ⊤ := by
    calc
      _ ≤ nu (Iio 0 ∪ {0} ∪ Ioo 0 1 ∪ Ici 1) := measure_mono hcover
      _ ≤ nu (Iio 0) + nu {0} + nu (Ioo 0 1) + nu (Ici 1) := by
        calc
          _ ≤ nu (Iio 0 ∪ {0} ∪ Ioo 0 1) + nu (Ici 1) := measure_union_le _ _
          _ ≤ nu (Iio 0 ∪ {0}) + nu (Ioo 0 1) + nu (Ici 1) := by gcongr; exact measure_union_le _ _
          _ ≤ _ := by gcongr; exact measure_union_le _ _
      _ < ⊤ := by
        rw [hTriplet.1,add_zero]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
          ⟨lt_top_iff_ne_top.mpr hneg,hsmall⟩,htail⟩
  exact hNonCompound (Kyprianou.Ch06.WorkerA.finiteActivityZeroDriftCP
    P X hX b sigma2 nu hTriplet hBV hDrift hmass)
