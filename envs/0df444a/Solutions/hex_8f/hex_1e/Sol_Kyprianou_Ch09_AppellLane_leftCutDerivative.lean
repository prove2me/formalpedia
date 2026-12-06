-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.leftCutDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:24:34.547916+00:00
-- url     : https://prove2.me/submissions/5ae87339-f1c0-448c-b0f8-d4a1718c5501

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The left derivative of a truncated average at its cutoff depends only on
the atom at zero. All strictly positive observations drop out pointwise as
the argument approaches the cutoff. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (f : ℝ → ℝ) (z d C : ℝ) (hf : Continuous f) (hz : f z = 0)
    (hd : HasDerivAt f d z) (hC : 0 ≤ C)
    (hLip : ∀ u ∈ Icc (z - 1) z, |f u| ≤ C * |u - z|) :
    HasDerivWithinAt (fun x => ∫ w, if x + Y w < z then f (x + Y w) else 0 ∂P)
      (d * (P {w | Y w = 0}).toReal) (Iic z) z := by
  let v := fun x => ∫ w, if x + Y w < z then f (x + Y w) else 0 ∂P
  let F := fun (x : ℝ) (w : Ω) => (x - z)⁻¹ *
    (if x + Y w < z then f (x + Y w) else 0)
  let L := fun w : Ω => if Y w = 0 then d else 0
  have hvz : v z = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae (by
        filter_upwards [hY0] with w hw
        have h : ¬ z + Y w < z := by linarith
        simp [h])
      _ = _ := by simp
  have hlim : Tendsto (fun x => ∫ w, F x w ∂P) (𝓝[<] z) (𝓝 (∫ w, L w ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => C)
    · apply Eventually.of_forall
      intro x
      let g := fun y : ℝ => (x - z)⁻¹ * (if x + y < z then f (x + y) else 0)
      have hg : Measurable g := measurable_const.mul
        (Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
          (hf.measurable.comp (measurable_const.add measurable_id)) measurable_const)
      exact (hg.comp_aemeasurable hY).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        (nhdsWithin_le_nhds (s := Iio z) (a := z)) (Ioi_mem_nhds (show z - 1 < z by linarith))]
        with x hx hx'
      filter_upwards [hY0] with w hw
      by_cases hcut : x + Y w < z
      · have hx0 : x < z := hx
        have hx1 : z - 1 < x := hx'
        have hwmem : x + Y w ∈ Icc (z - 1) z := ⟨by linarith, hcut.le⟩
        have hsle : |x + Y w - z| ≤ |x - z| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hcut.le), abs_of_neg (sub_neg.mpr hx0)]
          linarith
        have hh : |f (x + Y w)| ≤ C * |x - z| :=
          (hLip _ hwmem).trans (mul_le_mul_of_nonneg_left hsle hC)
        have hn : |x - z| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hx0.ne)
        calc
          ‖F x w‖ = |x - z|⁻¹ * |f (x + Y w)| := by
            simp [F, hcut, Real.norm_eq_abs]
          _ ≤ |x - z|⁻¹ * (C * |x - z|) :=
            mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))
          _ = C := by field_simp
      · simpa [F, hcut] using hC
    · exact integrable_const C
    · filter_upwards [hY0] with w hw
      by_cases hy : Y w = 0
      · have hd' : HasDerivWithinAt f d (Iio z) z := hd.hasDerivWithinAt
        have hh := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio z) (by simp)).mp hd'
        simp only [L, hy, if_true]
        apply hh.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x < z := hx
        simp [slope_def_module, F, hy, hx0, hz, smul_eq_mul]
      · have hYpos := lt_of_le_of_ne hw (Ne.symm hy)
        have he : ∀ᶠ x in 𝓝[<] z, z - Y w < x :=
          (nhdsWithin_le_nhds (s := Iio z) (a := z))
            (Ioi_mem_nhds (sub_lt_self z hYpos))
        simpa [L, hy] using (tendsto_const_nhds (x := (0 : ℝ))).congr' (he.mono fun x hx => by
          have hx' : z - Y w < x := hx
          have hcut : ¬ x + Y w < z := by linarith
          simp [F, hcut])
  have hI : (∫ w, L w ∂P) = d * (P {w | Y w = 0}).toReal := by
    let Z := hY.mk Y
    let A := {w | Z w = 0}
    have hA : MeasurableSet A := measurableSet_eq_fun hY.measurable_mk measurable_const
    have heA : P A = P {w | Y w = 0} := by
      apply measure_congr
      filter_upwards [hY.ae_eq_mk] with w hw
      change (Z w = 0) = (Y w = 0)
      rw [hw]
    calc
      _ = ∫ w, A.indicator (fun _ => d) w ∂P := integral_congr_ae (by
        filter_upwards [hY.ae_eq_mk] with w hw
        have hmem : w ∈ A ↔ Y w = 0 := by
          change Z w = 0 ↔ Y w = 0
          rw [hw]
        by_cases he : Y w = 0
        · simp [L, he, Set.indicator_of_mem (hmem.mpr he)]
        · simp [L, he, Set.indicator_of_notMem (mt hmem.mp he)])
      _ = _ := by rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm,
        measureReal_def, heA]
  rw [hI] at hlim
  change HasDerivWithinAt v _ (Iic z) z
  apply HasDerivWithinAt.Iic_of_Iio
  apply (hasDerivWithinAt_iff_tendsto_slope' (s := Iio z) (by simp)).mpr
  apply hlim.congr'
  apply Eventually.of_forall
  intro x
  rw [slope_def_module, hvz, sub_zero, smul_eq_mul, ← integral_const_mul]
