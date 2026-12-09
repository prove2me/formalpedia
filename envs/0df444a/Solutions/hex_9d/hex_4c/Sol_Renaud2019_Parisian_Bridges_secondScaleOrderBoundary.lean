-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.secondScaleOrderBoundary
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:53:46.019261+00:00
-- url     : https://prove2.me/submissions/d503911f-67bc-4688-a1b1-501e5202db6e

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W Z : ℝ → ℝ) (p θ : ℝ) (hp : 0 < p) (hθ : 0 < θ)
    (hmon : Monotone W) (hW : ContinuousOn W (Ici 0))
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0))
    (hneg : ∀ x ≤ 0, Z x = Real.exp (θ*x))
    (hpos : ∀ x ≥ 0, Z x = Real.exp (θ*x) -
      p*(∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y))
    (htail : ∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y)))
    (hder : ∀ x > 0, HasDerivAt Z (θ*Z x-p*W x) x) :
    HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 ∧
    Continuous Z ∧ Monotone Z ∧ (∀ x : ℝ, 0 < Z x) := by
  let F (y : ℝ) := Real.exp (-θ*y)*W y
  have hFm : Measurable F := (by fun_prop : Measurable (fun y : ℝ => Real.exp (-θ*y))) |>.mul hmon.measurable
  have hFc : ContinuousOn F (Ici 0) :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-θ*y))).continuousOn.mul hW
  have hFTC : HasDerivWithinAt (fun x => ∫ y in (0 : ℝ)..x, F y) (F 0) (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (IntervalIntegrable.refl)
      (s := Ici 0) (t := Ioi 0) hFm.stronglyMeasurable.stronglyMeasurableAtFilter
      ((hFc 0 (by simp)).mono Ioi_subset_Ici_self)
  have hExp : HasDerivAt (fun x : ℝ => Real.exp (θ*x)) θ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul θ).exp)
  have hFactor (x : ℝ) :
      (∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) =
      Real.exp (θ*x)*(∫ y in (0 : ℝ)..x, F y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [F]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hDer0 : HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 := by
    have H := hExp.hasDerivWithinAt.mul
      ((hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℝ)).sub (hFTC.const_mul p))
    have HS : HasDerivWithinAt (fun x => Real.exp (θ*x)*(1-p*(∫ y in (0 : ℝ)..x, F y)))
        (θ-p*W 0) (Ici 0) 0 := by
      convert H using 1 <;> first | rfl | (simp [F, id] <;> ring) | ring
    exact HS.congr (fun x hx => by rw [hpos x hx, hFactor]; ring)
      (by rw [hneg 0 le_rfl]; simp)
  have hCont : Continuous Z := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hE : ContinuousAt (fun x : ℝ => Real.exp (θ*x)) x := by fun_prop
      apply hE.congr
      filter_upwards [Iio_mem_nhds hx] with y hy using (hneg y hy.le).symm
    · rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact ((by fun_prop : Continuous (fun x : ℝ => Real.exp (θ*x))).continuousWithinAt.congr
        (fun y hy => hneg y hy) (hneg 0 le_rfl)).union hDer0.continuousWithinAt
    · exact (hder x hx).continuousAt
  have hShift (x : ℝ) (hx : 0 ≤ x) :
      IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (x+y)) (Ioi 0) := by
    have hMx : MeasurePreserving (fun y : ℝ => y+x) volume volume :=
      ⟨(continuous_id.add continuous_const).measurable,by rw [map_add_right_eq_self]⟩
    have hS : (fun y : ℝ => y+x) ⁻¹' Ioi x = Ioi 0 := by ext y; simp
    have hA := (MeasurePreserving.integrableOn_comp_preimage hMx
      (Homeomorph.addRight x).measurableEmbedding).2 (hI.mono_set (Ioi_subset_Ioi hx))
    have hB : IntegrableOn (fun y : ℝ => Real.exp (θ*x)*F (y+x)) (Ioi 0) := by
      have hh : IntegrableOn (fun y : ℝ => F (y+x)) (Ioi 0) := by
        simpa only [hS, Function.comp_def] using hA
      exact hh.const_mul _
    convert hB using 1
    ext y
    dsimp [F]
    rw [← mul_assoc, ← Real.exp_add, add_comm x y]
    congr 2
    ring
  have hMon : MonotoneOn Z (Ici 0) := by
    intro a ha b hb hab
    rw [htail, htail]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (hShift a ha) (hShift b hb)
      measurableSet_Ioi (fun y _ => mul_le_mul_of_nonneg_left (hmon (add_le_add_left hab y))
        (Real.exp_pos _).le)) hp.le
  have hMono : Monotone Z := by
    intro a b hab
    by_cases hbn : b ≤ 0
    · rw [hneg a (hab.trans hbn), hneg b hbn]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hθ.le)
    · have hb : 0 ≤ b := (lt_of_not_ge hbn).le
      by_cases ha : 0 ≤ a
      · exact hMon ha hb hab
      · exact (by rw [hneg a (le_of_not_ge ha), hneg 0 le_rfl]
                  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge ha) hθ.le) :
                  Z a ≤ Z 0).trans (hMon (by simp) hb hb)
  refine ⟨hDer0,hCont,hMono,?_⟩
  intro x
  by_cases hx : x ≤ 0
  · rw [hneg x hx]
    exact Real.exp_pos _
  · exact (by rw [hneg 0 le_rfl]; exact Real.exp_pos _ : 0 < Z 0).trans_le (hMono (le_of_not_ge hx))
