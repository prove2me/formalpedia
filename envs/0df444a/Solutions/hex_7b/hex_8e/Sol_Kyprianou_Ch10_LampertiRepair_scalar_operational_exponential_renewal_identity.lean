-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.scalar_operational_exponential_renewal_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:20:53.673584+00:00
-- url     : https://prove2.me/submissions/d66489f4-a0e7-43ca-8f08-8db1e720c61f

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F : ℝ → ℝ) (a ψ : ℝ)
    (hM : StronglyMeasurable F) (hI : ∀ s t, IntervalIntegrable F volume s t)
    (hR : ∀ t ≥ a, F t - F a = ψ * ∫ s in a..t, F s)
    (b : ℝ) (hab : a ≤ b) :
    F b = Real.exp (ψ * (b-a)) * F a := by
  let J (t : ℝ) := ∫ s in a..t, F s
  have heq : EqOn F (fun t => F a + ψ * J t) (Ici a) := by
    intro t ht
    dsimp [J]
    linarith [hR t ht]
  have hJ : ContinuousOn J (Ici a) := by
    exact (intervalIntegral.continuous_primitive hI a).continuousOn
  have hF : ContinuousOn F (Ici a) :=
    (continuousOn_const.add (continuousOn_const.mul hJ)).congr heq
  have hD (t : ℝ) (ht : a ≤ t) : HasDerivWithinAt F (ψ * F t) (Ici t) t := by
    have H := (hF t ht).mono (Ici_subset_Ici.mpr ht)
    have D : HasDerivWithinAt J (F t) (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi t)
        (hI a t) hM.stronglyMeasurableAtFilter (H.mono Ioi_subset_Ici_self)
    exact (D.const_mul ψ |>.const_add (F a)).congr
      (heq.mono (Ici_subset_Ici.mpr ht)) (heq ht)
  let W (t : ℝ) := Real.exp (-ψ * (t-a)) * F t
  have hW : ContinuousOn W (Icc a b) := by
    have hC : Continuous (fun t : ℝ => Real.exp (-ψ * (t-a))) := by fun_prop
    exact hC.continuousOn.mul (hF.mono Icc_subset_Ici_self)
  have hW0 (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt W 0 (Ici t) t := by
    have hInner : HasDerivAt (fun s : ℝ => -ψ * (s-a)) (-ψ) t := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id t).sub_const a).const_mul (-ψ))
    have hExp := hInner.exp.hasDerivWithinAt (s := Ici t)
    have hProd := hExp.mul (hD _ ht.1)
    have hCoeff :
        Real.exp (-ψ * (t-a)) * (-ψ) * F t +
          Real.exp (-ψ * (t-a)) * (ψ * F t) = 0 := by ring
    rw [← hCoeff]
    exact hProd
  have h := constant_of_has_deriv_right_zero hW hW0 b ⟨hab,le_rfl⟩
  have h' : Real.exp (-ψ * (b-a)) * F b = F a := by simpa [W] using h
  calc
    F b = Real.exp (ψ * (b-a)) * (Real.exp (-ψ * (b-a)) * F b) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ = _ := by rw [h']
