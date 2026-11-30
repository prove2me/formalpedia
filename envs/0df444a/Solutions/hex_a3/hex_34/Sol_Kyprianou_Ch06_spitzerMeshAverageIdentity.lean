-- Prove2me | solution 1 for Kyprianou.Ch06.spitzerMeshAverageIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:41:39.683106+00:00
-- url     : https://prove2.me/submissions/75b9f4a7-12af-4465-aca3-14456e6d2501

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Exact change of variables in the mesh-averaged occupation sum.
The sum is integrated over one dyadic interval of mesh sizes. -/
theorem solution (f : Real → ENNReal) (hf : Measurable f) (a : Real) (ha : 0<a) :
    (∫⁻ h in Icc a (2*a), ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h) ∂volume) =
    ∫⁻ t, (∑' n : Nat, if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
      then ENNReal.ofReal (1/(n+1:Real)^2) else 0)*f t ∂volume := by
  classical
  let g (n : Nat) (t : Real) : ENNReal :=
    if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
      then ENNReal.ofReal (1/(n+1:Real)^2) else 0
  have hg (n : Nat) : Measurable (g n) := measurable_const.ite measurableSet_Icc measurable_const
  let F (n : Nat) (h : Real) := ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)
  have hF (n : Nat) : AEMeasurable (F n) (volume.restrict (Icc a (2*a))) :=
    (measurable_const.mul (hf.comp (measurable_const_mul ((n:Real)+1)))).aemeasurable
  change (∫⁻ h in Icc a (2*a), ∑' n, F n h ∂volume) = _
  rw [lintegral_tsum hF]
  change (∑' n : Nat, ∫⁻ h in Icc a (2*a), ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h) ∂volume) =
    ∫⁻ t, (∑' n,g n t)*f t ∂volume
  simp_rw [← ENNReal.tsum_mul_right]
  have hgf (n : Nat) : AEMeasurable (fun t => g n t*f t) volume := ((hg n).mul hf).aemeasurable
  rw [lintegral_tsum hgf]
  apply tsum_congr
  intro n
  let b : Real := (n:Real)+1
  have hb : 0<b := by dsimp [b]; positivity
  let A := Icc (b*a) (b*(2*a))
  let H := A.indicator f
  have hH : Measurable H := hf.indicator measurableSet_Icc
  have hA : (fun h : Real => b*h) ⁻¹' A = Icc a (2*a) := by
    ext h
    change (b*a≤b*h ∧ b*h≤b*(2*a)) ↔ a≤h ∧ h≤2*a
    constructor
    · exact fun h => ⟨le_of_mul_le_mul_left h.1 hb,le_of_mul_le_mul_left h.2 hb⟩
    · exact fun h => ⟨mul_le_mul_of_nonneg_left h.1 hb.le,mul_le_mul_of_nonneg_left h.2 hb.le⟩
  have hscale : (∫⁻ h in Icc a (2*a), f (b*h) ∂volume) =
      ENNReal.ofReal (1/b)*(∫⁻ t in A, f t ∂volume) := by
    have he : (Icc a (2*a)).indicator (fun h : Real => f (b*h)) = fun h => H (b*h) := by
      funext h
      by_cases hh : h∈Icc a (2*a)
      · have hh' : b*h∈A := by rw [← hA] at hh; exact hh
        simp [H,Set.indicator_of_mem hh,Set.indicator_of_mem hh']
      · have hh' : b*h∉A := by rw [← hA] at hh; exact hh
        simp [H,Set.indicator_of_notMem hh,Set.indicator_of_notMem hh']
    rw [← lintegral_indicator measurableSet_Icc,he,← lintegral_map hH (measurable_const_mul b),
      Real.map_volume_mul_left (ne_of_gt hb),lintegral_smul_measure,abs_of_nonneg (inv_nonneg.mpr hb.le),one_div,← lintegral_indicator measurableSet_Icc]
    rfl
  change (∫⁻ h in Icc a (2*a), ENNReal.ofReal (1/b)*f (b*h) ∂volume) = ∫⁻ t,g n t*f t ∂volume
  have hfB : Measurable (fun h : Real => f (b*h)) := hf.comp (measurable_const_mul b)
  rw [lintegral_const_mul _ hfB,hscale]
  have he : ENNReal.ofReal (1/b)*ENNReal.ofReal (1/b)=ENNReal.ofReal (1/b^2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← mul_assoc,he]
  have hge : (fun t => g n t*f t) = A.indicator (fun t => ENNReal.ofReal (1/b^2)*f t) := by
    funext t
    by_cases ht : t∈A
    · rw [Set.indicator_of_mem ht]
      change (if t∈A then ENNReal.ofReal (1/b^2) else 0)*f t=_
      rw [if_pos ht]
    · rw [Set.indicator_of_notMem ht]
      change (if t∈A then ENNReal.ofReal (1/b^2) else 0)*f t=_
      rw [if_neg ht,zero_mul]
  rw [hge,lintegral_indicator measurableSet_Icc,lintegral_const_mul _ hf]
