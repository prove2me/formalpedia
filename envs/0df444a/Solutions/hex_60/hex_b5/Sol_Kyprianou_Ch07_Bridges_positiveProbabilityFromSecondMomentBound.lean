-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.positiveProbabilityFromSecondMomentBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:17:25.028174+00:00
-- url     : https://prove2.me/submissions/65faac6c-9477-4926-9c40-c3877f047e60

import Theorems.hex_5a.hex_76.Thm_MeasureTheory_lintegral_sq_mul_measure_ge_le
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → ENNReal) (hZ : Measurable Z) (A : Set Omega)
    (hA : ∀ w, 0<Z w → w∈A)
    (m : ENNReal) (hm : m=∫⁻ w,Z w ∂P) (hm0 : 0<m) (hmf : m<⊤)
    (C : ENNReal) (hC : 0<C) (hCf : C<⊤)
    (hsq : (∫⁻ w,Z w^2 ∂P)≤C*m^2) :
    (1/4:ENNReal)/C≤P A := by
  have hfin : (∫⁻ w,Z w ∂P)≠⊤ := by rw [← hm]; exact hmf.ne
  have h := MeasureTheory.lintegral_sq_mul_measure_ge_le P hZ hfin (1/2:NNReal)
  rw [← hm] at h
  have hc : ((1:ENNReal)-(↑(1/2:NNReal):ENNReal))^2=1/4 := by
    have e : ((1:NNReal)-1/2)^2=1/4 := by
      apply Subtype.ext
      push_cast
      norm_num [NNReal.coe_sub (by norm_num : (1/2:NNReal)≤1)]
    rw [← ENNReal.coe_one,← ENNReal.coe_sub,← ENNReal.coe_pow,e,ENNReal.coe_div (by norm_num : (4:NNReal)≠0)]
    norm_cast
  rw [hc] at h
  have hsub : {w | (↑(1/2:NNReal):ENNReal)*m≤Z w}⊆A := by
    intro w hw
    apply hA
    exact (ENNReal.mul_pos (by norm_num) hm0.ne').trans_le hw
  have he : (1/4:ENNReal)*m^2≤(C*m^2)*P A :=
    h.trans (mul_le_mul' hsq (measure_mono hsub))
  have hm2 : m^2≠0 := pow_ne_zero _ hm0.ne'
  have hm2f : m^2≠⊤ := (ENNReal.pow_lt_top hmf).ne
  have h' : (1/4:ENNReal)≤C*P A := by
    have he' : (1/4:ENNReal)*m^2≤(C*P A)*m^2 := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using he
    have hd := (ENNReal.div_le_iff hm2 hm2f).2 he'
    rwa [ENNReal.mul_div_cancel_right hm2 hm2f] at hd
  exact (ENNReal.div_le_iff hC.ne' hCf.ne).2 (by simpa [mul_comm] using h')
