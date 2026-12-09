-- Prove2me | solution 1 for Noba2021.Bridges.poissonFirstOrderPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:16:27.586299+00:00
-- url     : https://prove2.me/submissions/fec73ac2-e76a-4f18-a39c-3ed79f5ec592

import Theorems.hex_aa.hex_d4.Thm_Noba2021_Bridges_poissonMultipleArrivalMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (r : ℝ≥0) (f : ℕ → ℝ) (C : ℝ) (hC : 0≤C)
    (hN : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r))
    (h0 : f 0=0) (hf : ∀ n : ℕ, |f n|≤C*n) :
    |(∫ n, f n ∂poissonMeasure r)-(r:ℝ)*f 1| ≤ 2*C*(r:ℝ)^2 := by
  let μ := poissonMeasure r
  let B : Set ℕ := {n | 2≤n}
  let H (n : ℕ) := if 2≤n then (n:ℝ) else 0
  let T (n : ℕ) := B.indicator f n
  let S (n : ℕ) := ({1}:Set ℕ).indicator f n
  have hm : MeasurableSet B := MeasurableSet.of_discrete
  have hm1 : MeasurableSet ({1}:Set ℕ) := measurableSet_singleton _
  have fI : Integrable f μ := (hN.const_mul C).mono' (Measurable.of_discrete.aestronglyMeasurable)
    (Eventually.of_forall (fun n => by simpa only [Real.norm_eq_abs] using hf n))
  have hI : Integrable H μ := by
    have H' : H = B.indicator (fun n : ℕ => (n:ℝ)) := by
      classical
      funext n
      by_cases h : 2≤n <;> simp [H, B, Set.indicator, h]
    rw [H']
    exact hN.indicator hm
  have hsplit : f=S+T := by
    funext n
    change f n=S n+T n
    by_cases h : n=1
    · subst n; simp [S,T,B]
    · rcases n with _|n
      · simp [S,T,B,h0]
      · have hb : n+1∈B := by
          change 2 ≤ n+1
          omega
        have h' : n+1∉({1}:Set ℕ) := h
        rw [show S (n+1)=0 from indicator_of_notMem h' _,show T (n+1)=f (n+1) from indicator_of_mem hb _,zero_add]
  have hS : (∫ n, S n ∂μ)=Real.exp (-(r:ℝ))*(r:ℝ)*f 1 := by
    unfold S
    rw [integral_indicator hm1,integral_singleton]
    rw [measureReal_def,poissonMeasure_singleton,ENNReal.toReal_ofReal (by positivity)]
    simp [μ]
  have hExp : (∫ n, H n ∂μ)=(r:ℝ)*(1-Real.exp (-(r:ℝ))) :=
    (Noba2021.Bridges.poissonMultipleArrivalMoment r).1
  have hB (n : ℕ) : ‖T n‖≤C*H n := by
    by_cases hb : n∈B
    · have h' : 2≤n := hb
      simpa only [T,indicator_of_mem hb,H,if_pos h',Real.norm_eq_abs] using hf n
    · have h' : ¬2≤n := hb
      simp only [T,indicator_of_notMem hb,H,if_neg h',norm_zero,mul_zero,le_rfl]
  have hT := norm_integral_le_of_norm_le (f:=T) (hI.const_mul C) (Eventually.of_forall hB)
  rw [Real.norm_eq_abs,integral_const_mul,hExp] at hT
  have hE := integral_add (fI.indicator hm1) (fI.indicator hm)
  change (∫ n, (S+T) n ∂μ)=(∫ n, S n ∂μ)+∫ n, T n ∂μ at hE
  have hP : (∫ n, f n ∂μ)=Real.exp (-(r:ℝ))*(r:ℝ)*f 1+∫ n, T n ∂μ := by
    calc
      _ = ∫ n, (S+T) n ∂μ := congrArg (fun F : ℕ → ℝ => ∫ n, F n ∂μ) hsplit
      _ = _ := by rw [hE,hS]
  let R : ℝ := r
  let d := 1-Real.exp (-R)
  have hd : 0≤d := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg))
  have hd' : d≤R := by unfold d; linarith [Real.add_one_le_exp (-R)]
  have h' : |(Real.exp (-R)*R-R)*f 1| ≤ C*R*d := by
    rw [show Real.exp (-R)*R-R=-(R*d) by unfold d; ring,abs_mul,abs_neg,
      abs_of_nonneg (mul_nonneg r.coe_nonneg hd)]
    have H := mul_le_mul_of_nonneg_left (hf 1) (mul_nonneg r.coe_nonneg hd)
    simp only [Nat.cast_one,mul_one] at H
    exact H.trans_eq (by ring)
  change |(∫ n, f n ∂μ)-R*f 1| ≤ _
  rw [hP]
  change |Real.exp (-R)*R*f 1+(∫ n, T n ∂μ)-R*f 1| ≤ _
  rw [show Real.exp (-R)*R*f 1+(∫ n, T n ∂μ)-R*f 1 =
    (Real.exp (-R)*R-R)*f 1+(∫ n, T n ∂μ) by ring]
  have hT' : |∫ n, T n ∂μ| ≤ C*R*d := by unfold R d; nlinarith [hT]
  exact (abs_add_le ..).trans ((add_le_add h' hT').trans (by
    have H := mul_le_mul_of_nonneg_left hd' (mul_nonneg hC r.coe_nonneg)
    nlinarith))
