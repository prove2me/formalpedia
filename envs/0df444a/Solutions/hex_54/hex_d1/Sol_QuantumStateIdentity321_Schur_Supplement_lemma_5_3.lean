-- Prove2me | solution 1 for QuantumStateIdentity321.Schur.Supplement.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:31:00.666628+00:00
-- url     : https://prove2.me/submissions/c236dacf-fbcc-483b-b2e3-d0dd5f96cd68

import Definitions.hex_d3.hex_2a.Def_QuantumStateIdentity321_Schur_Supplement_LowerBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open QuantumStateIdentity321.Schur.Supplement
open scoped BigOperators

private theorem weight_le_length {m : ℕ} (x : Fin m → Fin 2) : hammingWeight x ≤ m := by
  simpa [hammingWeight] using Finset.card_filter_le Finset.univ (fun s => x s = 1)

private theorem amplitude_by_weight (p φ : ℝ) {m : ℕ} (x : Fin m → Fin 2) :
    (∏ s, binomAmp p φ (x s)) =
      (Real.sqrt p : ℂ) ^ hammingWeight x *
        (Real.sqrt (1 - p) : ℂ) ^ (m - hammingWeight x) *
        Complex.exp ((hammingWeight x : ℂ) * ((φ : ℂ) * Complex.I)) := by
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun s => x s = 1)
  have hzero : (Finset.univ.filter (fun s : Fin m => ¬ x s = 1)).card = m - hammingWeight x := by
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    unfold hammingWeight
    omega
  calc
    _ = ∏ s : Fin m, if x s = 1 then Complex.exp ((φ : ℂ) * Complex.I) *
          (Real.sqrt p : ℂ) else (Real.sqrt (1 - p) : ℂ) := by
        apply Finset.prod_congr rfl
        intro s _
        generalize x s = b
        fin_cases b <;> simp [binomAmp]
    _ = _ := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hzero]
      change (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sqrt p : ℂ)) ^ hammingWeight x *
        (Real.sqrt (1 - p) : ℂ) ^ (m - hammingWeight x) = _
      rw [mul_pow, Complex.exp_nat_mul]
      ac_rfl

private theorem phase_integral (a b : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((((a : ℂ) - (b : ℂ)) * Complex.I) * (t : ℂ))) =
      if a = b then (2 * Real.pi : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    simp
  · have hc : ((a : ℂ) - (b : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc, if_neg h]
    have hperiod : (((a : ℂ) - (b : ℂ)) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
        (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hperiod, Complex.exp_int_mul_two_pi_mul_I]
    simp

private theorem averaged_entry (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (x y : Fin m → Fin 2) :
    phaseAveragedPower p m x y = if hammingWeight x = hammingWeight y then
      (p : ℂ) ^ hammingWeight x * (1 - (p : ℂ)) ^ (m - hammingWeight x) else 0 := by
  let amp (k : ℕ) : ℂ := (Real.sqrt p : ℂ) ^ k * (Real.sqrt (1 - p) : ℂ) ^ (m - k)
  have hintegrand (t : ℝ) :
      (∏ s, binomAmp p t (x s)) * star (∏ s, binomAmp p t (y s)) =
      (amp (hammingWeight x) * amp (hammingWeight y)) *
        Complex.exp ((((hammingWeight x : ℂ) - (hammingWeight y : ℂ)) * Complex.I) * (t : ℂ)) := by
    rw [amplitude_by_weight, amplitude_by_weight]
    change (amp (hammingWeight x) * Complex.exp ((hammingWeight x : ℂ) * ((t : ℂ) * Complex.I))) *
      (starRingEnd ℂ) (amp (hammingWeight y) *
        Complex.exp ((hammingWeight y : ℂ) * ((t : ℂ) * Complex.I))) = _
    simp only [amp, map_mul, map_pow, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_natCast, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    ring
  unfold phaseAveragedPower
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_const_mul, phase_integral]
  split_ifs with h
  · have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [← h, one_div, mul_comm (amp _ * amp _) _, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
    dsimp only [amp]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    simp only [← Complex.ofReal_mul, Real.mul_self_sqrt hp0,
      Real.mul_self_sqrt (sub_nonneg.mpr hp1), Complex.ofReal_sub, Complex.ofReal_one]
  · simp

open Matrix in
theorem solution (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    phaseAveragedPower p m =
      ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) : ℂ) •
          Matrix.vecMulVec (dicke m k) (star (dicke m k)) := by
  ext x y
  rw [averaged_entry p hp0 hp1, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (hammingWeight x)]
  · by_cases h : hammingWeight x = hammingWeight y
    · have hchoose : (m.choose (hammingWeight x) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (weight_le_length x)).ne'
      have hsqrt : (Real.sqrt (m.choose (hammingWeight x) : ℝ) : ℂ) *
          (Real.sqrt (m.choose (hammingWeight x) : ℝ) : ℂ) =
          (m.choose (hammingWeight x) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        norm_cast
      simp only [if_pos h, dicke, if_true, if_pos h.symm, Pi.star_apply,
        Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.ofReal_natCast]
      rw [← mul_inv, hsqrt]
      field_simp [hchoose]
    · simp [dicke, h, Ne.symm h]
  · intro k _ hk
    simp [dicke, Ne.symm hk]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length x)))).elim
