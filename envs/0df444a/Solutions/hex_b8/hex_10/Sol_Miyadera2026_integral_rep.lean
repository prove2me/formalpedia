-- Prove2me | solution 1 for Miyadera2026.integral_rep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:15:49.606607+00:00
-- url     : https://prove2.me/submissions/ee1d7fb5-5eca-405a-8f86-1f352518e7b1

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Int.Interval

namespace Miyadera2026

open Finset Matrix

private theorem integralRep_coefficients (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) :
    D n i = h 0 + h 1 ∧ ∀ k, (k + 1) % 2 ≠ (n : ℤ) % 2 → h k = 0 := by
  classical
  obtain ⟨⟨N, hN⟩, hsym, hrec⟩ := hh
  have surplus_le (ε : Fin n → Bool) : surplus ε ≤ (n : ℤ) := by
    calc
      surplus ε ≤ ∑ _ : Fin n, (1 : ℤ) :=
        sum_le_sum (fun j _ => by cases ε j <;> decide)
      _ = n := by simp
  have surplus_parity (ε : Fin n → Bool) : surplus ε % 2 = (n : ℤ) % 2 := by
    have hs : (∑ j : Fin n, sgn (ε j)) ≡ (∑ _ : Fin n, (1 : ℤ)) [ZMOD 2] :=
      Int.ModEq.sum (fun j _ => by cases ε j <;> decide)
    simpa [surplus, Int.ModEq] using hs
  have coef_zero {k : ℤ} (hk : ∀ ε : Fin n → Bool, surplus ε ≠ k) : gcoef n i k = 0 := by
    simp [gcoef, hk]
  -- The recurrence telescopes in steps of two up to the given finite support.
  have tail_sum (k : ℤ) (m : ℕ) :
      h k = (∑ j ∈ range m, gcoef n i (k + 1 + 2 * (j : ℤ))) + h (k + 2 * (m : ℤ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ, add_assoc, ih]
      have hr := hrec (k + 1 + 2 * (m : ℤ))
      rw [show k + 1 + 2 * (m : ℤ) - 1 = k + 2 * (m : ℤ) by omega,
        show k + 1 + 2 * (m : ℤ) + 1 = k + 2 * ((m : ℤ) + 1) by omega] at hr
      omega
  have tail (k : ℤ) (hk : 0 ≤ k) :
      h k = ∑ j ∈ range (N + 1), gcoef n i (k + 1 + 2 * (j : ℤ)) := by
    have hlarge : (N : ℤ) < k + 2 * ((N + 1 : ℕ) : ℤ) := by omega
    simpa only [hN _ (hlarge.trans_le (le_abs_self _)), add_zero] using tail_sum k (N + 1)
  have above (k : ℤ) (hk : (n : ℤ) ≤ k) : h k = 0 := by
    rw [tail k (by omega)]
    exact sum_eq_zero (fun j _ => coef_zero (fun ε he => by have := surplus_le ε; omega))
  refine ⟨?_, fun k hp => ?_⟩
  · have grouped : D n i = ∑ k ∈ range n, gcoef n i ((k : ℤ) + 1) := by
      have hmaps (ε : Fin n → Bool) (he : ε ∈ keys n) :
          (surplus ε).toNat - 1 ∈ range n := by
        have hp := (mem_filter.mp he).2
        have hu := surplus_le ε
        rw [mem_range]
        omega
      unfold D
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl (fun k _ => ?_)
      unfold gcoef
      congr 1
      ext ε
      simp only [keys, mem_filter]
      constructor
      · rintro ⟨⟨ha, hp⟩, he⟩
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, he⟩
        exact ⟨⟨ha, by omega⟩, by omega⟩
    have telescope (m : ℕ) : (∑ k ∈ range m, gcoef n i ((k : ℤ) + 1)) =
        h 0 + h 1 - (h m + h ((m : ℤ) + 1)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, hrec, add_sub_cancel_right, Nat.cast_succ]
        ring
    simpa [telescope, above (n : ℤ) le_rfl, above ((n : ℤ) + 1) (by omega)] using grouped
  · have parity_nonneg (l : ℤ) (hl : 0 ≤ l) (hp' : (l + 1) % 2 ≠ (n : ℤ) % 2) :
        h l = 0 := by
      rw [tail l hl]
      refine sum_eq_zero (fun j _ => coef_zero (fun ε he => ?_))
      have hs := surplus_parity ε
      omega
    rcases le_or_gt 0 k with hk | hk
    · exact parity_nonneg k hk hp
    · rw [← hsym k]
      exact parity_nonneg (-k) (by omega) (by omega)

private theorem integralRep_cos_even (d : ℤ) (hd : d ≠ 0) (he : d % 2 = 0) :
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos ((d : ℝ) * θ)) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, d = 2 * m := ⟨d / 2, by omega⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hmR : (d : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
  have hright : (d : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by rw [hmR]; ring
  have hleft : (d : ℝ) * (-(Real.pi / 2)) = -(m : ℝ) * Real.pi := by rw [hmR]; ring
  rw [intervalIntegral.integral_comp_mul_left Real.cos hdR, integral_cos, hright, hleft]
  simp [← Int.cast_neg, Real.sin_int_mul_pi]

theorem _root_.solution (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) :
    (D n i : ℝ) = (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (Complex.exp (-(((if n % 2 = 0 then 1 else 0 : ℕ) : ℂ) * θ * Complex.I)) *
        ∑ k ∈ Icc (-(n : ℤ)) n, (h k : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)).re := by
  obtain ⟨hD, hparity⟩ := integralRep_coefficients n i h hh
  let t : ℕ := if n % 2 = 0 then 1 else 0
  let s : Finset ℤ := Icc (-(n : ℤ)) n
  have ht : ((t : ℤ) + 1) % 2 = (n : ℤ) % 2 := by
    by_cases he : n % 2 = 0 <;> simp [t, he] <;> omega
  have hmem : (t : ℤ) ∈ s := by
    have hn := i.isLt
    have ht01 : t = 0 ∨ t = 1 := by
      by_cases he : n % 2 = 0 <;> simp [t, he]
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hDt : D n i = h (t : ℤ) := by
    by_cases he : n % 2 = 0
    · have hz := hparity 0 (by omega)
      simpa [t, he, hz] using hD
    · have hz := hparity 1 (by omega)
      simpa [t, he, hz] using hD
  let f (k : ℤ) (θ : ℝ) := (h k : ℝ) * Real.cos (((k : ℝ) - (t : ℝ)) * θ)
  have hexpand (θ : ℝ) :
      (Complex.exp (-((t : ℂ) * θ * Complex.I)) *
        ∑ k ∈ s, (h k : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)).re =
        ∑ k ∈ s, f k θ := by
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl (fun k _ => ?_)
    have hphase : -((t : ℂ) * θ * Complex.I) + (k : ℂ) * θ * Complex.I =
        (↑(((k : ℝ) - (t : ℝ)) * θ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [mul_left_comm, ← Complex.exp_add, hphase]
    simp only [f, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hintegral : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ∑ k ∈ s, f k θ) =
      (h (t : ℤ) : ℝ) * Real.pi := by
    rw [intervalIntegral.integral_finsetSum (f := f)]
    · rw [sum_eq_single (t : ℤ)]
      · have hconst : f (t : ℤ) = fun _ => (h (t : ℤ) : ℝ) := by
          funext θ
          simp [f]
        rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
        ring
      · intro k _ hkt
        by_cases hp : (k + 1) % 2 = (n : ℤ) % 2
        · have hd : k - (t : ℤ) ≠ 0 := sub_ne_zero.mpr hkt
          have he : (k - (t : ℤ)) % 2 = 0 := by omega
          have hcast : ((k - (t : ℤ) : ℤ) : ℝ) = (k : ℝ) - (t : ℝ) := by
            simp only [Int.cast_sub, Int.cast_natCast]
          simp only [f, intervalIntegral.integral_const_mul, ← hcast,
            integralRep_cos_even _ hd he, mul_zero]
        · simp [f, hparity k hp]
      · exact fun hnot => (hnot hmem).elim
    · intro k _
      apply Continuous.intervalIntegrable
      dsimp [f]
      fun_prop
  change (D n i : ℝ) = (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
    (Complex.exp (-((t : ℂ) * θ * Complex.I)) *
      ∑ k ∈ s, (h k : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)).re
  simp_rw [hexpand, hintegral, hDt]
  field_simp [Real.pi_ne_zero]

end Miyadera2026
