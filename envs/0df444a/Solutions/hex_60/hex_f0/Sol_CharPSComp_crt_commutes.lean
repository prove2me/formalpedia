-- Prove2me | solution 1 for CharPSComp.crt_commutes
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:13:56.853244+00:00
-- url     : https://prove2.me/submissions/3e318797-8399-4bac-adc8-9650a31b322c

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J
import Definitions.hex_39.hex_29.Def_CharPSComp_crtIdem
import Theorems.hex_06.hex_31.Thm_CharPSComp_crt_components

open Polynomial

open CharPSComp

theorem P2M_60f07858_comp {R : Type*} [CommRing R] (e : R) (he : e * e = e) (f g : R[X]) :
    (C e * f).comp (C e * g) = C e * f.comp g := by
  have hCC : C e * C e = C e := by rw [← C_mul, he]
  have hpow : ∀ i : ℕ, C e * (C e * g) ^ i = C e * g ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      calc C e * (C e * g) ^ (n + 1) = (C e * (C e * g) ^ n) * (C e * g) := by ring
        _ = (C e * C e) * (g ^ n * g) := by rw [ih]; ring
        _ = C e * g ^ (n + 1) := by rw [hCC]; ring
  rw [mul_comp, C_comp, comp_eq_sum_left, comp_eq_sum_left, Polynomial.sum, Polynomial.sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc C e * (C (f.coeff i) * (C e * g) ^ i) = C (f.coeff i) * (C e * (C e * g) ^ i) := by ring
    _ = C (f.coeff i) * (C e * g ^ i) := by rw [hpow]
    _ = C e * (C (f.coeff i) * g ^ i) := by ring

theorem P2M_60f07858_trunc {R : Type*} [CommRing R] (e : R) (n : ℕ) (P : R[X]) :
    trunc n (C e * P) = C e * trunc n P := by
  simp only [trunc, coeff_C_mul, Finset.mul_sum, C_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem solution {R : Type*} [CommRing R] (c : ℕ) (hc : 2 ≤ c) [CharP R c] (u : ℕ → ℤ)
    (hu : ∀ p ∈ c.primeFactors,
      (((c / ppart c p : ℕ) : ℤ) * u p) ≡ 1 [ZMOD (ppart c p : ℤ)])
    (f g : R[X]) (n : ℕ) :
    (∀ p ∈ c.primeFactors,
        trunc n ((C (crtIdem R c p (u p)) * f).comp (C (crtIdem R c p (u p)) * g))
          = C (crtIdem R c p (u p)) * trunc n (f.comp g)) ∧
      ∑ p ∈ c.primeFactors, C (crtIdem R c p (u p)) * trunc n (f.comp g) = trunc n (f.comp g) := by
  obtain ⟨_, hsum, hidem, _, _, _⟩ := CharPSComp.crt_components (R := R) c hc u hu
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [P2M_60f07858_comp _ (by rw [← sq]; exact hidem p hp), P2M_60f07858_trunc]
  · rw [← Finset.sum_mul, ← map_sum, hsum, map_one, one_mul]
