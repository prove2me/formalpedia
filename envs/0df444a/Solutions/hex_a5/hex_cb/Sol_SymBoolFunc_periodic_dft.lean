-- Prove2me | solution 1 for SymBoolFunc.periodic_dft
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:15.422093+00:00
-- url     : https://prove2.me/submissions/781d8471-327e-4dc1-be19-08bbae84cb02

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

theorem periodic_mod {y : ℤ → ℂ} {Q : ℕ} (hper : ∀ k, y (k + Q) = y k) (k : ℕ) :
    y k = y ((k % Q : ℕ) : ℤ) := by
  have h : ∀ m : ℕ, y ((k % Q : ℕ) + (Q * m : ℕ) : ℤ) = y ((k % Q : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show ((k % Q : ℕ) : ℤ) + ((Q * (m + 1) : ℕ) : ℤ) =
        ((k % Q : ℕ) : ℤ) + ((Q * m : ℕ) : ℤ) + Q by push_cast; ring, hper, ih]
  have := h (k / Q)
  rwa [show ((k % Q : ℕ) : ℤ) + ((Q * (k / Q) : ℕ) : ℤ) = (k : ℤ) by
    push_cast; exact_mod_cast Nat.mod_add_div k Q] at this

/-- The discrete Fourier decomposition of a `Q`-periodic sequence on `ℕ`. -/
theorem periodic_dft__sol {y : ℤ → ℂ} {Q : ℕ} (hQ : 0 < Q) (hper : ∀ k, y (k + Q) = y k) :
    ∃ c : ℕ → ℂ, ∀ k : ℕ, y k = ∑ j ∈ range Q,
      c j * (Complex.exp (2 * Real.pi * Complex.I / Q) ^ j) ^ k := by
  set ω := Complex.exp (2 * Real.pi * Complex.I / Q) with hω
  have hprim : IsPrimitiveRoot ω Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  refine ⟨fun j ↦ (Q : ℂ)⁻¹ * ∑ m ∈ range Q, y m * (ω ^ j) ^ (Q - m), fun k ↦ ?_⟩
  have hgeom : ∀ l : ℕ, ∑ j ∈ range Q, (ω ^ l) ^ j = if Q ∣ l then (Q : ℂ) else 0 := by
    intro l
    split_ifs with h
    · rw [hprim.pow_eq_one_iff_dvd l |>.mpr h]; simp
    · have hne : ω ^ l ≠ 1 := fun h1 ↦ h ((hprim.pow_eq_one_iff_dvd l).mp h1)
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self,
        zero_div]
  have hswap : ∑ j ∈ range Q, (Q : ℂ)⁻¹ * (∑ m ∈ range Q, y m * (ω ^ j) ^ (Q - m)) *
      (ω ^ j) ^ k = (Q : ℂ)⁻¹ * ∑ m ∈ range Q, y m *
        ∑ j ∈ range Q, (ω ^ (Q - m + k)) ^ j := by
    calc ∑ j ∈ range Q, (Q : ℂ)⁻¹ * (∑ m ∈ range Q, y m * (ω ^ j) ^ (Q - m)) * (ω ^ j) ^ k
        = ∑ j ∈ range Q, ∑ m ∈ range Q, (Q : ℂ)⁻¹ * (y m * (ω ^ (Q - m + k)) ^ j) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [← pow_mul, ← pow_mul, ← pow_mul,
            show (Q - m + k) * j = j * (Q - m) + j * k by ring, pow_add]
          ring
      _ = ∑ m ∈ range Q, ∑ j ∈ range Q, (Q : ℂ)⁻¹ * (y m * (ω ^ (Q - m + k)) ^ j) := sum_comm
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [mul_sum, mul_sum]
  rw [hswap]
  simp_rw [hgeom]
  have hk : k % Q < Q := Nat.mod_lt _ hQ
  rw [sum_eq_single (k % Q)]
  · have hdvd : Q ∣ Q - k % Q + k := by
      have h1 : k % Q ≤ k := Nat.mod_le k Q
      have h2 := Nat.dvd_sub_mod (n := Q) k
      have e : Q - k % Q + k = Q + (k - k % Q) := by
        generalize k % Q = a at hk h1 ⊢
        omega
      rw [e]
      exact dvd_add dvd_rfl h2
    rw [ite_eq_left hdvd, periodic_mod hper k]
    field_simp
  · intro m hm hne
    have hnot : ¬ Q ∣ Q - m + k := by
      intro hd
      apply hne
      have hm' := mem_range.mp hm
      obtain ⟨c, hc⟩ := hd
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc; omega
        · exact h0
      have hQc : Q * c = Q * (c - 1) + Q := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right Q hc1)]
      have hk' : k = m + Q * (c - 1) := by omega
      rw [hk', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm']
    rw [ite_eq_right hnot, mul_zero]
  · intro h; exact absurd (mem_range.mpr hk) h

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.periodic_dft__sol := @SymBoolFunc.periodic_dft__sol
