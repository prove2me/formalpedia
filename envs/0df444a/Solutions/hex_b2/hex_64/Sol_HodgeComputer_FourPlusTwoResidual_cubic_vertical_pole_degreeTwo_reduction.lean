-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.cubic_vertical_pole_degreeTwo_reduction
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:51:47.430846+00:00
-- url     : https://prove2.me/submissions/06a82e08-6a8c-4a61-9838-368e7363e7f0

import Definitions.hex_c7.hex_8c.Def_HodgeComputerFourPlusTwoRationalCurrent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Basic

open HodgeComputer.FourPlusTwoResidual

namespace P2M_b264b0cc

open Polynomial

variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]

lemma cc_eq (δ : Fin 3 → Derivation ℚ L L) (x v : L) :
    chartCurrent δ x (Pi.single 2 v) = (2/3) * v * δ 2 x - x * δ 2 v := by
  unfold chartCurrent fieldAction fieldDivergence
  simp [Fin.sum_univ_three, Pi.single_apply]
  ring

lemma D_aeval (D : Derivation ℚ L L) (hD : ∀ c : F, D (algebraMap F L c) = 0) (y : L)
    (G : F[X]) : D (aeval y G) = aeval y (derivative G) * D y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, hD,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, map_mul, map_natCast, nsmul_eq_mul]
    ring

/-- The polynomial operator `T_k`. -/
noncomputable def Tpoly (P : F[X]) (k : ℕ) (G : F[X]) : F[X] :=
  C (2 * (k : F) + 4 / 3) * X * derivative P * G - P * G - C 2 * X * P * derivative G

lemma key (δ : Fin 3 → Derivation ℚ L L) (t : L) (ht : δ 2 t = 1)
    (hc : ∀ c : F, δ 2 (algebraMap F L c) = 0) (P : F[X]) (hp : aeval (t^2) P ≠ 0) (k : ℕ)
    (G : F[X]) :
    chartCurrent δ (aeval (t^2) P) (Pi.single 2 (t * (aeval (t^2) G / (aeval (t^2) P)^k))) =
      aeval (t^2) (Tpoly P k G) / (aeval (t^2) P)^k := by
  rw [cc_eq]
  have hDt2 : δ 2 (t^2) = 2 * t := by
    rw [Derivation.leibniz_pow, ht]; simp
  have hDp : δ 2 (aeval (t^2) P) = aeval (t^2) (derivative P) * (2 * t) := by
    rw [D_aeval (δ 2) hc, hDt2]
  have hDg : δ 2 (aeval (t^2) G) = aeval (t^2) (derivative G) * (2 * t) := by
    rw [D_aeval (δ 2) hc, hDt2]
  simp only [Tpoly, map_sub, map_mul, aeval_C, aeval_X]
  rw [Derivation.leibniz, Derivation.leibniz_div, Derivation.leibniz_pow, hDp, hDg, ht]
  set p := aeval (t^2) P
  set g := aeval (t^2) G
  set p' := aeval (t^2) (derivative P)
  set g' := aeval (t^2) (derivative G)
  simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_natCast, map_ofNat, map_div₀]
  rcases k with _ | k
  · simp
    ring
  · simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

lemma X_mul_derivative_C_mul_X_pow (a : F) (i : ℕ) :
    (X : F[X]) * derivative (C a * X ^ i) = C a * C (i : F) * X ^ i := by
  rw [derivative_C_mul_X_pow]
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, map_mul, pow_succ]
    ring

lemma Tpoly_zero_monomial (P : F[X]) (a : F) (i : ℕ) :
    Tpoly P 0 (C a * X ^ i) =
      C a * (X ^ i * (C (4 / 3) * (X * derivative P) - C (1 + 2 * (i : F)) * P)) := by
  have h := X_mul_derivative_C_mul_X_pow a i
  simp only [Tpoly, Nat.cast_zero, mul_zero, zero_add]
  rw [show C (1 + 2 * (i : F)) = 1 + C 2 * C (i : F) by rw [map_add, map_mul, C_1]]
  linear_combination (-(C 2 * P)) * h

end P2M_b264b0cc

open P2M_b264b0cc Polynomial in
theorem solution :
    ∀ {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
      (δ : Fin 3 → Derivation ℚ L L) (t : L),
      δ 2 t = 1 →
      (∀ c : F, δ 2 (algebraMap F L c) = 0) →
      ∀ (P : Polynomial F),
        P.natDegree = 3 →
        Polynomial.aeval (t ^ 2) P ≠ 0 →
        IsCoprime (Polynomial.X * Polynomial.derivative P) P →
        ∀ (m : ℕ) (N : Polynomial F),
          ∃ (f_vert : L) (S_bar : Polynomial F),
            S_bar.natDegree ≤ 2 ∧
            Polynomial.aeval (t ^ 2) N / (Polynomial.aeval (t ^ 2) P) ^ m =
              HodgeComputer.FourPlusTwoResidual.chartCurrent δ (Polynomial.aeval (t ^ 2) P)
                (Pi.single 2 (t * f_vert)) +
              Polynomial.aeval (t ^ 2) S_bar ∧
            Polynomial.aeval (t ^ 2) S_bar =
              algebraMap F L (S_bar.coeff 0) +
              algebraMap F L (S_bar.coeff 1) * t ^ 2 +
              algebraMap F L (S_bar.coeff 2) * t ^ 4 := by
  intro F L _ _ _ _ _ δ t ht hc P hP hp hcop m N
  have CC_add : ∀ f1 f2 : L,
      chartCurrent δ (aeval (t ^ 2) P) (Pi.single 2 (t * (f1 + f2))) =
        chartCurrent δ (aeval (t ^ 2) P) (Pi.single 2 (t * f1)) +
          chartCurrent δ (aeval (t ^ 2) P) (Pi.single 2 (t * f2)) := by
    intro f1 f2
    simp only [cc_eq, mul_add, map_add]
    ring
  let Good : L → Prop := fun y => ∃ f : L, ∃ S : F[X], S.natDegree ≤ 2 ∧
    y = chartCurrent δ (aeval (t ^ 2) P) (Pi.single 2 (t * f)) + aeval (t ^ 2) S
  have good_add : ∀ y1 y2, Good y1 → Good y2 → Good (y1 + y2) := by
    rintro y1 y2 ⟨f1, S1, h1, rfl⟩ ⟨f2, S2, h2, rfl⟩
    refine ⟨f1 + f2, S1 + S2, ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le h1 h2)
    · rw [CC_add, map_add]; ring
  have good_cc : ∀ f, Good (chartCurrent δ (aeval (t ^ 2) P) (Pi.single 2 (t * f))) :=
    fun f => ⟨f, 0, by simp, by simp⟩
  have good_low : ∀ S : F[X], S.natDegree ≤ 2 → Good (aeval (t ^ 2) S) :=
    fun S hS => ⟨0, S, hS, by rw [cc_eq]; simp⟩
  -- base case: polynomials
  have base : ∀ N : F[X], Good (aeval (t ^ 2) N) := by
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    have hlead : P.coeff 3 ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr hP0
      rwa [leadingCoeff, hP] at this
    suffices H : ∀ d : ℕ, ∀ N : F[X], N.natDegree ≤ d → Good (aeval (t ^ 2) N) from
      fun N => H _ N le_rfl
    intro d
    induction d with
    | zero => intro N hN; exact good_low N (by omega)
    | succ d ihd =>
      intro N hN
      by_cases hd2 : d + 1 ≤ 2
      · exact good_low N (by omega)
      · obtain ⟨i, hi⟩ : ∃ i, d + 1 = i + 3 := ⟨d - 2, by omega⟩
        have h32 : (3 : F) - 2 * (i : F) ≠ 0 := by
          intro h
          have h' : ((3 : ℕ) : F) = ((2 * i : ℕ) : F) := by
            push_cast
            linear_combination h
          have := Nat.cast_injective h'
          omega
        have he0 : (3 - 2 * (i : F)) * P.coeff 3 ≠ 0 := mul_ne_zero h32 hlead
        set e : F := (3 - 2 * (i : F)) * P.coeff 3 with he
        set a : F := N.coeff (d + 1) / e with ha
        set Q : F[X] := C (4 / 3) * (X * derivative P) - C (1 + 2 * (i : F)) * P with hQdef
        have hQ : ∀ j, 3 < j → Q.coeff j = 0 := by
          intro j hj
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [hQdef, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative]
          rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j' + 1)]
          simp
        have hQ3 : Q.coeff 3 = e := by
          simp only [hQdef, coeff_sub, coeff_C_mul, coeff_derivative,
            show (3 : ℕ) = 2 + 1 from rfl, coeff_X_mul]
          rw [he]
          push_cast
          ring
        have hdeg : (N - C a * (X ^ i * Q)).natDegree ≤ d := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [coeff_sub, coeff_C_mul, coeff_X_pow_mul']
          rcases Nat.lt_or_ge (d + 1) k with hk' | hk'
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : N.natDegree < k), if_pos (by omega),
              hQ (k - i) (by omega)]
            ring
          · have hkd : k = d + 1 := by omega
            rw [hkd, if_pos (by omega), show d + 1 - i = 3 by omega, hQ3, ha,
              div_mul_cancel₀ _ he0, sub_self]
        have h1 : Good (aeval (t ^ 2) (N - Tpoly P 0 (C a * X ^ i))) :=
          ihd _ (by rw [Tpoly_zero_monomial]; exact hdeg)
        have h2 : Good (aeval (t ^ 2) (Tpoly P 0 (C a * X ^ i))) := by
          have := key δ t ht hc P hp 0 (C a * X ^ i)
          rw [pow_zero, div_one, div_one] at this
          rw [← this]
          exact good_cc _
        have h3 := good_add _ _ h1 h2
        rwa [← map_add, sub_add_cancel] at h3
  have main : ∀ m : ℕ, ∀ N : F[X], Good (aeval (t ^ 2) N / (aeval (t ^ 2) P) ^ m) := by
    intro m
    induction m with
    | zero => intro N; simpa using base N
    | succ m ih =>
      intro N
      obtain ⟨A, B, hAB⟩ := hcop
      have hc0 : (2 * ((m + 1 : ℕ) : F) + 4 / 3) ≠ 0 := by
        have h3 : (3 : F) ≠ 0 := by norm_num
        have : (2 * ((m + 1 : ℕ) : F) + 4 / 3) = ((6 * m + 10 : ℕ) : F) / 3 := by
          push_cast
          field_simp
          ring
        rw [this]
        exact div_ne_zero (by exact_mod_cast (by omega : 6 * m + 10 ≠ 0)) h3
      set c : F := 2 * ((m + 1 : ℕ) : F) + 4 / 3 with hc_def
      have hcc : C c * C c⁻¹ = (1 : F[X]) := by
        rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
      set G : F[X] := C c⁻¹ * (N * A) with hG
      set R : F[X] := N * B + G + C 2 * X * derivative G with hR
      have hid : N = Tpoly P (m + 1) G + P * R := by
        simp only [Tpoly]
        rw [← hc_def]
        linear_combination (-N) * hAB + (-(N * A * X * derivative P)) * hcc
      have hsplit : aeval (t ^ 2) N / (aeval (t ^ 2) P) ^ (m + 1) =
          aeval (t ^ 2) (Tpoly P (m + 1) G) / (aeval (t ^ 2) P) ^ (m + 1) +
            aeval (t ^ 2) R / (aeval (t ^ 2) P) ^ m := by
        conv_lhs => rw [hid]
        rw [map_add, map_mul, add_div]
        congr 1
        rw [pow_succ]
        field_simp
        ring
      rw [hsplit]
      apply good_add
      · rw [← key δ t ht hc P hp (m + 1) G]
        exact good_cc _
      · exact ih R
  obtain ⟨f, S, hS, hEq⟩ := main m N
  refine ⟨f, S, hS, hEq, ?_⟩
  rw [aeval_eq_sum_range' (n := 3) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Algebra.smul_def, zero_add, pow_zero,
    mul_one, pow_one]
  ring

