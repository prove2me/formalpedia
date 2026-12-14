-- Prove2me | solution 1 for IntADSat.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:09:37.306478+00:00
-- url     : https://prove2.me/submissions/d6f7a662-39ca-4c4e-a0e7-f1779ab1c5b5

import Mathlib
import Definitions.hex_4a.hex_9d.Def_QuasiPolyTrace_bin
import Definitions.hex_58.hex_60.Def_IntADSat_binomLE
import Definitions.hex_77.hex_70.Def_IntADSat_binomGE

set_option autoImplicit false

open IntADSat

namespace P2M_58ed4bd6

open QuasiPolyTrace

lemma bin_half_nat (N k : ℕ) (hk : k ≤ N) :
    bin N (k : ℤ) (1 / 2) = (N.choose k : ℝ) / 2 ^ N := by
  unfold bin
  rw [if_pos ⟨by positivity, by exact_mod_cast hk⟩, Int.toNat_natCast]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  rw [div_pow, one_pow]
  ring

lemma bin_nonneg (N : ℕ) (j : ℤ) : 0 ≤ bin N j (1 / 2) := by
  unfold bin
  split_ifs
  · positivity
  · exact le_refl 0

lemma bin_out (N : ℕ) (j : ℤ) (h : ¬ (0 ≤ j ∧ j ≤ N)) : bin N j (1 / 2) = 0 := by
  unfold bin; rw [if_neg h]

lemma binomLE_nonneg (N : ℕ) (k : ℤ) : 0 ≤ binomLE N k := by
  unfold binomLE
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact bin_nonneg _ _
  · exact le_refl 0

lemma sum_ite_eq_bin (N : ℕ) (k : ℤ) :
    ∑ i ∈ Finset.range (N + 1), (if (i : ℤ) = k then bin N i (1 / 2) else 0) =
      bin N k (1 / 2) := by
  by_cases hk : 0 ≤ k ∧ k ≤ N
  · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, (Int.toNat_of_nonneg hk.1).symm⟩
    have hk' : k' < N + 1 := by have := hk.2; omega
    simp only [Nat.cast_inj]
    rw [Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_range.mpr hk')]
  · rw [Finset.sum_eq_zero, bin_out N k hk]
    intro i hi
    rw [if_neg]
    rintro rfl
    exact hk ⟨by positivity, by simp at hi; omega⟩

lemma binomLE_succ (N : ℕ) (k : ℤ) : binomLE N k = binomLE N (k - 1) + bin N k (1 / 2) := by
  unfold binomLE
  rw [← sum_ite_eq_bin N k, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : (i : ℤ) ≤ k - 1
  · have h2 : (i : ℤ) ≤ k := by omega
    have h3 : (i : ℤ) ≠ k := by omega
    simp [h1, h2, h3]
  · by_cases h2 : (i : ℤ) = k
    · simp [h2]
    · have h3 : ¬ (i : ℤ) ≤ k := by omega
      simp [h1, h2, h3]

lemma binomLE_ge_sum (N : ℕ) (m : ℕ) : ∀ k : ℤ,
    ∑ j ∈ Finset.range m, bin N (k - j) (1 / 2) ≤ binomLE N k := by
  induction m with
  | zero => intro k; simp [binomLE_nonneg]
  | succ m ih =>
    intro k
    rw [Finset.sum_range_succ', binomLE_succ N k]
    have h1 : ∑ j ∈ Finset.range m, bin N (k - ((j + 1 : ℕ) : ℤ)) (1 / 2) =
        ∑ j ∈ Finset.range m, bin N (k - 1 - (j : ℤ)) (1 / 2) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    rw [h1]
    have := ih (k - 1)
    simp only [Nat.cast_zero, sub_zero]
    linarith

lemma choose_mono_half (N r s : ℕ) (hrs : r ≤ s) (hs : s ≤ N / 2) :
    N.choose r ≤ N.choose s := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_refl _
  | succ s hrs ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma bin_le_tail (N k m : ℕ) (hm : 1 ≤ m) (hK : k + m - 1 ≤ N / 2) :
    (m : ℝ) * bin N k (1 / 2) ≤ binomLE N ((k + m - 1 : ℕ) : ℤ) := by
  have hsum := binomLE_ge_sum N m ((k + m - 1 : ℕ) : ℤ)
  refine le_trans ?_ hsum
  have hle : ∀ j ∈ Finset.range m,
      bin N k (1 / 2) ≤ bin N (((k + m - 1 : ℕ) : ℤ) - j) (1 / 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hcast : ((k + m - 1 : ℕ) : ℤ) - (j : ℤ) = ((k + m - 1 - j : ℕ) : ℤ) := by
      omega
    have hN2 : N / 2 ≤ N := Nat.div_le_self N 2
    rw [hcast, bin_half_nat N k (by omega), bin_half_nat N (k + m - 1 - j) (by omega)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast choose_mono_half N k (k + m - 1 - j) (by omega) (by omega)
  calc (m : ℝ) * bin N k (1 / 2) = ∑ j ∈ Finset.range m, bin N k (1 / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hle

lemma bin_symm (N : ℕ) (j : ℤ) : bin N ((N : ℤ) - j) (1 / 2) = bin N j (1 / 2) := by
  by_cases hj : 0 ≤ j ∧ j ≤ N
  · obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = j' := ⟨j.toNat, (Int.toNat_of_nonneg hj.1).symm⟩
    have hj' : j' ≤ N := by exact_mod_cast hj.2
    rw [show (N : ℤ) - j' = ((N - j' : ℕ) : ℤ) by omega]
    rw [bin_half_nat N (N - j') (Nat.sub_le N j'), bin_half_nat N j' hj', Nat.choose_symm hj']
  · rw [bin_out N j hj, bin_out]
    intro h; apply hj; constructor <;> omega

lemma binomGE_symm (N : ℕ) (j : ℤ) : binomGE N ((N : ℤ) - j) = binomLE N j := by
  unfold binomGE binomLE
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hcast : ((N + 1 - 1 - i : ℕ) : ℤ) = (N : ℤ) - i := by omega
  rw [hcast]
  have hiff : ((N : ℤ) - j ≤ (N : ℤ) - i) ↔ ((i : ℤ) ≤ j) := by omega
  simp only [hiff]
  split_ifs
  · exact bin_symm N i
  · rfl

lemma chernoff (N : ℕ) (hN : 0 < N) (k : ℤ) (hk : (k : ℝ) ≤ N / 2) :
    binomLE N k ≤ Real.exp (-(2 * ((N : ℝ) / 2 - k) ^ 2 / N)) := by
  set t := (N : ℝ) / 2 - k with ht
  have ht0 : 0 ≤ t := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set l := 4 * t / N with hl
  have hl0 : 0 ≤ l := by positivity
  have h1 : binomLE N k ≤
      ∑ i ∈ Finset.range (N + 1), Real.exp (l * (k - i)) * bin N i (1 / 2) := by
    unfold binomLE
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · have hki : (0 : ℝ) ≤ (k : ℝ) - (i : ℝ) := by
        have : ((i : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
        push_cast at this
        linarith
      have : 1 ≤ Real.exp (l * (k - i)) := Real.one_le_exp (mul_nonneg hl0 hki)
      have hb := bin_nonneg N i
      nlinarith
    · exact mul_nonneg (Real.exp_pos _).le (bin_nonneg _ _)
  have h2 : ∑ i ∈ Finset.range (N + 1), Real.exp (l * (k - i)) * bin N i (1 / 2) =
      Real.exp (l * k) * ((Real.exp (-l) + 1) / 2) ^ N := by
    rw [div_pow, add_pow, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [bin_half_nat N i (by omega)]
    rw [mul_sub, Real.exp_sub, one_pow, mul_one, ← Real.exp_nat_mul]
    have : Real.exp (l * i) = Real.exp ((i : ℝ) * l) := by rw [mul_comm]
    rw [this]
    have h3 : Real.exp ((i : ℝ) * -l) = (Real.exp ((i : ℝ) * l))⁻¹ := by
      rw [mul_neg, Real.exp_neg]
    rw [h3]
    field_simp
  have h3 : (Real.exp (-l) + 1) / 2 ≤ Real.exp (-l / 2 + l ^ 2 / 8) := by
    have hc := Real.cosh_le_exp_half_sq (l / 2)
    rw [Real.cosh_eq] at hc
    have e1 : (Real.exp (-l) + 1) / 2 =
        Real.exp (-l / 2) * ((Real.exp (l / 2) + Real.exp (-(l / 2))) / 2) := by
      have ha : Real.exp (-l / 2) * Real.exp (l / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hb : Real.exp (-l / 2) * Real.exp (-(l / 2)) = Real.exp (-l) := by
        rw [← Real.exp_add]; ring_nf
      linear_combination (-1 / 2 : ℝ) * ha + (-1 / 2 : ℝ) * hb
    rw [e1, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc (Real.exp (l / 2) + Real.exp (-(l / 2))) / 2 ≤ Real.exp ((l / 2) ^ 2 / 2) := hc
      _ = Real.exp (l ^ 2 / 8) := by congr 1; ring
  calc binomLE N k ≤ _ := h1
    _ = _ := h2
    _ ≤ Real.exp (l * k) * Real.exp (-l / 2 + l ^ 2 / 8) ^ N := by
        gcongr
    _ = Real.exp (l * k + N * (-l / 2 + l ^ 2 / 8)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ = Real.exp (-(2 * ((N : ℝ) / 2 - k) ^ 2 / N)) := by
        congr 1
        have hk' : (k : ℝ) = N / 2 - t := by rw [ht]; ring
        rw [hl, hk']
        field_simp
        ring

lemma central_sq (M : ℕ) (hM : 1 ≤ M) : 16 ^ M ≤ 4 * M * (Nat.centralBinom M) ^ 2 := by
  induction M, hM using Nat.le_induction with
  | base => simp [Nat.centralBinom]
  | succ M hM ih =>
    have h := Nat.succ_mul_centralBinom_succ M
    have key : (M + 1) * (16 ^ (M + 1)) ≤
        (M + 1) * (4 * (M + 1) * (Nat.centralBinom (M + 1)) ^ 2) := by
      calc (M + 1) * 16 ^ (M + 1) = 16 * (M + 1) * 16 ^ M := by ring
        _ ≤ 16 * (M + 1) * (4 * M * (Nat.centralBinom M) ^ 2) := by gcongr
        _ ≤ 16 * (2 * M + 1) ^ 2 * (Nat.centralBinom M) ^ 2 := by
            have : (M + 1) * (4 * M) ≤ (2 * M + 1) ^ 2 := by nlinarith
            calc 16 * (M + 1) * (4 * M * (Nat.centralBinom M) ^ 2)
                = 16 * ((M + 1) * (4 * M)) * (Nat.centralBinom M) ^ 2 := by ring
              _ ≤ 16 * (2 * M + 1) ^ 2 * (Nat.centralBinom M) ^ 2 := by gcongr
        _ = 4 * ((M + 1) * Nat.centralBinom (M + 1)) ^ 2 := by rw [h]; ring
        _ = (M + 1) * (4 * (M + 1) * (Nat.centralBinom (M + 1)) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma central_choose (N : ℕ) (hN : 1 ≤ N) : 4 ^ N ≤ 8 * N * (N.choose (N / 2)) ^ 2 := by
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' N
  · have hM : 1 ≤ M := by omega
    have h1 : 2 * M / 2 = M := by omega
    rw [h1, ← Nat.centralBinom_eq_two_mul_choose]
    have := central_sq M hM
    calc 4 ^ (2 * M) = 16 ^ M := by rw [pow_mul]; norm_num
      _ ≤ 4 * M * (Nat.centralBinom M) ^ 2 := this
      _ ≤ 8 * (2 * M) * (Nat.centralBinom M) ^ 2 := by gcongr <;> omega
  · have h1 : (2 * M + 1) / 2 = M := by omega
    rw [h1]
    have hc : Nat.centralBinom M ≤ (2 * M + 1).choose M := by
      rw [Nat.centralBinom_eq_two_mul_choose]; exact Nat.choose_le_succ _ _
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · norm_num
    · have := central_sq M hM
      have hc2 : (Nat.centralBinom M) ^ 2 ≤ ((2 * M + 1).choose M) ^ 2 :=
        Nat.pow_le_pow_left hc 2
      calc 4 ^ (2 * M + 1) = 4 * 16 ^ M := by rw [pow_succ, pow_mul]; ring
        _ ≤ 4 * (4 * M * (Nat.centralBinom M) ^ 2) := by gcongr
        _ ≤ 8 * (2 * M + 1) * ((2 * M + 1).choose M) ^ 2 := by nlinarith

lemma central_real (N : ℕ) (hN : 1 ≤ N) :
    Real.exp (-(Real.log (8 * N)) / 2) ≤ (N.choose (N / 2) : ℝ) / 2 ^ N := by
  have h := central_choose N hN
  have h' : (4 : ℝ) ^ N ≤ 8 * N * ((N.choose (N / 2) : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  have hc0 : 0 ≤ (N.choose (N / 2) : ℝ) / 2 ^ N := by positivity
  have hN8 : (0 : ℝ) < 8 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hc2 : 1 / (8 * N) ≤ ((N.choose (N / 2) : ℝ) / 2 ^ N) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hN8 (by positivity)]
    have : ((2 : ℝ) ^ N) ^ 2 = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    linarith
  have he2 : Real.exp (-(Real.log (8 * N)) / 2) ^ 2 = 1 / (8 * N) := by
    rw [← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (-(Real.log (8 * N)) / 2) = -Real.log (8 * N) by push_cast; ring]
    rw [Real.exp_neg, Real.exp_log hN8, one_div]
  rw [← he2] at hc2
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hc0 two_ne_zero).mp hc2

lemma ratio_bound (N k : ℕ) (hk : k ≤ N / 2) :
    (N.choose (N / 2) : ℝ) ≤ (N.choose k : ℝ) *
      Real.exp (((N / 2 - k : ℕ) : ℝ) * (((N / 2 - k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) := by
  set h := N / 2 with hh
  have hN : N ≤ 2 * h + 1 := by omega
  have hD : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have claim : ∀ T : ℕ, T ≤ h - k → (N.choose h : ℝ) ≤ (N.choose (h - T) : ℝ) *
      Real.exp ((T : ℝ) * ((T : ℝ) + 1) / ((k : ℝ) + 1)) := by
    intro T
    induction T with
    | zero => intro _; simp
    | succ T ih =>
      intro hT
      have ih' := ih (by omega)
      set j := h - (T + 1) with hj
      have hj1 : h - T = j + 1 := by omega
      have hjk : k ≤ j := by omega
      have hjN : j < N := by omega
      have hrec := Nat.choose_succ_right_eq N j
      have hrecR : (N.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          (N.choose j : ℝ) * ((N : ℝ) - j) := by
        have := congrArg (fun z : ℕ => (z : ℝ)) hrec
        push_cast [Nat.cast_sub hjN.le] at this
        linarith
      have hstep : (N.choose (j + 1) : ℝ) ≤
          (N.choose j : ℝ) * Real.exp (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1)) := by
        have hexp := Real.add_one_le_exp (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1))
        have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hineq : ((N : ℝ) - j) ≤
            ((j : ℝ) + 1) * (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1) + 1) := by
          have hNj : (N : ℝ) - 2 * j - 1 ≤ 2 * ((T : ℝ) + 1) := by
            have e1 : (N : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast hN
            have e2 : (j : ℝ) + (T : ℝ) + 1 = h := by exact_mod_cast (show j + T + 1 = h by omega)
            linarith
          have hkj : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by
            exact_mod_cast (show k + 1 ≤ j + 1 by omega)
          have e3 : 2 * ((T : ℝ) + 1) ≤ ((j : ℝ) + 1) * (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1)) := by
            rw [mul_div_assoc', le_div_iff₀ hD]
            have hT0 : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
            nlinarith
          nlinarith
        have hC0 : (0 : ℝ) ≤ N.choose j := by positivity
        have hmul : (N.choose (j + 1) : ℝ) * ((j : ℝ) + 1) ≤
            (N.choose j : ℝ) * Real.exp (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1)) * ((j : ℝ) + 1) := by
          rw [hrecR]
          calc (N.choose j : ℝ) * ((N : ℝ) - j)
              ≤ (N.choose j : ℝ) * (((j : ℝ) + 1) * (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1) + 1)) :=
                mul_le_mul_of_nonneg_left hineq hC0
            _ ≤ (N.choose j : ℝ) * (((j : ℝ) + 1) *
                  Real.exp (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1))) := by
                apply mul_le_mul_of_nonneg_left _ hC0
                exact mul_le_mul_of_nonneg_left hexp hj0.le
            _ = _ := by ring
        exact le_of_mul_le_mul_right hmul hj0
      rw [hj1] at ih'
      calc (N.choose h : ℝ) ≤ (N.choose (j + 1) : ℝ) *
            Real.exp ((T : ℝ) * ((T : ℝ) + 1) / ((k : ℝ) + 1)) := ih'
        _ ≤ (N.choose j : ℝ) * Real.exp (2 * ((T : ℝ) + 1) / ((k : ℝ) + 1)) *
            Real.exp ((T : ℝ) * ((T : ℝ) + 1) / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
        _ = (N.choose j : ℝ) *
            Real.exp (((T + 1 : ℕ) : ℝ) * (((T + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            field_simp
            ring
  have := claim (h - k) le_rfl
  rwa [show h - (h - k) = k by omega] at this

lemma bin_lower (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N / 2) :
    Real.exp (-(Real.log (8 * N)) / 2 -
      ((N / 2 - k : ℕ) : ℝ) * (((N / 2 - k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ≤ bin N k (1 / 2) := by
  have hkN : k ≤ N := le_trans hk (Nat.div_le_self N 2)
  rw [bin_half_nat N k hkN, Real.exp_sub]
  have h1 := central_real N hN
  have h2 := ratio_bound N k hk
  set E := ((N / 2 - k : ℕ) : ℝ) * (((N / 2 - k : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)
  rw [div_le_iff₀ (Real.exp_pos E)]
  calc Real.exp (-(Real.log (8 * N)) / 2) ≤ (N.choose (N / 2) : ℝ) / 2 ^ N := h1
    _ ≤ (N.choose k : ℝ) * Real.exp E / 2 ^ N := by gcongr
    _ = (N.choose k : ℝ) / 2 ^ N * Real.exp E := by ring

lemma X1 (a δ C₁ C₂ s x t N : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hs : 0 < s) (hx : 0 ≤ x) (h1 : 2 * C₂ ≤ s) (h2 : 16 * a * C₁ / δ ≤ x)
    (h3 : 8 * a ^ 2 * C₂ / δ ≤ s) (h4 : C₁ ≤ a * x)
    (ht : a * s * x - C₁ * s ≤ t) (hN1 : s ^ 2 - C₂ * s ≤ N) (hN2 : N ≤ s ^ 2 + C₂ * s) :
    (2 * a ^ 2 - δ) * x ^ 2 ≤ 2 * t ^ 2 / N := by
  have hNpos : 0 < N := by nlinarith
  rw [le_div_iff₀ hNpos]
  have ht1 : 0 ≤ a * s * x - C₁ * s := by nlinarith
  have htt : (a * s * x - C₁ * s) ^ 2 ≤ t ^ 2 := by
    exact pow_le_pow_left₀ ht1 ht 2
  have e1 : 4 * a * C₁ ≤ δ * x / 4 := by
    rw [div_le_iff₀ hδ] at h2; nlinarith
  have e2 : 2 * a ^ 2 * C₂ ≤ δ * s / 4 := by
    rw [div_le_iff₀ hδ] at h3; nlinarith
  have m1 : 4 * a * C₁ * (x * s ^ 2) ≤ δ * x / 4 * (x * s ^ 2) :=
    mul_le_mul_of_nonneg_right e1 (by positivity)
  have m2 : 2 * a ^ 2 * C₂ * (x ^ 2 * s) ≤ δ * s / 4 * (x ^ 2 * s) :=
    mul_le_mul_of_nonneg_right e2 (by positivity)
  have m3 : δ * x ^ 2 * s * (2 * C₂) ≤ δ * x ^ 2 * s * s :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have m4 : 2 * a ^ 2 * x ^ 2 * N ≤ 2 * a ^ 2 * x ^ 2 * (s ^ 2 + C₂ * s) :=
    mul_le_mul_of_nonneg_left hN2 (by positivity)
  have m5 : δ * x ^ 2 * (s ^ 2 - C₂ * s) ≤ δ * x ^ 2 * N :=
    mul_le_mul_of_nonneg_left hN1 (by positivity)
  nlinarith [sq_nonneg (C₁ * s)]

lemma X2 (a δ C C₁ s x T K : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hs : 2 ≤ s) (hx : 0 ≤ x)
    (h1 : 2 * a * (C₁ + 1) * x + (C₁ + 1) ^ 2 ≤ δ * x ^ 2 / 4)
    (h2 : (2 * a ^ 2 + δ) * (C / 2 + C₁ + 1 + a * x) ≤ s * δ / 4)
    (h3 : C + 2 * (a * x + C₁ + 1) < s)
    (hT0 : 0 ≤ T) (hT : T ≤ s * (a * x + C₁) + 1)
    (hK : (s ^ 2 - C * s) / 2 - (s * (a * x + C₁) + 1) ≤ K) :
    T * (T + 1) / K ≤ (2 * a ^ 2 + δ) * x ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = a * x + C₁ + 1 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hτ : T + 1 ≤ s * B := by
    rw [hB]; linarith only [hT, hs]
  have hTT : T * (T + 1) ≤ s ^ 2 * B ^ 2 := by
    have h0 : 0 ≤ T + 1 := by linarith only [hT0]
    have e1 : T * (T + 1) ≤ (T + 1) * (T + 1) :=
      mul_le_mul_of_nonneg_right (by linarith only) h0
    have e2 : (T + 1) * (T + 1) ≤ (s * B) * (s * B) := mul_le_mul hτ hτ h0 (mul_nonneg hs0 hB0)
    linarith only [e1, e2]
  have hK0 : s ^ 2 / 2 - s * (C / 2 + B) ≤ K := by rw [hB]; linarith only [hK, hs]
  have hK0pos : 0 < s ^ 2 / 2 - s * (C / 2 + B) := by
    have h4 : 0 < s / 2 - (C / 2 + B) := by rw [hB]; linarith only [h3]
    have h5 := mul_pos (by linarith only [hs] : (0 : ℝ) < s) h4
    linarith only [h5]
  have hKpos : 0 < K := lt_of_lt_of_le hK0pos hK0
  rw [div_le_iff₀ hKpos]
  have hB2 : B ^ 2 + δ * x ^ 2 / 4 ≤ (a ^ 2 + δ / 2) * x ^ 2 := by
    rw [hB]; linarith only [h1]
  have hs2 : (2 * a ^ 2 + δ) * x ^ 2 * (C / 2 + B) ≤ s * δ * x ^ 2 / 4 := by
    have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
    rw [hB]; linarith only [h6]
  have key : s ^ 2 * B ^ 2 ≤ (2 * a ^ 2 + δ) * x ^ 2 * (s ^ 2 / 2 - s * (C / 2 + B)) := by
    have h7 := mul_le_mul_of_nonneg_left hB2 (sq_nonneg s)
    have h8 := mul_le_mul_of_nonneg_left hs2 hs0
    linarith only [h7, h8]
  have h9 := mul_le_mul_of_nonneg_left hK0 (by positivity : (0 : ℝ) ≤ (2 * a ^ 2 + δ) * x ^ 2)
  linarith only [hTT, key, h9]

lemma lin_bound (α x s : ℝ) (hα : 0 ≤ α) (hx : 0 ≤ x) (hs : 0 ≤ s) (hx2 : x ^ 2 ≤ 2 * s)
    (hS : 8 * α ^ 2 ≤ s) : α * x ≤ s / 2 := by
  have h1 : (α * x) ^ 2 ≤ (s / 2) ^ 2 := by
    have e : (α * x) ^ 2 = α ^ 2 * x ^ 2 := by ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg α)
    have h3 := mul_le_mul_of_nonneg_right hS hs
    nlinarith
  exact (pow_le_pow_iff_left₀ (mul_nonneg hα hx) (by linarith) two_ne_zero).mp h1

lemma upper_exp (a δ C s x t Nr : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hC : 0 ≤ C) (hs0 : 0 < s)
    (hx0 : 0 ≤ x) (c1' : 2 * C ≤ s) (c2 : C + 2 ≤ a * x) (c3 : 32 * a * (C + 1) / δ ≤ x)
    (c4 : 16 * a ^ 2 * C / δ ≤ s)
    (hNlo : s ^ 2 - C * s ≤ Nr) (hNhi : Nr ≤ s ^ 2 + C * s)
    (ht : a * s * x - (C + 1) * s ≤ t) :
    -(2 * t ^ 2 / Nr) ≤ -(2 * a ^ 2 - δ / 2) * x ^ 2 := by
  have hδ2 : 0 < δ / 2 := by linarith
  have c3' : 16 * a * (C + 1) / (δ / 2) ≤ x := by
    have e : 16 * a * (C + 1) / (δ / 2) = 32 * a * (C + 1) / δ := by field_simp; ring
    rw [e]; exact c3
  have c4' : 8 * a ^ 2 * C / (δ / 2) ≤ s := by
    have e : 8 * a ^ 2 * C / (δ / 2) = 16 * a ^ 2 * C / δ := by field_simp; ring
    rw [e]; exact c4
  have h := X1 a (δ / 2) (C + 1) C s x t Nr ha hδ2 (by linarith) hC hs0 hx0 c1' c3' c4'
    (by linarith) ht hNlo hNhi
  linarith

lemma core_L4 (a δ C s x : ℝ) (N k : ℕ) (ha : 0 < a) (hδ : 0 < δ) (hC : 0 ≤ C) (hs0 : 0 < s)
    (hx0 : 0 ≤ x) (c1' : 2 * C ≤ s) (c2 : C + 2 ≤ a * x) (c3 : 32 * a * (C + 1) / δ ≤ x)
    (c4 : 16 * a ^ 2 * C / δ ≤ s)
    (hNlo : s ^ 2 - C * s ≤ (N : ℝ)) (hNhi : (N : ℝ) ≤ s ^ 2 + C * s) (hN1 : 1 ≤ N)
    (hk : (k : ℝ) ≤ (N : ℝ) / 2 - a * s * x + C * s) :
    binomLE N k ≤ Real.exp (x ^ 2 * (-2 * a ^ 2 + δ)) := by
  have hasx : (C + 2) * s ≤ a * s * x := by
    have := mul_le_mul_of_nonneg_left c2 hs0.le; linarith
  have hch := chernoff N (by omega) k (by push_cast; linarith)
  push_cast at hch
  refine le_trans hch (Real.exp_le_exp.mpr ?_)
  have h1 := upper_exp a δ C s x ((N : ℝ) / 2 - k) N ha hδ hC hs0 hx0 c1' c2 c3 c4 hNlo hNhi
    (by linarith)
  have h2 : 0 ≤ δ * x ^ 2 := by positivity
  linarith

lemma core_L2 (a δ C s x : ℝ) (N k m : ℕ) (ha : 0 < a) (hδ : 0 < δ) (hC : 0 ≤ C) (hs0 : 0 < s)
    (hx0 : 0 ≤ x) (c1' : 2 * C ≤ s) (c2 : C + 2 ≤ a * x) (c3 : 32 * a * (C + 1) / δ ≤ x)
    (c4 : 16 * a ^ 2 * C / δ ≤ s) (c5 : Real.log 8 ≤ δ * x ^ 2 / 2)
    (hNlo : s ^ 2 - C * s ≤ (N : ℝ)) (hNhi : (N : ℝ) ≤ s ^ 2 + C * s) (hN1 : 1 ≤ N)
    (hexps : Real.exp (x ^ 2 / 2) = s)
    (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ s) (hm_half : s ≤ 2 * m)
    (hk : (k : ℝ) ≤ (N : ℝ) / 2 - a * s * x + C * s) :
    bin N k (1 / 2) ≤ Real.exp (x ^ 2 * (-(1 / 2) - 2 * a ^ 2 + δ)) := by
  have hasx : (C + 2) * s ≤ a * s * x := by
    have := mul_le_mul_of_nonneg_left c2 hs0.le; linarith
  have hKr : ((k + m - 1 : ℕ) : ℝ) = (k : ℝ) + m - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k + m)]; push_cast; ring
  have hK : k + m - 1 ≤ N / 2 := by
    have h1 : (2 * ((k + m - 1 : ℕ) : ℝ) + 1 : ℝ) ≤ N := by rw [hKr]; linarith
    have h2 : 2 * (k + m - 1) + 1 ≤ N := by exact_mod_cast h1
    omega
  have h1 := bin_le_tail N k m hm1 hK
  have eK : (((k + m - 1 : ℕ) : ℤ) : ℝ) = ((k + m - 1 : ℕ) : ℝ) := Int.cast_natCast _
  have h2 := chernoff N (by omega) ((k + m - 1 : ℕ) : ℤ) (by rw [eK, hKr]; linarith)
  rw [eK] at h2
  have h3 := upper_exp a δ C s x ((N : ℝ) / 2 - ((k + m - 1 : ℕ) : ℝ)) N ha hδ hC hs0 hx0 c1' c2
    c3 c4 hNlo hNhi (by rw [hKr]; linarith)
  have h4 : binomLE N ((k + m - 1 : ℕ) : ℤ) ≤ Real.exp (-(2 * a ^ 2 - δ / 2) * x ^ 2) :=
    le_trans h2 (Real.exp_le_exp.mpr h3)
  have h5 : Real.exp (x ^ 2 * (-(1 / 2) - 2 * a ^ 2 + δ)) * s =
      Real.exp (x ^ 2 * (-2 * a ^ 2 + δ)) := by
    rw [← hexps, ← Real.exp_add]; congr 1; ring
  have h6 : 2 * Real.exp (-(2 * a ^ 2 - δ / 2) * x ^ 2) ≤
      Real.exp (x ^ 2 * (-2 * a ^ 2 + δ)) := by
    have e : Real.exp (x ^ 2 * (-2 * a ^ 2 + δ)) =
        Real.exp (-(2 * a ^ 2 - δ / 2) * x ^ 2) * Real.exp (δ * x ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h8 : (2 : ℝ) ≤ Real.exp (δ * x ^ 2 / 2) := by
      have h9 : Real.exp (Real.log 8) ≤ Real.exp (δ * x ^ 2 / 2) := Real.exp_le_exp.mpr c5
      rw [Real.exp_log (by norm_num)] at h9
      linarith
    have h10 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (-(2 * a ^ 2 - δ / 2) * x ^ 2)).le
    linarith
  have hb0 := bin_nonneg N k
  have h7 : bin N k (1 / 2) * s ≤ Real.exp (x ^ 2 * (-(1 / 2) - 2 * a ^ 2 + δ)) * s := by
    rw [h5]
    calc bin N k (1 / 2) * s ≤ bin N k (1 / 2) * (2 * m) := by
          apply mul_le_mul_of_nonneg_left _ hb0; linarith
      _ = 2 * ((m : ℝ) * bin N k (1 / 2)) := by ring
      _ ≤ 2 * Real.exp (-(2 * a ^ 2 - δ / 2) * x ^ 2) := by linarith [le_trans h1 h4]
      _ ≤ _ := h6
  exact le_of_mul_le_mul_right h7 hs0

lemma core_pt (a δ C s x : ℝ) (n N k m k' : ℕ) (ha : 0 < a) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hs2 : 2 ≤ s) (hx0 : 0 ≤ x)
    (c6 : 2 * a * (C + 2) * x + (C + 2) ^ 2 ≤ δ * x ^ 2 / 8)
    (c7 : (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2 + a * x) ≤ s * δ / 8)
    (c9 : 2 * a * x + 3 * C + 4 < s)
    (hn0 : (0 : ℝ) < n) (hx2 : x ^ 2 = Real.log n)
    (hNlo : s ^ 2 - C * s ≤ (N : ℝ)) (hN2n : (N : ℝ) ≤ 2 * n) (hN1 : 1 ≤ N)
    (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ s)
    (u : ℝ) (hu_lo : (N : ℝ) / 2 - a * s * x - C * s ≤ u) (hk2 : u < (k : ℝ) + 1)
    (hkh : k ≤ N / 2) (hk'1 : k' ≤ k) (hk'2 : k ≤ k' + (m - 1)) :
    Real.exp (-(2 * Real.log 2) - x ^ 2 / 2 - (2 * a ^ 2 + δ / 2) * x ^ 2) ≤
      bin N k' (1 / 2) := by
  have hk'h : k' ≤ N / 2 := le_trans hk'1 hkh
  have hbl := bin_lower N k' hN1 hk'h
  refine le_trans (Real.exp_le_exp.mpr ?_) hbl
  have e2 : (k : ℝ) ≤ k' + ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hk'2
  rw [Nat.cast_sub hm1] at e2
  push_cast at e2
  have hT : ((N / 2 - k' : ℕ) : ℝ) ≤ s * (a * x + (C + 1)) + 1 := by
    have e1 : ((N / 2 - k' : ℕ) : ℝ) ≤ (N : ℝ) / 2 - k' := by
      have h0 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self N 2
      rw [Nat.cast_sub hk'h]
      linarith
    linarith
  have hKb : (s ^ 2 - C * s) / 2 - (s * (a * x + (C + 1)) + 1) ≤ (k' : ℝ) + 1 := by
    linarith
  have hE := X2 a (δ / 2) C (C + 1) s x _ _ ha (by linarith) hC (by linarith) hs2 hx0
      (by linarith) (by linarith) (by linarith) (by positivity) hT hKb
  have hlogN : Real.log (8 * N) ≤ 4 * Real.log 2 + x ^ 2 := by
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h1 : Real.log (8 * N) ≤ Real.log (16 * n) :=
      Real.log_le_log (by positivity) (by linarith)
    have h16 : Real.log (16 * n) = 4 * Real.log 2 + Real.log n := by
      rw [Real.log_mul (by norm_num) hn0.ne', show (16 : ℝ) = 2 ^ 4 by norm_num,
        Real.log_pow]
      push_cast; ring
    rw [hx2]; linarith
  linarith

lemma core_L3 (a δ x s : ℝ) (N k m : ℕ) (c5 : Real.log 8 ≤ δ * x ^ 2 / 2)
    (hexps : Real.exp (x ^ 2 / 2) = s) (hm_half : s ≤ 2 * m) (hkm : m ≤ k)
    (hpt : ∀ k' : ℕ, k' ≤ k → k ≤ k' + (m - 1) →
      Real.exp (-(2 * Real.log 2) - x ^ 2 / 2 - (2 * a ^ 2 + δ / 2) * x ^ 2) ≤
        bin N k' (1 / 2)) :
    Real.exp (x ^ 2 * (-2 * a ^ 2 - δ)) ≤ binomLE N k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have hsum := binomLE_ge_sum N m (k : ℤ)
  set β := Real.exp (-(2 * Real.log 2) - x ^ 2 / 2 - (2 * a ^ 2 + δ / 2) * x ^ 2) with hβ
  have hterm : ∀ j ∈ Finset.range m, β ≤ bin N ((k : ℤ) - j) (1 / 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : (k : ℤ) - j = ((k - j : ℕ) : ℤ) := by omega
    rw [e]
    exact hpt (k - j) (by omega) (by omega)
  have h1 : (m : ℝ) * β ≤ binomLE N k := by
    calc (m : ℝ) * β = ∑ j ∈ Finset.range m, β := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, bin N ((k : ℤ) - j) (1 / 2) := Finset.sum_le_sum hterm
      _ ≤ binomLE N k := hsum
  have h2 : Real.exp (x ^ 2 * (-2 * a ^ 2 - δ)) ≤ (s / 2) * β := by
    rw [← hexps]
    have e1 : Real.exp (x ^ 2 / 2) / 2 = Real.exp (x ^ 2 / 2 - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    rw [e1, hβ, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [c5, hl8, hl2]
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  calc Real.exp (x ^ 2 * (-2 * a ^ 2 - δ)) ≤ (s / 2) * β := h2
    _ ≤ (m : ℝ) * β := mul_le_mul_of_nonneg_right (by linarith) hβ0
    _ ≤ binomLE N k := h1

lemma core (a C δ : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ)
    (n : ℕ) (hn1 : 1 ≤ n) (s x : ℝ) (hs : s = Real.sqrt n) (hx : x = Real.sqrt (Real.log n))
    (c1 : 2 ≤ s) (c1' : 2 * C ≤ s)
    (c2 : C + 2 ≤ a * x)
    (c3 : 32 * a * (C + 1) / δ ≤ x)
    (c4 : 16 * a ^ 2 * C / δ ≤ s)
    (c5 : Real.log 8 ≤ δ * x ^ 2 / 2)
    (c6 : 2 * a * (C + 2) * x + (C + 2) ^ 2 ≤ δ * x ^ 2 / 8)
    (c7 : (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2 + a * x) ≤ s * δ / 8)
    (c9 : 2 * a * x + 3 * C + 4 < s)
    (N : ℕ) (hN : |(N : ℝ) - n| ≤ C * Real.sqrt n)
    (u : ℝ) (hu : |u - ((N : ℝ) / 2 - a * Real.sqrt (n * Real.log n))| ≤ C * Real.sqrt n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * a ^ 2 - δ) ≤ bin N ⌊u⌋ (1 / 2) ∧
    bin N ⌊u⌋ (1 / 2) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * a ^ 2 + δ) ∧
    (n : ℝ) ^ (-2 * a ^ 2 - δ) ≤ binomLE N ⌊u⌋ ∧
    binomLE N ⌊u⌋ ≤ (n : ℝ) ^ (-2 * a ^ 2 + δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs0 : 0 < s := by linarith only [c1]
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.sqrt_nonneg _
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hs2 : s ^ 2 = n := by rw [hs, Real.sq_sqrt hn0.le]
  have hx2 : x ^ 2 = Real.log n := by rw [hx, Real.sq_sqrt hlog]
  have hsx : Real.sqrt (n * Real.log n) = s * x := by rw [hs, hx, Real.sqrt_mul hn0.le]
  rw [← hs] at hN hu
  rw [hsx] at hu
  have hrpow : ∀ y : ℝ, (n : ℝ) ^ y = Real.exp (x ^ 2 * y) := by
    intro y; rw [Real.rpow_def_of_pos hn0, hx2]
  have hexps : Real.exp (x ^ 2 / 2) = s := by
    have h1 : Real.exp (x ^ 2 / 2) ^ 2 = s ^ 2 := by
      rw [← Real.exp_nat_mul, hs2]
      rw [show ((2 : ℕ) : ℝ) * (x ^ 2 / 2) = x ^ 2 by push_cast; ring, hx2, Real.exp_log hn0]
    exact (pow_left_inj₀ (Real.exp_pos _).le hs0.le two_ne_zero).mp h1
  rw [hrpow, hrpow, hrpow, hrpow]
  rw [abs_le] at hN hu
  obtain ⟨hN1, hN2⟩ := hN
  obtain ⟨hu1, hu2⟩ := hu
  have hNlo : s ^ 2 - C * s ≤ (N : ℝ) := by rw [hs2]; linarith only [hN1]
  have hNhi : (N : ℝ) ≤ s ^ 2 + C * s := by rw [hs2]; linarith only [hN2]
  have hCs : 2 * C * s ≤ s * s := mul_le_mul_of_nonneg_right c1' hs0.le
  have hss : 2 * 2 ≤ s * s := mul_le_mul c1 c1 (by norm_num) hs0.le
  have hNpos : (0 : ℝ) < N := by linarith only [hNlo, hCs, hss]
  have hN1' : 1 ≤ N := by
    have : (0 : ℕ) < N := by exact_mod_cast hNpos
    omega
  have hN2n : (N : ℝ) ≤ 2 * n := by rw [← hs2]; linarith only [hNhi, hCs, hss]
  have hu_lo : (N : ℝ) / 2 - a * s * x - C * s ≤ u := by linarith only [hu1]
  have hu_hi : u ≤ (N : ℝ) / 2 - a * s * x + C * s := by linarith only [hu2]
  have hasx : (C + 2) * s ≤ a * s * x := by
    have := mul_le_mul_of_nonneg_left c2 hs0.le; linarith only [this]
  have hu_big : s ≤ (N : ℝ) / 2 - a * s * x - C * s := by
    have h2 := mul_le_mul_of_nonneg_left c9.le hs0.le
    linarith only [h2, hNlo, hs0]
  -- the floor
  have hk1 : ((⌊u⌋ : ℤ) : ℝ) ≤ u := Int.floor_le u
  have hk2 : u < ((⌊u⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one u
  have hk0 : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr (by linarith only [hu_lo, hu_big, hs0])
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌊u⌋ = (k : ℤ) := ⟨(⌊u⌋).toNat, (Int.toNat_of_nonneg hk0).symm⟩
  rw [hk] at hk1 hk2 ⊢
  push_cast at hk1 hk2
  have hk_half : 2 * k + 1 ≤ N := by
    have : (2 * k + 1 : ℝ) ≤ N := by linarith only [hk1, hu_hi, hasx, hs0, c1]
    exact_mod_cast this
  have hkh : k ≤ N / 2 := by omega
  have hkub : (k : ℝ) ≤ (N : ℝ) / 2 - a * s * x + C * s := by linarith only [hk1, hu_hi]
  -- m = ⌊s⌋₊
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊s⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.le_floor (by push_cast; linarith only [c1])
  have hm_le : (m : ℝ) ≤ s := by rw [hm]; exact Nat.floor_le hs0.le
  have hm_ge : s - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one s
    rw [← hm] at this; linarith only [this]
  have hm_half : s ≤ 2 * m := by linarith only [hm_ge, c1]
  have hkm : m ≤ k := by
    have : (m : ℝ) < k + 1 := by linarith only [hm_le, hk2, hu_lo, hu_big]
    have : m < k + 1 := by exact_mod_cast this
    omega
  have hL4 := core_L4 a δ C s x N k ha hδ hC hs0 hx0 c1' c2 c3 c4 hNlo hNhi hN1' hkub
  have hL2 := core_L2 a δ C s x N k m ha hδ hC hs0 hx0 c1' c2 c3 c4 c5 hNlo hNhi hN1' hexps hm1
    hm_le hm_half hkub
  have hpt : ∀ k' : ℕ, k' ≤ k → k ≤ k' + (m - 1) →
      Real.exp (-(2 * Real.log 2) - x ^ 2 / 2 - (2 * a ^ 2 + δ / 2) * x ^ 2) ≤
        bin N k' (1 / 2) :=
    fun k' hk'1 hk'2 => core_pt a δ C s x n N k m k' ha hδ hC c1 hx0 c6 c7 c9 hn0 hx2 hNlo hN2n
      hN1' hm1 hm_le u hu_lo hk2 hkh hk'1 hk'2
  have hL3 := core_L3 a δ x s N k m c5 hexps hm_half hkm hpt
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have hL1 : Real.exp (x ^ 2 * (-(1 / 2) - 2 * a ^ 2 - δ)) ≤ bin N k (1 / 2) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (hpt k le_rfl (by omega))
    linarith only [c5, hl8, hl2]
  refine ⟨?_, hL2, ?_, hL4⟩
  · convert hL1 using 2
  · convert hL3 using 2

lemma log_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) : Real.log n ≤ 2 * Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : Real.log n = 2 * Real.log (Real.sqrt n) := by
    rw [Real.log_sqrt hn0.le]; ring
  rw [e]
  have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have := Real.log_le_sub_one_of_pos hspos
  linarith

lemma conds_x (a C δ x : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hxX : 1 + (C + 2) / a + 32 * a * (C + 1) / δ + 2 * Real.log 8 / δ + 32 * a * (C + 2) / δ +
      16 * (C + 2) ^ 2 / δ ≤ x) :
    1 ≤ x ∧ C + 2 ≤ a * x ∧ 32 * a * (C + 1) / δ ≤ x ∧ Real.log 8 ≤ δ * x ^ 2 / 2 ∧
    2 * a * (C + 2) * x + (C + 2) ^ 2 ≤ δ * x ^ 2 / 8 := by
  have t2 : 0 ≤ (C + 2) / a := by positivity
  have t3 : 0 ≤ 32 * a * (C + 1) / δ := by positivity
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have t4 : 0 ≤ 2 * Real.log 8 / δ := by positivity
  have t5 : 0 ≤ 32 * a * (C + 2) / δ := by positivity
  have t6 : 0 ≤ 16 * (C + 2) ^ 2 / δ := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  refine ⟨hx1, ?_, by linarith, ?_, ?_⟩
  · have h : (C + 2) / a ≤ x := by linarith
    rw [div_le_iff₀ ha] at h; linarith
  · have h8 : 2 * Real.log 8 / δ ≤ x := by linarith
    rw [div_le_iff₀ hδ] at h8
    have h9 := mul_le_mul_of_nonneg_right h8 hx0
    have h10 := mul_le_mul_of_nonneg_left hx1 hl8
    linarith
  · have h8 : 32 * a * (C + 2) / δ ≤ x := by linarith
    have h9 : 16 * (C + 2) ^ 2 / δ ≤ x := by linarith
    rw [div_le_iff₀ hδ] at h8 h9
    have e1 := mul_le_mul_of_nonneg_right h8 hx0
    have e2 := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ x * δ)
    linarith

lemma conds_s (a C δ s x : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ) (hx0 : 0 ≤ x)
    (hs0 : 0 ≤ s) (hx2s : x ^ 2 ≤ 2 * s)
    (hsS : 2 + 2 * C + 16 * a ^ 2 * C / δ + 8 * (8 * (2 * a ^ 2 + δ / 2) * a / δ) ^ 2 +
      2 * (8 * (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2) / δ) + 32 * a ^ 2 + 6 * C + 9 ≤ s) :
    2 ≤ s ∧ 2 * C ≤ s ∧ 16 * a ^ 2 * C / δ ≤ s ∧
    (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2 + a * x) ≤ s * δ / 8 ∧ 2 * a * x + 3 * C + 4 < s := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 8 * (2 * a ^ 2 + δ / 2) * a / δ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 8 * (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2) / δ := ⟨_, rfl⟩
  rw [← hα, ← hβ] at hsS
  have t1 : 0 ≤ 16 * a ^ 2 * C / δ := by positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have t7 : 0 ≤ 8 * α ^ 2 := by positivity
  have t8 : 0 ≤ 32 * a ^ 2 := by positivity
  have hαx : α * x ≤ s / 2 := lin_bound α x s hα0 hx0 hs0 hx2s (by linarith)
  have h2ax : (2 * a) * x ≤ s / 2 :=
    lin_bound (2 * a) x s (by positivity) hx0 hs0 hx2s (by
      have e : 8 * (2 * a) ^ 2 = 32 * a ^ 2 := by ring
      linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, by linarith⟩
  have hβs : β ≤ s / 2 := by linarith
  have e : (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2 + a * x) = δ / 8 * (β + α * x) := by
    rw [hα, hβ]; field_simp
  rw [e]
  have h3 : β + α * x ≤ s := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ δ / 8)
  linarith

end P2M_58ed4bd6

open P2M_58ed4bd6 in
theorem solution (a : ℝ) (ha : 0 < a) (C : ℝ) (hC : 0 ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ N : ℕ, |(N : ℝ) - n| ≤ C * Real.sqrt n →
      (∀ u : ℝ, |u - ((N : ℝ) / 2 - a * Real.sqrt (n * Real.log n))| ≤ C * Real.sqrt n →
        (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * a ^ 2 - δ) ≤ QuasiPolyTrace.bin N ⌊u⌋ (1 / 2) ∧
        QuasiPolyTrace.bin N ⌊u⌋ (1 / 2) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * a ^ 2 + δ) ∧
        (n : ℝ) ^ (-2 * a ^ 2 - δ) ≤ binomLE N ⌊u⌋ ∧
        binomLE N ⌊u⌋ ≤ (n : ℝ) ^ (-2 * a ^ 2 + δ)) ∧
      (∀ u : ℝ, |u - ((N : ℝ) / 2 + a * Real.sqrt (n * Real.log n))| ≤ C * Real.sqrt n →
        (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * a ^ 2 - δ) ≤ QuasiPolyTrace.bin N ⌈u⌉ (1 / 2) ∧
        QuasiPolyTrace.bin N ⌈u⌉ (1 / 2) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * a ^ 2 + δ) ∧
        (n : ℝ) ^ (-2 * a ^ 2 - δ) ≤ binomGE N ⌈u⌉ ∧
        binomGE N ⌈u⌉ ≤ (n : ℝ) ^ (-2 * a ^ 2 + δ)) := by
  have hX₀pos : 0 ≤ 1 + (C + 2) / a + 32 * a * (C + 1) / δ + 2 * Real.log 8 / δ +
      32 * a * (C + 2) / δ + 16 * (C + 2) ^ 2 / δ := by
    have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    positivity
  have hS₀pos : 0 ≤ 2 + 2 * C + 16 * a ^ 2 * C / δ + 8 * (8 * (2 * a ^ 2 + δ / 2) * a / δ) ^ 2 +
      2 * (8 * (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2) / δ) + 32 * a ^ 2 + 6 * C + 9 := by
    positivity
  have ev1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((1 + (C + 2) / a + 32 * a * (C + 1) / δ + 2 * Real.log 8 / δ +
      32 * a * (C + 2) / δ + 16 * (C + 2) ^ 2 / δ) ^ 2)
  have ev2 := tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((2 + 2 * C + 16 * a ^ 2 * C / δ + 8 * (8 * (2 * a ^ 2 + δ / 2) * a / δ) ^ 2 +
      2 * (8 * (2 * a ^ 2 + δ / 2) * (3 * C / 2 + 2) / δ) + 32 * a ^ 2 + 6 * C + 9) ^ 2 : ℝ)
  have ev3 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  filter_upwards [ev1, ev2, ev3] with n h1 h2 h3
  intro N hN
  simp only [Function.comp_apply] at h1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (Real.log n) := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h3)
  have hsS := (Real.le_sqrt hS₀pos hn0.le).mpr h2
  have hxX := (Real.le_sqrt hX₀pos hlog0).mpr h1
  rw [← hs] at hsS
  rw [← hx] at hxX
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hx2s : x ^ 2 ≤ 2 * s := by
    rw [hx, hs, Real.sq_sqrt hlog0]; exact log_le_two_sqrt n h3
  obtain ⟨_, c2, c3, c5, c6⟩ := conds_x a C δ x ha hC hδ hxX
  obtain ⟨c1, c1', c4, c7, c9⟩ := conds_s a C δ s x ha hC hδ hx0 hs0 hx2s hsS
  refine ⟨fun u hu => core a C δ ha hC hδ n h3 s x hs hx c1 c1' c2 c3 c4 c5 c6 c7 c9 N hN u hu,
    fun u hu => ?_⟩
  have hv : |((N : ℝ) - u) - ((N : ℝ) / 2 - a * Real.sqrt (n * Real.log n))| ≤
      C * Real.sqrt n := by
    have e : ((N : ℝ) - u) - ((N : ℝ) / 2 - a * Real.sqrt (n * Real.log n)) =
        -(u - ((N : ℝ) / 2 + a * Real.sqrt (n * Real.log n))) := by ring
    rw [e, abs_neg]; exact hu
  have hc := core a C δ ha hC hδ n h3 s x hs hx c1 c1' c2 c3 c4 c5 c6 c7 c9 N hN ((N : ℝ) - u) hv
  have hfl : ⌈u⌉ = (N : ℤ) - ⌊(N : ℝ) - u⌋ := by
    have e : (N : ℝ) - u = -u + ((N : ℕ) : ℝ) := by ring
    rw [e, Int.floor_add_natCast, Int.floor_neg]; ring
  rw [hfl, bin_symm, binomGE_symm]
  exact hc
