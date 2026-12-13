-- Prove2me | solution 1 for ThreePrimes.sum_typeI_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:26:13.717575+00:00
-- url     : https://prove2.me/submissions/2b982b22-2145-4a7d-9690-1a14fe576b00

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_57.hex_f5.Thm_ThreePrimes_sum_inv_le_one_add_log
import Theorems.hex_28.hex_76.Thm_ThreePrimes_sum_min_spaced_le
import Theorems.hex_85.hex_63.Thm_ThreePrimes_le_distInt_mul

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} {K : ℝ} (hK : 0 < K) (G : ℕ → ℝ)
    (hGN : ∀ m ∈ Ioc 0 U, G m ≤ K * (N / m)) (hGd : ∀ m ∈ Ioc 0 U, G m * distInt (α * m) ≤ K) :
    ∑ m ∈ Ioc 0 U, G m ≤
      K * ((4 * U / q + 1) * (4 * q * (1 + Real.log (2 * q))) + 4 * q +
        8 * N / q * (1 + Real.log U)) := by
  set L := q / 2 with hL
  have hL1 : 1 ≤ L := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hqL : (q : ℝ) ≤ 4 * L := by
    have : q ≤ 4 * L := by omega
    exact_mod_cast this
  set n := U / L + 1 with hn
  set B : ℝ := 4 * q * (1 + Real.log (2 * q)) with hBdef
  have hlog2q : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hB0 : 0 ≤ B := by positivity
  set Y : ℕ → ℝ := fun i ↦ if i = 0 then 2 * q else N / (i * L) with hY
  set f : ℕ → ℕ := fun m ↦ (m - 1) / L with hf
  have hmaps : ∀ m ∈ Ioc 0 U, f m ∈ range n := by
    intro m hm
    simp only [mem_Ioc] at hm
    simp only [mem_range, hf, hn]
    have : (m - 1) / L ≤ U / L := Nat.div_le_div_right (by omega)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ i ∈ range n, ∑ m ∈ (Ioc 0 U).filter (fun m ↦ f m = i), G m ≤
      K * (2 * Y i + B) := by
    intro i _
    set s := (Ioc 0 U).filter (fun m ↦ f m = i) with hs
    have hmem : ∀ m ∈ s, 0 < m ∧ m ≤ U ∧ i * L < m ∧ m ≤ i * L + L := by
      intro m hm
      simp only [hs, mem_filter, mem_Ioc, hf] at hm
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨h1, h2, ?_, ?_⟩
      · have := Nat.div_mul_le_self (m - 1) L
        rw [h3] at this
        omega
      · have := Nat.lt_div_mul_add (a := m - 1) (b := L) (by omega)
        rw [h3] at this
        omega
    have hδ : (0 : ℝ) < 1 / (2 * q) := by positivity
    have hδ1 : 1 / (2 * (q : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hsep : ∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → 1 / (2 * q) ≤ distInt (α * m - α * m') := by
      intro m hm m' hm' hne
      obtain ⟨_, _, h3, h4⟩ := hmem m hm
      obtain ⟨_, _, h3', h4'⟩ := hmem m' hm'
      have hdq : 2 * |(m : ℤ) - m'| ≤ q := by
        have : 2 * L ≤ q := Nat.mul_div_le q 2
        rcases abs_cases ((m : ℤ) - m') with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
      have := le_distInt_mul (by omega) hcop hα (by omega : (m : ℤ) - m' ≠ 0) hdq
      rwa [show α * (((m : ℤ) - m' : ℤ) : ℝ) = α * m - α * m' by push_cast; ring] at this
    have hYi : 0 ≤ Y i := by simp only [hY]; split_ifs <;> positivity
    have hgY : ∀ m ∈ s, G m / K ≤ Y i := by
      intro m hm
      obtain ⟨h1, h2, h3, h4⟩ := hmem m hm
      have hmU : m ∈ Ioc 0 U := mem_Ioc.2 ⟨h1, h2⟩
      rw [div_le_iff₀ hK]
      simp only [hY]
      split_ifs with hi
      · -- first block: `‖αm‖ ≥ 1/(2q)`
        subst hi
        have hdq : 2 * |(m : ℤ)| ≤ q := by
          have : 2 * L ≤ q := Nat.mul_div_le q 2
          rw [abs_of_nonneg (by positivity)]
          omega
        have hd := le_distInt_mul (by omega) hcop hα (by omega : (m : ℤ) ≠ 0) hdq
        push_cast at hd
        have hd0 : 0 < distInt (α * m) := lt_of_lt_of_le hδ hd
        have := hGd m hmU
        have hG : G m ≤ K / distInt (α * m) := by rw [le_div_iff₀ hd0]; exact this
        calc G m ≤ K / distInt (α * m) := hG
          _ ≤ K / (1 / (2 * q)) := div_le_div_of_nonneg_left hK.le hδ hd
          _ = 2 * q * K := by field_simp
      · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
        have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
        have him : (i : ℝ) * L ≤ m := by
          have : i * L ≤ m := by omega
          exact_mod_cast this
        calc G m ≤ K * (N / m) := hGN m hmU
          _ ≤ K * (N / (i * L)) := by
              apply mul_le_mul_of_nonneg_left _ hK.le
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) him
          _ = N / (i * L) * K := by ring
    have hgd : ∀ m ∈ s, G m / K * distInt (α * m) ≤ 1 := by
      intro m hm
      obtain ⟨h1, h2, _, _⟩ := hmem m hm
      rw [div_mul_eq_mul_div, div_le_one hK]
      exact hGd m (mem_Ioc.2 ⟨h1, h2⟩)
    have := sum_min_spaced_le (fun m : ℕ ↦ α * m) s hδ hδ1 hsep hYi (fun m ↦ G m / K) hgY hgd
    simp only [one_div_one_div] at this
    rw [← sum_div, div_le_iff₀ hK] at this
    calc ∑ m ∈ s, G m ≤ (2 * Y i + 2 / (1 / (2 * q)) * (1 + Real.log (2 * q))) * K := this
      _ = K * (2 * Y i + B) := by rw [hBdef]; field_simp; ring
  refine (sum_le_sum hfiber).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  -- the sum of the `Y i`
  have hYsum : ∑ i ∈ range n, Y i ≤ 2 * q + N / L * (1 + Real.log U) := by
    rw [hn, sum_range_succ', hY]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h1 : ∑ i ∈ range (U / L), (N : ℝ) / (((i + 1 : ℕ) : ℝ) * L) =
        N / L * ∑ i ∈ Icc 1 (U / L), (1 : ℝ) / i := by
      rw [mul_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      refine sum_congr rfl fun i _ ↦ ?_
      push_cast
      field_simp
      ring
    have h2 := sum_inv_le_one_add_log (U / L)
    have h3 : Real.log ((U / L : ℕ) : ℝ) ≤ Real.log U := by
      rcases Nat.eq_zero_or_pos (U / L) with h | h
      · rw [h]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg U
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self U L)
    have hNL : (0 : ℝ) ≤ N / L := by positivity
    have : N / L * ∑ i ∈ Icc 1 (U / L), (1 : ℝ) / i ≤ N / L * (1 + Real.log U) :=
      mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hNL
    linarith
  have hn' : (n : ℝ) ≤ 4 * U / q + 1 := by
    have h1 : ((U / L : ℕ) : ℝ) ≤ (U : ℝ) / L := Nat.cast_div_le
    have h3 : (U : ℝ) / L ≤ 4 * U / q := by
      rw [div_le_div_iff₀ hL0 hq0]
      have : (0 : ℝ) ≤ U := by positivity
      nlinarith
    push_cast [hn]
    linarith
  have hNL : (N : ℝ) / L ≤ 4 * N / q := by
    rw [div_le_div_iff₀ hL0 hq0]
    have : (0 : ℝ) ≤ N := by positivity
    nlinarith
  have hlogU : 0 ≤ 1 + Real.log U := by
    have := Real.log_natCast_nonneg U
    linarith
  calc 2 * ∑ i ∈ range n, Y i + (n : ℝ) * B
      ≤ 2 * (2 * q + N / L * (1 + Real.log U)) + (4 * U / q + 1) * B := by
        gcongr
    _ = (4 * U / q + 1) * B + 2 * (2 * q + N / L * (1 + Real.log U)) := by ring
    _ ≤ (4 * U / q + 1) * B + 2 * (2 * q + 4 * N / q * (1 + Real.log U)) := by
        gcongr
    _ = (4 * U / q + 1) * B + 4 * q + 8 * N / q * (1 + Real.log U) := by ring
