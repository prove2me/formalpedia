-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_decomposition_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T00:40:37.219972+00:00
-- url     : https://prove2.me/submissions/7c2ede6a-e871-435a-a680-350cf27faf3b

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums

open Real
open Helfgott
open Finset
open ArithmeticFunction (vonMangoldt moebius)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Helfgott



def trunc (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

@[simp] theorem trunc_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    trunc f U n = if n ≤ U then f n else 0 := rfl

theorem sub_apply' (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := rfl

theorem vaughan (U V : ℕ) :
    (vonMangoldt : ArithmeticFunction ℝ) =
      trunc vonMangoldt V + trunc moebius U * ArithmeticFunction.log -
        trunc moebius U * trunc vonMangoldt V * ArithmeticFunction.zeta +
        ((moebius : ArithmeticFunction ℝ) - trunc moebius U) *
          (vonMangoldt - trunc vonMangoldt V) * ArithmeticFunction.zeta := by
  have h1 : (moebius : ArithmeticFunction ℝ) * ArithmeticFunction.zeta = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h2 : (vonMangoldt : ArithmeticFunction ℝ) * ArithmeticFunction.zeta =
      ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  linear_combination (-(vonMangoldt : ArithmeticFunction ℝ) + trunc vonMangoldt V) * h1 +
    trunc moebius U * h2

/-- `η₂(t) = 0` for `1 ≤ t`. -/
theorem etaTwo_eq_zero_of_one_le {t : ℝ} (h1 : 1 ≤ t) : etaTwo t = 0 := by
  simp only [etaTwo]
  have h0 : 0 < t := by linarith
  rw [if_pos h0]
  have hlog : Real.log 2 ≤ Real.log (2 * t) := by
    refine Real.log_le_log (by norm_num : (0 : ℝ) < 2) ?_
    linarith
  have habs : |Real.log (2 * t)| = Real.log (2 * t) :=
    abs_of_nonneg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hz : Real.log 2 - |Real.log (2 * t)| ≤ 0 := by rw [habs]; linarith
  rw [max_eq_right hz, mul_zero]

/-- `∑ n ∈ Icc 1 M, F n = ∑ n ∈ Icc 1 N, F n` when `F` vanishes beyond `N`. -/
theorem sum_Icc_mono_of_zero {N M : ℕ} (h : N ≤ M) (F : ℕ → ℂ) (hF : ∀ n, N < n → F n = 0) :
    ∑ n ∈ Finset.Icc 1 M, F n = ∑ n ∈ Finset.Icc 1 N, F n := by
  symm
  refine sum_subset (Finset.Icc_subset_Icc le_rfl h) fun n hn hn' => hF n ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hn hn'
  exact hn' hn.1



open Finset



set_option backward.isDefEq.respectTransparency false in
theorem fourier_nat_smul (α : AddCircle (1 : ℝ)) (m : ℕ) (n : ℤ) :
    fourier n (m • α) = fourier ((m : ℤ) * n) α := by
  rw [fourier_apply, fourier_apply]
  congr 1
  rw [mul_comm, mul_smul]
  norm_num

/-- `η₂(m n / x) = 0` once `n > ⌊x⌋₊`. -/
theorem etaTwo_div_eq_zero {x : ℝ} (hx : 0 < x) {m n : ℕ} (hm : 1 ≤ m) (hn : ⌊x⌋₊ < n) :
    etaTwo (((m * n : ℕ) : ℝ) / x) = 0 := by
  refine etaTwo_eq_zero_of_one_le ?_
  have hNm : ((m * n : ℕ) : ℝ) ≥ (n : ℝ) := by
    have hmul : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega : 0 < m)
    have hcast' : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hmul
    linarith
  have hcast : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hn
  have hxM : (⌊x⌋₊ : ℝ) + 1 > x := by
    have := Nat.lt_floor_add_one x; linarith
  rw [le_div_iff₀ hx]
  linarith

/-- The Type I log sum `∑_n (log n) η₂(mn/x) e(αmn)` as a finite sum of `wt`. -/
theorem expSum_typeILog (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) {M : ℕ}
    (hNM : ⌊x⌋₊ ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    expSum (fun n => if Odd n then
        ((Real.log (n : ℝ) : ℂ) * (((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℝ) : ℂ)) else 0)
      ((m : ℕ) • α)
      = ∑ b ∈ Icc 1 M, if Odd b then (Real.log (b : ℝ) : ℂ) * wt α x (m * b) else 0 := by
  rw [expSum]
  refine (tsum_eq_sum (s := Icc 1 M)
    (f := fun n : ℕ => (if Odd n then
        ((Real.log (n : ℝ) : ℂ) * (((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℝ) : ℂ)) else 0) *
        fourier (n : ℤ) (m • α)) (fun n hn => ?_)).trans ?_
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp
    · have hlt : ⌊x⌋₊ < n := by omega
      rw [etaTwo_div_eq_zero hx hm hlt]
      simp
  · refine sum_congr rfl fun n _ => ?_
    rw [fourier_nat_smul]
    by_cases ho : Odd n
    · rw [if_pos ho, if_pos ho]
      simp only [wt]
      push_cast
      ring
    · rw [if_neg ho, if_neg ho]
      simp

/-- The Type I′ sum `∑_n η₂(mn/x) e(αmn)` as a finite sum of `wt`. -/
theorem expSum_typeI2 (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) {M : ℕ}
    (hNM : ⌊x⌋₊ ≤ M) {m : ℕ} (hm : 1 ≤ m) :
    expSum (fun n => if Odd n then
        (((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
      ((m : ℕ) • α)
      = ∑ b ∈ Icc 1 M, if Odd b then wt α x (m * b) else 0 := by
  rw [expSum]
  refine (tsum_eq_sum (s := Icc 1 M)
    (f := fun n : ℕ => (if Odd n then
        (((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0) *
        fourier (n : ℤ) (m • α)) (fun n hn => ?_)).trans ?_
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp
    · have hlt : ⌊x⌋₊ < n := by omega
      rw [etaTwo_div_eq_zero hx hm hlt]
      simp
  · refine sum_congr rfl fun n _ => ?_
    rw [fourier_nat_smul]
    by_cases ho : Odd n
    · rw [if_pos ho, if_pos ho]
      simp only [wt]
      push_cast
      ring
    · rw [if_neg ho, if_neg ho]
      simp

/-- The Type II sum `∑_{n > V} Λ(n) η₂(mn/x) e(αmn)` as a finite sum of `wt`. -/
theorem expSum_typeII (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) {M : ℕ}
    (hNM : ⌊x⌋₊ ≤ M) {m V : ℕ} (hm : 1 ≤ m) :
    expSum (fun n => if Odd n ∧ V < n then
        (((vonMangoldt n : ℝ) : ℂ) *
          ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
      ((m : ℕ) • α)
      = ∑ b ∈ Icc 1 M, (if Odd b ∧ V < b then (vonMangoldt b : ℂ) * wt α x (m * b) else 0) := by
  rw [expSum]
  refine (tsum_eq_sum (s := Icc 1 M)
    (f := fun n : ℕ => (if Odd n ∧ V < n then
        (((vonMangoldt n : ℝ) : ℂ) *
          ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0) *
        fourier (n : ℤ) (m • α)) (fun n hn => ?_)).trans ?_
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp
    · have hlt : ⌊x⌋₊ < n := by omega
      rw [etaTwo_div_eq_zero hx hm hlt]
      simp
  · refine sum_congr rfl fun n _ => ?_
    rw [fourier_nat_smul]
    by_cases ho : Odd n ∧ V < n
    · rw [if_pos ho, if_pos ho]
      simp only [wt]
      push_cast
      ring
    · rw [if_neg ho, if_neg ho]
      simp

/-- `∑_{n ≤ M odd} (f * g)(n) w(n) = ∑_{a, b ≤ M odd} f(a) g(b) w(ab)` for `w` vanishing beyond `M`. -/
theorem sum_odd_conv (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (M : ℕ)
    (hw : ∀ n, M < n → w n = 0) :
    ∑ n ∈ Finset.Icc 1 M, (if Odd n then ((f * g) n : ℂ) * w n else 0) =
      ∑ a ∈ Finset.Icc 1 M, if Odd a then ∑ b ∈ Finset.Icc 1 M,
        (if Odd b then (f a : ℂ) * g b * w (a * b) else 0) else 0 := by
  have hR : (∑ a ∈ Finset.Icc 1 M, if Odd a then ∑ b ∈ Finset.Icc 1 M,
        (if Odd b then (f a : ℂ) * g b * w (a * b) else 0) else 0) =
      ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ M),
        if Odd (p.1 * p.2) then (f p.1 : ℂ) * g p.2 * w (p.1 * p.2) else 0 := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · refine sum_congr rfl fun b _ => ?_
      by_cases hab : a * b ≤ M
      · simp [hab, Nat.odd_mul, ha]
      · simp [hab, hw _ (not_le.1 hab)]
    · refine (sum_eq_zero fun b _ => ?_).symm
      simp [Nat.odd_mul, ha]
  rw [hR, ← sum_fiberwise_of_maps_to (s := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
    (fun p : ℕ × ℕ => p.1 * p.2 ≤ M)) (t := Finset.Icc 1 M) (g := fun p : ℕ × ℕ => p.1 * p.2)]
  · refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hfib : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun p : ℕ × ℕ => p.1 * p.2 ≤ M)).filter
        (fun p : ℕ × ℕ => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
        have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
        have := (Finset.mem_Icc.1 hn).2
        refine ⟨⟨⟨⟨ha, ?_⟩, hb, ?_⟩, by omega⟩, h⟩
        · calc a ≤ a * b := Nat.le_mul_of_pos_right a hb
            _ ≤ M := by omega
        · calc b ≤ a * b := Nat.le_mul_of_pos_left b ha
            _ ≤ M := by omega
    rw [hfib, ArithmeticFunction.mul_apply]
    split_ifs with ho
    · push_cast
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [(Nat.mem_divisorsAntidiagonal.1 hp).1, if_pos ho]
    · exact (sum_eq_zero fun p hp =>
        by rw [(Nat.mem_divisorsAntidiagonal.1 hp).1, if_neg ho]).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (by have := hp.1.1.1; have := hp.1.2.1; positivity),
      hp.2⟩

/-- (a): the `Λ_{≤V}` term is `S_{0,∞}`. -/
theorem odd_part_a (α : AddCircle (1 : ℝ)) (x : ℝ) {V M : ℕ} (hVM : V ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (if Odd n then (((trunc vonMangoldt V) n : ℝ) : ℂ) * wt α x n else 0)
      = S0inf α x V := by
  simp only [S0inf]
  rw [sum_Icc_mono_of_zero hVM]
  · refine sum_congr rfl fun n hn => ?_
    rw [trunc_apply, if_pos (Finset.mem_Icc.1 hn).2]
  · intro n hn
    rw [trunc_apply, if_neg (not_le.2 hn)]
    simp

/-- (b): the `μ_{≤U} * log` term is `S_{I,1}` (`typeILog`). -/
theorem odd_part_b (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) {U M : ℕ} (hUM : U ≤ M)
    (hNM : ⌊x⌋₊ ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (if Odd n then
        (((trunc moebius U * ArithmeticFunction.log) n : ℝ) : ℂ) * wt α x n else 0)
      = typeILog α x (U : ℝ) := by
  have hw : ∀ n, M < n → wt α x n = 0 := by
    intro n hn
    have h0 : etaTwo ((n : ℝ) / x) = 0 := by
      simpa using etaTwo_div_eq_zero hx (m := 1) le_rfl (Nat.lt_of_le_of_lt hNM hn)
    rw [wt, h0]
    simp
  rw [sum_odd_conv _ _ _ M hw, typeILog, Nat.floor_natCast]
  rw [sum_Icc_mono_of_zero hUM]
  · refine sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
    by_cases hao : Odd a
    · rw [if_pos hao, if_pos hao, trunc_apply, if_pos (Finset.mem_Icc.1 ha).2]
      rw [expSum_typeILog α hx hNM ha1]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [ArithmeticFunction.log_apply]
      split_ifs with hb
      · push_cast
        rw [← Complex.ofReal_intCast]
        ac_rfl
      · simp
    · rw [if_neg hao, if_neg hao]
  · intro a ha
    rw [trunc_apply, if_neg (not_le.2 ha)]
    simp


/-- (c): the `μ_{≤U} * Λ_{≤V} * 1` term is `S_{I,2}` (`typeI2`). -/
theorem odd_part_c (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) {U V M : ℕ} (hUM : U ≤ M)
    (hVM : V ≤ M) (hNM : ⌊x⌋₊ ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (if Odd n then
        (((trunc moebius U * trunc vonMangoldt V * ArithmeticFunction.zeta) n : ℝ) : ℂ) *
          wt α x n else 0)
      = typeI2 α x (U : ℝ) (V : ℝ) := by
  have hw : ∀ n, M < n → wt α x n = 0 := by
    intro n hn
    have h0 : etaTwo ((n : ℝ) / x) = 0 := by
      simpa using etaTwo_div_eq_zero hx (m := 1) le_rfl (Nat.lt_of_le_of_lt hNM hn)
    rw [wt, h0]
    simp
  rw [show trunc moebius U * trunc vonMangoldt V * ArithmeticFunction.zeta =
      trunc vonMangoldt V * (trunc moebius U * ArithmeticFunction.zeta) by ring]
  rw [sum_odd_conv _ _ _ M hw, typeI2, Nat.floor_natCast, Nat.floor_natCast]
  rw [sum_Icc_mono_of_zero hVM]
  · refine sum_congr rfl fun v hv => ?_
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    by_cases hvo : Odd v
    · rw [if_pos hvo, if_pos hvo]
      rw [show (∑ b ∈ Finset.Icc 1 M, (if Odd b then
            (((trunc vonMangoldt V) v : ℝ) : ℂ) *
              (((trunc moebius U * ArithmeticFunction.zeta) b : ℝ) : ℂ) * wt α x (v * b)
            else 0))
          = (((trunc vonMangoldt V) v : ℝ) : ℂ) *
              ∑ b ∈ Finset.Icc 1 M, (if Odd b then
                (((trunc moebius U * ArithmeticFunction.zeta) b : ℝ) : ℂ) * wt α x (v * b)
                else 0) by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun b _ => ?_
        split_ifs <;> ring]
      rw [trunc_apply, if_pos (Finset.mem_Icc.1 hv).2]
      have hwv : ∀ n, M < n → wt α x (v * n) = 0 := by
        intro n hn
        have h0 : etaTwo (((v * n : ℕ) : ℝ) / x) = 0 := by
          simpa using etaTwo_div_eq_zero hx hv1 (Nat.lt_of_le_of_lt hNM hn)
        rw [wt, h0]
        simp
      rw [sum_odd_conv (trunc moebius U) ArithmeticFunction.zeta
        (fun n => wt α x (v * n)) M hwv]
      congr 1
      rw [sum_Icc_mono_of_zero hUM]
      · refine sum_congr rfl fun u hu => ?_
        have hu1 : 1 ≤ u := (Finset.mem_Icc.1 hu).1
        by_cases huo : Odd u
        · rw [trunc_apply, if_pos (Finset.mem_Icc.1 hu).2]
          congr 1
          rw [expSum_typeI2 α hx hNM (m := v * u) (Nat.one_le_iff_ne_zero.2 (by positivity))]
          rw [Finset.mul_sum]
          refine sum_congr rfl fun b hb => ?_
          have hb1 : 1 ≤ b := (Finset.mem_Icc.1 hb).1
          by_cases hbo : Odd b
          · have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) = 1 := by
              have h := ArithmeticFunction.zeta_apply_ne (x := b) (by omega : b ≠ 0)
              simpa using h
            rw [if_pos hbo, if_pos hbo, hz, Nat.mul_assoc]
            norm_num
          · rw [if_neg hbo, if_neg hbo]
            simp
        · rw [if_neg huo, if_neg huo]
      · intro u hu
        rw [trunc_apply, if_neg (not_le.2 hu)]
        simp
    · rw [if_neg hvo, if_neg hvo]
  · intro v hv
    rw [trunc_apply, if_neg (not_le.2 hv)]
    simp

/-- (d): the `μ_{>U} * Λ_{>V} * 1` term is `S_{II}` (`typeII`). -/
theorem odd_part_d (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) {U V M : ℕ}
    (hNM : ⌊x⌋₊ ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (if Odd n then
        (((((moebius : ArithmeticFunction ℝ) - trunc moebius U) *
          (vonMangoldt - trunc vonMangoldt V) * ArithmeticFunction.zeta) n : ℝ) : ℂ) *
          wt α x n else 0)
      = typeII α x U V := by
  have hw : ∀ n, M < n → wt α x n = 0 := by
    intro n hn
    have h0 : etaTwo ((n : ℝ) / x) = 0 := by
      simpa using etaTwo_div_eq_zero hx (m := 1) le_rfl (Nat.lt_of_le_of_lt hNM hn)
    rw [wt, h0]
    simp
  rw [show ((moebius : ArithmeticFunction ℝ) - trunc moebius U) *
      (vonMangoldt - trunc vonMangoldt V) * ArithmeticFunction.zeta =
      (((moebius : ArithmeticFunction ℝ) - trunc moebius U) * ArithmeticFunction.zeta) *
        (vonMangoldt - trunc vonMangoldt V) by ring]
  rw [sum_odd_conv _ _ _ M hw, typeII, sum_Icc_mono_of_zero hNM]
  · refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    by_cases hmo : Odd m
    · have hdiv : ((((moebius : ArithmeticFunction ℝ) - trunc moebius U) *
          ArithmeticFunction.zeta) m : ℝ)
          = ∑ d ∈ m.divisors.filter (U < ·), (moebius d : ℝ) := by
        rw [ArithmeticFunction.coe_mul_zeta_apply, sum_filter]
        refine sum_congr rfl fun d _ => ?_
        rw [sub_apply', trunc_apply]
        split_ifs with h1 h2 h2 <;> first | omega | simp
      rw [if_pos hmo, if_pos hmo, hdiv, Complex.ofReal_sum]
      rw [expSum_typeII α hx hNM (m := m) (V := V) hm1]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [sub_apply', trunc_apply]
      by_cases hno : Odd n
      · by_cases hnV : V < n
        · rw [if_neg (by omega : ¬ n ≤ V), if_pos hno, if_pos ⟨hno, hnV⟩]
          ring
        · rw [if_pos (by omega : n ≤ V), if_pos hno,
            if_neg (by tauto : ¬(Odd n ∧ V < n))]
          simp [sub_self]
      · by_cases hnV : V < n
        · rw [if_neg (by omega : ¬ n ≤ V), if_neg hno,
            if_neg (by tauto : ¬(Odd n ∧ V < n))]
          simp
        · rw [if_pos (by omega : n ≤ V), if_neg hno,
            if_neg (by tauto : ¬(Odd n ∧ V < n))]
          simp [sub_self]
    · rw [if_neg hmo, if_neg hmo]
  · intro m hmx
    split_ifs with hmo
    · refine sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hmul : m ≤ m * n := Nat.le_mul_of_pos_right m hn1
      have h0 : etaTwo (((m * n : ℕ) : ℝ) / x) = 0 := by
        simpa using etaTwo_div_eq_zero (m := 1) (n := m * n) hx le_rfl
          (lt_of_lt_of_le hmx hmul)
      rw [wt, h0]
      simp
    · simp



/-- The `Λ(n) e(α n) η₂(n/x)` sum is the finite sum over `n ≤ M`. -/
theorem S_eq_sum (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) (M : ℕ) (hM : ⌊x⌋₊ ≤ M) :
    coordinatedExpSum etaTwo x α = ∑ n ∈ Finset.Icc 1 M, (vonMangoldt n : ℂ) * wt α x n := by
  rw [coordinatedExpSum, expSum]
  refine (tsum_eq_sum (s := Finset.Icc 1 M)
    (f := fun n : ℕ => ((vonMangoldt n * etaTwo ((n : ℝ) / x) : ℝ) : ℂ) * fourier (n : ℤ) α)
    (fun n hn => ?_)).trans ?_
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp
    · have hn' : (1 : ℝ) ≤ (n : ℝ) / x := by
        have hxN : (n : ℝ) ≥ ⌊x⌋₊ + 1 := by
          have : ⌊x⌋₊ < n := by omega
          exact_mod_cast this
        have hxM : (⌊x⌋₊ : ℝ) + 1 > x := by
          have := Nat.lt_floor_add_one x
          linarith
        rw [le_div_iff₀ hx]
        linarith
      rw [etaTwo_eq_zero_of_one_le hn']
      simp
  · refine sum_congr rfl fun n _ => ?_
    simp only [wt]
    push_cast
    ring

theorem decomposition (α : AddCircle (1 : ℝ)) {x : ℝ} (hx : 0 < x) (U V : ℕ) :
    coordinatedExpSum etaTwo x α =
      typeILog α x (U : ℝ) - typeI2 α x (U : ℝ) (V : ℝ) + typeII α x U V +
        S0inf α x V + S0two α x := by
  set N := ⌊x⌋₊
  set M := N + U + V
  have hNM : N ≤ M := by omega
  have hwM : ∀ n, M < n → wt α x n = 0 := by
    intro n hn
    have : (1 : ℝ) ≤ (n : ℝ) / x := by
      have hlt : ⌊x⌋₊ < n := by omega
      have hcast : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hxM : (⌊x⌋₊ : ℝ) + 1 > x := by
        have := Nat.lt_floor_add_one x; linarith
      rw [le_div_iff₀ hx]; linarith
    rw [wt, etaTwo_eq_zero_of_one_le this]
    simp
  rw [S_eq_sum α hx M hNM]
  have hwN : ∀ n, N < n → wt α x n = 0 := by
    intro n hn
    have hlt : ⌊x⌋₊ < n := by omega
    have : (1 : ℝ) ≤ (n : ℝ) / x := by
      have hcast : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hxM : (⌊x⌋₊ : ℝ) + 1 > x := by
        have := Nat.lt_floor_add_one x; linarith
      rw [le_div_iff₀ hx]; linarith
    rw [wt, etaTwo_eq_zero_of_one_le this]
    simp
  have hsplit : ∑ n ∈ Finset.Icc 1 M, (vonMangoldt n : ℂ) * wt α x n =
      ∑ n ∈ Finset.Icc 1 M, (if Odd n then (vonMangoldt n : ℂ) * wt α x n else 0) +
      ∑ n ∈ Finset.Icc 1 M, (if Odd n then 0 else (vonMangoldt n : ℂ) * wt α x n) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have heven : ∑ n ∈ Finset.Icc 1 M, (if Odd n then 0 else (vonMangoldt n : ℂ) * wt α x n)
      = S0two α x := by
    rw [S0two, sum_Icc_mono_of_zero hNM]
    intro n hn
    split_ifs with ho
    · simp
    · rw [hwN n hn, mul_zero]
  have hV : ∀ n, (vonMangoldt n : ℂ) = ((trunc vonMangoldt V) n : ℝ) +
      ((trunc moebius U * ArithmeticFunction.log) n : ℝ) -
      ((trunc moebius U * trunc vonMangoldt V * ArithmeticFunction.zeta) n : ℝ) +
      ((((moebius : ArithmeticFunction ℝ) - trunc moebius U) *
        (vonMangoldt - trunc vonMangoldt V) * ArithmeticFunction.zeta) n : ℝ) := by
    intro n
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan U V)
    simp only [ArithmeticFunction.add_apply, sub_apply'] at h
    exact_mod_cast h
  have hodd : ∑ n ∈ Finset.Icc 1 M, (if Odd n then (vonMangoldt n : ℂ) * wt α x n else 0) =
      ∑ n ∈ Finset.Icc 1 M, (if Odd n then (((trunc vonMangoldt V) n : ℝ) : ℂ) * wt α x n else 0) +
      ∑ n ∈ Finset.Icc 1 M, (if Odd n then
        (((trunc moebius U * ArithmeticFunction.log) n : ℝ) : ℂ) * wt α x n else 0) -
      ∑ n ∈ Finset.Icc 1 M, (if Odd n then
        (((trunc moebius U * trunc vonMangoldt V * ArithmeticFunction.zeta) n : ℝ) : ℂ) *
          wt α x n else 0) +
      ∑ n ∈ Finset.Icc 1 M, (if Odd n then
        (((((moebius : ArithmeticFunction ℝ) - trunc moebius U) *
          (vonMangoldt - trunc vonMangoldt V) * ArithmeticFunction.zeta) n : ℝ) : ℂ) *
          wt α x n else 0) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs
    · rw [hV n]; ring
    · ring
  rw [hsplit, heven, hodd, odd_part_a α x (by omega : V ≤ M), odd_part_b α hx (by omega) hNM,
    odd_part_c α hx (by omega) (by omega) hNM, odd_part_d α hx hNM]
  ring


end Helfgott

open Helfgott in
/-- Vaughan decomposition of the minor-arc type sums (Theorem 3.1.1, second case). -/
theorem solution (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ) (hx : 0 < x) :
    coordinatedExpSum etaTwo x α =
      typeILog α x (U : ℝ) - typeI2 α x (U : ℝ) (V : ℝ) + typeII α x U V +
        S0inf α x V + S0two α x :=
  decomposition α hx U V
