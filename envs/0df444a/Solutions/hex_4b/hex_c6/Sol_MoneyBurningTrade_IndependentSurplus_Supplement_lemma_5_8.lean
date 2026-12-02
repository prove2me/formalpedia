-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T14:10:59.477418+00:00
-- url     : https://prove2.me/submissions/785c8f3b-3c86-4446-be7d-2198daaac2d0

import Mathlib
import Definitions.hex_d6.hex_55.Def_MoneyBurningTrade_IndependentSurplus_Supplement_GeometricLaw
import Definitions.hex_45.hex_7e.Def_MoneyBurningTrade_IndependentSurplus_IsDSIC
import Definitions.hex_6e.hex_45.Def_MoneyBurningTrade_IndependentSurplus_IsIR
import Definitions.hex_ae.hex_a2.Def_MoneyBurningTrade_IndependentSurplus_IsWBB

open MeasureTheory

set_option autoImplicit false

namespace Sol_MBT_5_8

open Finset

/-- The purely arithmetic core. `Φ j` is the buyer's payment minus `q_0 · x` at the
profile `(q_0, q_j)`, `Y j = x(q_0, q_j)`, and `x (c+1) = x(q_c, q_{c+1})`. -/
lemma core (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 2 ≤ R) (q Φ Y x : ℕ → ℝ)
    (hq : ∀ j, 0 < q j) (hqs : ∀ j, q (j + 1) = R * q j)
    (hΦ0 : Φ 0 ≤ 0)
    (hΦs : ∀ c, c < n → Φ (c + 1) ≤ Φ c + q (c + 1) * (Y (c + 1) - Y c))
    (hY0 : 0 ≤ Y 0) (hYn : Y n ≤ 1)
    (hx : ∀ c, c < n → (q c - q 0) * x (c + 1) ≤ Φ (c + 1))
    (hx0 : ∀ c, c < n → 0 ≤ x (c + 1)) (hx1 : x 1 ≤ 1) :
    ∑ c ∈ range n, x (c + 1) ≤ 5 * R := by
  have hR0 : 0 < R := by linarith
  have hq0le : ∀ c, q 0 ≤ q c := by
    intro c
    induction c with
    | zero => exact le_refl _
    | succ c ih => rw [hqs]; nlinarith [hq c]
  have hq2 : ∀ c, 1 ≤ c → 2 * q 0 ≤ q c := by
    intro c hc
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [hqs]; nlinarith [hq0le d, hq 0]
  set H : ℕ → ℝ := fun j => Φ j / q j with hHdef
  have hrec : ∀ c, c < n → H (c + 1) ≤ H c / R + (Y (c + 1) - Y c) := by
    intro c hc
    simp only [hHdef]
    have hqc := hq c
    rw [hqs, div_le_iff₀ (by positivity)]
    have e : (Φ c / q c / R + (Y (c + 1) - Y c)) * (R * q c)
        = Φ c + R * q c * (Y (c + 1) - Y c) := by
      field_simp
    rw [e]
    have := hΦs c hc
    rw [hqs] at this
    linarith
  have hHnn : ∀ c, c < n → 0 ≤ H (c + 1) := by
    intro c hc
    apply div_nonneg _ (hq _).le
    have := hx c hc
    nlinarith [hq0le c, hx0 c hc]
  have hH0 : H 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΦ0 (hq 0).le
  -- telescoping inequality
  have hind : ∀ m, m ≤ n →
      ∑ c ∈ range m, H (c + 1) - (1 / R) * ∑ c ∈ range m, H c ≤ Y m - Y 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hrec m (by omega)
      rw [sum_range_succ, sum_range_succ]
      have : H m / R = (1 / R) * H m := by ring
      linarith
  have htel : ∑ c ∈ range n, H c + H n = H 0 + ∑ c ∈ range n, H (c + 1) := by
    rw [← sum_range_succ, sum_range_succ', add_comm]
  set S := ∑ c ∈ range n, H (c + 1) with hS
  have hSnn : 0 ≤ S := sum_nonneg (fun c hc => hHnn c (mem_range.1 hc))
  have hHn : 0 ≤ H n := by
    obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [hd]; exact hHnn d (by omega)
  have hS2 : S ≤ 2 := by
    have h := hind n le_rfl
    have hsum : ∑ c ∈ range n, H c = H 0 + S - H n := by linarith
    rw [hsum] at h
    have h3 : (1 / R) * (H 0 - H n) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
    have h4 : S - (1 / R) * S ≤ 1 := by nlinarith
    have h5 : (1 / R) * S ≤ (1 / 2) * S := by
      apply mul_le_mul_of_nonneg_right _ hSnn
      exact one_div_le_one_div_of_le (by norm_num) hR
    linarith
  -- per-term bound
  have hterm : ∀ c ∈ range n,
      x (c + 1) ≤ 2 * R * H (c + 1) + (if c = 0 then 1 else 0) := by
    intro c hc
    have hc' := mem_range.1 hc
    by_cases h0 : c = 0
    · subst h0
      simp only [if_true]
      have := hHnn 0 hc'
      nlinarith
    · simp only [h0, if_false, add_zero]
      have hqc := hq c
      have e : 2 * R * H (c + 1) = 2 * Φ (c + 1) / q c := by
        simp only [hHdef]; rw [hqs]; field_simp
      rw [e, le_div_iff₀ hqc]
      have h1 := hx c hc'
      have h2 := hq2 c (by omega)
      have h3 := hx0 c hc'
      nlinarith
  calc ∑ c ∈ range n, x (c + 1)
      ≤ ∑ c ∈ range n, (2 * R * H (c + 1) + (if c = 0 then 1 else 0)) := sum_le_sum hterm
    _ = 2 * R * S + 1 := by
        rw [sum_add_distrib, ← mul_sum]
        have h0 : (0 : ℕ) ∈ range n := mem_range.2 (by omega)
        simp [h0, hS]
    _ ≤ 5 * R := by nlinarith

end Sol_MBT_5_8

open MoneyBurningTrade.IndependentSurplus MoneyBurningTrade.IndependentSurplus.Supplement in
theorem solution (n : ℕ) (hn : 4 ≤ n) (T : Set ℝ) (hT0 : T ⊆ Set.Ici 0) (hT : T.OrdConnected)
    (hq0 : geomGrid n 0 ∈ T) (hq1 : (1 : ℝ) ∈ T) (M : SecondBestBT.Mechanism)
    (hM : IsMechanism T M) (hdsic : IsDSIC T M) (hir : IsIR T M) (hwbb : IsWBB T M) :
    ∑ i ∈ Finset.Icc 1 n, M.x (geomGrid n (i - 1), geomGrid n i) ≤ 5 * geomRatio n := by
  set R := geomRatio n with hRdef
  set q : ℕ → ℝ := fun j => geomGrid n j with hqdef
  have hR2 : 2 ≤ R := by
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [hRdef, geomRatio, ← hs]; exact Real.sqrt_le_sqrt h4
  have hR0 : 0 < R := by linarith
  have hq : ∀ j, 0 < q j := fun j => by
    simp only [hqdef, geomGrid]; exact zpow_pos hR0 _
  have hqs : ∀ j, q (j + 1) = R * q j := by
    intro j
    simp only [hqdef, geomGrid]
    rw [← hRdef]
    push_cast
    rw [show ((j : ℤ) + 1 - n) = ((j : ℤ) - n) + 1 by ring, zpow_add_one₀ hR0.ne']
    ring
  have hqn : q n = 1 := by simp [hqdef, geomGrid]
  have hmono : Monotone q := by
    apply monotone_nat_of_le_succ
    intro j; rw [hqs]; nlinarith [hq j]
  have hmem : ∀ j, j ≤ n → q j ∈ T := by
    intro j hj
    apply hT.out hq0 hq1
    exact ⟨hmono (Nat.zero_le j), hqn ▸ hmono hj⟩
  -- reindex the sum
  have hreidx : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, M.x (geomGrid n (i - 1), geomGrid n i)
      = ∑ c ∈ Finset.range m, M.x (q c, q (c + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      simp [hqdef]
  rw [hreidx n]
  have key := Sol_MBT_5_8.core n (by omega) R hR2 q
    (fun j => M.pB (q 0, q j) - q 0 * M.x (q 0, q j))
    (fun j => M.x (q 0, q j))
    (fun j => M.x (q (j - 1), q j)) hq hqs
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using key
  · -- Φ 0 ≤ 0 : buyer IR at (q0, q0)
    have := (hir (q 0) (hmem 0 (by omega)) (q 0) (hmem 0 (by omega))).1
    linarith
  · intro c hc
    have hc0 := hmem 0 (by omega)
    have hcc := hmem c (by omega)
    have hc1 := hmem (c + 1) (by omega)
    have d1 := hdsic.1 (q (c + 1)) hc1 (q c) hcc (q 0) hc0
    have d2 := hdsic.1 (q c) hcc (q (c + 1)) hc1 (q 0) hc0
    have hgap : q c < q (c + 1) := by rw [hqs]; nlinarith [hq c]
    have hYm : M.x (q 0, q c) ≤ M.x (q 0, q (c + 1)) := by nlinarith
    nlinarith [hq 0]
  · exact (hM.2.2.2 (q 0) (hmem 0 (by omega)) (q 0) (hmem 0 (by omega))).1
  · exact (hM.2.2.2 (q 0) (hmem 0 (by omega)) (q n) (hmem n le_rfl)).2
  · intro c hc
    simp only [Nat.add_sub_cancel]
    have hc0 := hmem 0 (by omega)
    have hcc := hmem c (by omega)
    have hc1 := hmem (c + 1) (by omega)
    have s1 := hdsic.2 (q 0) hc0 (q c) hcc (q (c + 1)) hc1
    have s2 := (hir (q c) hcc (q (c + 1)) hc1).2
    have w := hwbb (q 0) hc0 (q (c + 1)) hc1
    nlinarith
  · intro c hc
    simp only [Nat.add_sub_cancel]
    exact (hM.2.2.2 (q c) (hmem c (by omega)) (q (c + 1)) (hmem (c + 1) (by omega))).1
  · simp only [Nat.sub_self]
    exact (hM.2.2.2 (q 0) (hmem 0 (by omega)) (q 1) (hmem 1 (by omega))).2
