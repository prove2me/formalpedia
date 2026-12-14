-- Prove2me | solution 1 for SimpleOmega94.strict_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:36:33.164409+00:00
-- url     : https://prove2.me/submissions/c3b8c93f-2dcd-43bf-bedc-d9a164e52bfa

import Definitions.hex_13.hex_e3.Def_mme_duality
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Filter Topology BigOperators

namespace SimpleOmega94.StrictComp

private lemma strict_comparison_proof {R : Type 1} [CommSemiring R] (P : MME.StrassenPreorder R)
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : ∀ φ : MME.AsymptoticSpectrumPoint R P, φ a < φ b) :
    ∃ C : ℕ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → P.le (a ^ j) ((C : R) * b ^ j) := by
  -- Every spectrum point satisfies `φ b ≥ 1 > 0` (since `b ≠ 0` gives `1 ≤ b`).
  have h1b : P.le (1 : R) b := by
    rcases P.lower_archimedean b with h | h
    · exact absurd h hb
    · exact h
  have hφb_ge1 : ∀ φ : MME.AsymptoticSpectrumPoint R P, (1 : ℝ) ≤ φ b := fun φ => by
    have := φ.monotone' h1b
    rwa [map_one] at this
  have hφb_pos : ∀ φ : MME.AsymptoticSpectrumPoint R P, 0 < φ b := fun φ =>
    lt_of_lt_of_le zero_lt_one (hφb_ge1 φ)
  have hφa_nonneg : ∀ φ : MME.AsymptoticSpectrumPoint R P, 0 ≤ φ a := fun φ =>
    MME.AsymptoticSpectrumPoint.nonneg φ a
  -- By compactness of the nonempty spectrum, `φ ↦ φ a / φ b` attains a maximum `< 1`.
  have hcont : Continuous (fun φ : MME.AsymptoticSpectrumPoint R P => φ a / φ b) :=
    (MME.AsymptoticSpectrumPoint.continuous_eval a).div
      (MME.AsymptoticSpectrumPoint.continuous_eval b) (fun φ => ne_of_gt (hφb_pos φ))
  have : Nonempty (MME.AsymptoticSpectrumPoint R P) := MME.mme_spectrum_nonempty P
  obtain ⟨φ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  set ρ : ℝ := φ₀ a / φ₀ b
  have hρ_nonneg : 0 ≤ ρ := div_nonneg (hφa_nonneg φ₀) (le_of_lt (hφb_pos φ₀))
  have hρ_lt1 : ρ < 1 := (div_lt_one (hφb_pos φ₀)).mpr (hlt φ₀)
  -- Pick `r ≥ 1` so that `2 * ρ ^ r ≤ 1`.
  have htend : Tendsto (fun r : ℕ => ρ ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt1
  have hev : ∀ᶠ r : ℕ in atTop, ρ ^ r < (1 / 2 : ℝ) :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let r : ℕ := max R₀ 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hρr : 2 * ρ ^ r ≤ 1 := by
    have hlt2 := hR₀ r (le_max_left _ _)
    linarith
  -- Hence `φ (2 * a ^ r) ≤ φ (b ^ r)` for every spectrum point `φ`.
  have hspec : ∀ φ : MME.AsymptoticSpectrumPoint R P,
      φ ((2 : R) * a ^ r) ≤ φ (b ^ r) := by
    intro φ
    have hrat : φ a / φ b ≤ ρ := hmax (Set.mem_univ φ)
    have hpow : (φ a / φ b) ^ r ≤ ρ ^ r :=
      pow_le_pow_left₀ (div_nonneg (hφa_nonneg φ) (le_of_lt (hφb_pos φ))) hrat r
    have hmul : 2 * (φ a / φ b) ^ r ≤ 1 := by linarith
    have hbpow_pos : 0 < (φ b) ^ r := pow_pos (hφb_pos φ) r
    rw [div_pow] at hmul
    have hmul2 : 2 * (φ a) ^ r ≤ (φ b) ^ r := by
      have := mul_le_mul_of_nonneg_right hmul (le_of_lt hbpow_pos)
      rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hbpow_pos), one_mul] at this
    rw [map_mul, map_ofNat, map_pow, map_pow]
    exact hmul2
  -- Strassen duality gives `AsymptoticLe P (2 * a ^ r) (b ^ r)`.
  have hasymp : MME.AsymptoticLe P ((2 : R) * a ^ r) (b ^ r) :=
    (MME.StrassenPreorder.asymptoticLe_iff_spectrum_le P ((2 : R) * a ^ r) (b ^ r)).mpr hspec
  obtain ⟨f, hf_subexp, hf_le⟩ := hasymp
  -- Since `f` is subexponential (`f n ≤ (3/2)^n` eventually), pick `n ≥ 1` with `f n ≤ 2 ^ n`.
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hf_subexp (1 / 2 : ℝ) (by norm_num))
  let n : ℕ := max N₀ 1
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfn_le : f n ≤ 2 ^ n := by
    have h1 : (f n : ℝ) ≤ (1 + 1 / 2 : ℝ) ^ (n : ℝ) := hN₀ n (le_max_left _ _)
    rw [Real.rpow_natCast] at h1
    have h2 : (1 + 1 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h3 : (f n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  -- From `((2 * a^r)^n) ≤ f n * (b^r)^n ≤ 2^n * (b^r)^n`, set `N := r * n ≥ 1`.
  let N : ℕ := r * n
  have hN_pos : 0 < N := Nat.mul_pos hr_pos hn_pos
  have hpow_le : P.le (((2 ^ n : ℕ) : R) * a ^ N) (((2 ^ n : ℕ) : R) * b ^ N) := by
    have h1 := hf_le n
    rw [mul_pow, ← pow_mul, ← pow_mul] at h1
    have h2cast : ((2 : R) ^ n) = ((2 ^ n : ℕ) : R) := by push_cast; rfl
    rw [h2cast] at h1
    have hnat : P.le ((f n : R)) (((2 ^ n : ℕ) : R)) := (P.nat_order_embedding (f n) (2 ^ n)).mpr hfn_le
    have h2 : P.le ((f n : R) * b ^ N) (((2 ^ n : ℕ) : R) * b ^ N) :=
      P.mul_right _ _ hnat (b ^ N)
    exact P.le_trans _ _ _ h1 h2
  -- Define `W := 2^n * ∑_{i < N} a^i * b^(N - 1 - i)`. Then `W * a ≤ W * b`!
  let W : R := ((2 ^ n : ℕ) : R) * ∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)
  have hWa_le_Wb : P.le (W * a) (W * b) := by
    -- Split `W * a` as `2^n * a^N + mid` and `W * b` as `2^n * b^N + mid`!
    obtain ⟨M, hNM⟩ : ∃ M : ℕ, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN_pos)
    let mid : R := ((2 ^ n : ℕ) : R) * ∑ i ∈ Finset.range M, a ^ (i + 1) * b ^ (M - i)
    have hWa_eq : W * a = ((2 ^ n : ℕ) : R) * a ^ N + mid := by
      simp only [W, mid, hNM]
      rw [mul_assoc, Finset.sum_mul, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, mul_one, ← pow_succ, mul_add, add_comm]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_right_comm, ← pow_succ]
    have hWb_eq : W * b = ((2 ^ n : ℕ) : R) * b ^ N + mid := by
      simp only [W, mid, hNM]
      rw [mul_assoc, Finset.sum_mul, Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero,
        pow_zero, one_mul, ← pow_succ, mul_add, add_comm]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiM : i < M := Finset.mem_range.mp hi
      have hsub : M - (i + 1) + 1 = M - i := by omega
      rw [mul_assoc, ← pow_succ, hsub]
    rw [hWa_eq, hWb_eq]
    exact P.add_right _ _ hpow_le mid
  -- By induction on `j`, `W * a^j ≤ W * b^j` for all `j`.
  have hW_pow : ∀ j : ℕ, P.le (W * a ^ j) (W * b ^ j) := by
    intro j
    induction j with
    | zero => simp [P.le_refl]
    | succ j ih =>
      have hstep1 : P.le (W * a ^ (j + 1)) (W * b ^ j * a) := by
        rw [pow_succ, ← mul_assoc]
        exact P.mul_right _ _ ih a
      have hstep2 : P.le (W * b ^ j * a) (W * b ^ (j + 1)) := by
        rw [show W * b ^ j * a = W * a * b ^ j by ring,
          show W * b ^ (j + 1) = W * b * b ^ j by ring]
        exact P.mul_right _ _ hWa_le_Wb (b ^ j)
      exact P.le_trans _ _ _ hstep1 hstep2
  -- Show `W ≠ 0` (so `1 ≤ W`), and `W ≤ rank P W` with `0 < rank P W`.
  have hW_ne : W ≠ 0 := by
    intro hW0
    have hφ0 : φ₀ W = 0 := by rw [hW0, map_zero]
    have hterm0 : P.le (b ^ (N - 1)) (∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)) := by
      obtain ⟨M, hNM⟩ : ∃ M : ℕ, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN_pos)
      rw [hNM, Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
      have h0 := P.zero_le (∑ k ∈ Finset.range M, a ^ (k + 1) * b ^ (M - (k + 1)))
      have := P.add_right _ _ h0 (b ^ M)
      rwa [zero_add] at this
    have h1_le_bN : P.le (1 : R) (b ^ (N - 1)) :=
      MME.StrassenPreorder.one_le_pow_of_ne_zero P hb (N - 1)
    have h1_le_sum : P.le (1 : R) (∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)) :=
      P.le_trans _ _ _ h1_le_bN hterm0
    have hφsum : (1 : ℝ) ≤ φ₀ (∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)) := by
      have := φ₀.monotone' h1_le_sum; rwa [map_one] at this
    have hφW : φ₀ W = ((2 ^ n : ℕ) : ℝ) * φ₀ (∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)) := by
      simp only [W, map_mul, map_natCast]
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    nlinarith
  have h1_le_W : P.le (1 : R) W := by
    rcases P.lower_archimedean W with h | h
    · exact absurd h hW_ne
    · exact h
  let C : ℕ := MME.StrassenPreorder.rank P W
  have hC_pos : 0 < C := MME.StrassenPreorder.one_le_rank_of_ne_zero P hW_ne
  refine ⟨C, hC_pos, fun j _ => ?_⟩
  have h1 : P.le (a ^ j) (W * a ^ j) := by
    have := P.mul_right 1 W h1_le_W (a ^ j)
    rwa [one_mul] at this
  have h2 : P.le (W * b ^ j) ((C : R) * b ^ j) :=
    P.mul_right W (C : R) (MME.StrassenPreorder.le_rank P W) (b ^ j)
  exact P.le_trans _ _ _ h1 (P.le_trans _ _ _ (hW_pow j) h2)

end SimpleOmega94.StrictComp

open SimpleOmega94.StrictComp in
theorem solution {R : Type 1} [CommSemiring R] (P : MME.StrassenPreorder R)
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : ∀ φ : MME.AsymptoticSpectrumPoint R P, φ a < φ b) :
    ∃ C : ℕ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → P.le (a ^ j) ((C : R) * b ^ j) :=
  strict_comparison_proof P a b ha hb hlt
