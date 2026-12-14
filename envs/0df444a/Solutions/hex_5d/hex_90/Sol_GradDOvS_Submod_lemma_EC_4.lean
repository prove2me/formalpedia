-- Prove2me | solution 1 for GradDOvS.Submod.lemma_EC_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:29:10.50145+00:00
-- url     : https://prove2.me/submissions/c7b2446b-7496-48a0-b790-0dc206c5892e

import Mathlib
import Definitions.hex_80.hex_d4.Def_GradDOvS_Submod_Model

open MeasureTheory ProbabilityTheory

open GradDOvS.Submod

/-- Clamping a real number to `[0,1]` does not increase its distance to a point of `[0,1]`. -/
private lemma clamp_sq_le (y s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (max 0 (min 1 y) - s) ^ 2 ≤ (y - s) ^ 2 := by
  rcases le_total y 0 with hy | hy
  · -- `y ≤ 0`: the clamp is `0`, and `(y - s)² - s² = y² + 2 (-y) s ≥ 0`.
    have h1 : min 1 y = y := min_eq_right (by linarith)
    have h2 : max 0 y = 0 := max_eq_left hy
    rw [h1, h2]
    nlinarith [mul_nonneg (neg_nonneg.2 hy) hs0, sq_nonneg y]
  · rcases le_total y 1 with hy1 | hy1
    · -- `0 ≤ y ≤ 1`: the clamp is `y`.
      have h1 : min 1 y = y := min_eq_right hy1
      have h2 : max 0 y = y := max_eq_right hy
      rw [h1, h2]
    · -- `1 ≤ y`: the clamp is `1`, and `(y - s)² - (1 - s)² = (y - 1)² + 2 (y - 1) (1 - s) ≥ 0`.
      have h1 : min 1 y = 1 := min_eq_left hy1
      have h2 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
      rw [h1, h2]
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hs1), sq_nonneg (y - 1)]

theorem solution {d : ℕ} (T : ℕ) (hT : 1 ≤ T) (M : ℝ) (hM : 0 < M) (g x : ℕ → Fin d → ℝ)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ M) (hx0 : x 0 ∈ box d)
    (hstep : ∀ t < T, x (t + 1) = proj (x t - (1 / (M * Real.sqrt T)) • g t))
    (xstar : Fin d → ℝ) (hxstar : xstar ∈ box d) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∑ i, g t i * (x t i - xstar i) ≤ d * M / Real.sqrt T
    := by
  -- Notation: `r = √T` and `η = 1 / (M r)`, with `r > 0`, `r * r = T` and `(M r) η = 1`.
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hrpos : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
  have hr2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
  generalize Real.sqrt (T : ℝ) = r at hrpos hr2 hstep ⊢
  have hMr : 0 < M * r := mul_pos hM hrpos
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (M * r) := ⟨_, rfl⟩
  rw [← hη] at hstep
  have hηMr : (M * r) * η = 1 := by rw [hη]; field_simp
  have hxs0 : ∀ i, 0 ≤ xstar i := fun i => hxstar.1 i
  have hxs1 : ∀ i, xstar i ≤ 1 := fun i => hxstar.2 i
  -- One step of the potential `Φ_t = ∑ i, (x t i - xstar i) ^ 2`:
  -- `Φ_{t+1} ≤ Φ_t - 2 η ⟨g t, x t - xstar⟩ + d η² M²` for `t < T`.
  have hone : ∀ t < T, ∑ i, (x (t + 1) i - xstar i) ^ 2 ≤
      ∑ i, (x t i - xstar i) ^ 2 - 2 * η * ∑ i, g t i * (x t i - xstar i)
        + d * (η ^ 2 * M ^ 2) := by
    intro t ht
    have hsum : ∑ i, (x (t + 1) i - xstar i) ^ 2 ≤
        ∑ i : Fin d, ((x t i - xstar i) ^ 2 - 2 * η * (g t i * (x t i - xstar i))
          + η ^ 2 * M ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hxi : x (t + 1) i = max 0 (min 1 (x t i - η * g t i)) := by
        rw [hstep t ht]
        rfl
      rw [hxi]
      have h1 := clamp_sq_le (x t i - η * g t i) (xstar i) (hxs0 i) (hxs1 i)
      have habs := abs_le.1 (hg t ht i)
      have h2 : (g t i) ^ 2 ≤ M ^ 2 := sq_le_sq' habs.1 habs.2
      have h3 : (x t i - η * g t i - xstar i) ^ 2 =
          (x t i - xstar i) ^ 2 - 2 * η * (g t i * (x t i - xstar i)) + η ^ 2 * (g t i) ^ 2 := by
        ring
      have h4 : η ^ 2 * (g t i) ^ 2 ≤ η ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg η)
      linarith
    have heq : ∑ i : Fin d, ((x t i - xstar i) ^ 2 - 2 * η * (g t i * (x t i - xstar i))
          + η ^ 2 * M ^ 2) =
        ∑ i, (x t i - xstar i) ^ 2 - 2 * η * ∑ i, g t i * (x t i - xstar i)
          + d * (η ^ 2 * M ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  -- Telescoping: `2 η ∑_{t<n} ⟨g t, x t - xstar⟩ ≤ Φ_0 - Φ_n + n d η² M²` for `n ≤ T`.
  have htel : ∀ n, n ≤ T → 2 * η * ∑ t ∈ Finset.range n, ∑ i, g t i * (x t i - xstar i) ≤
      ∑ i, (x 0 i - xstar i) ^ 2 - ∑ i, (x n i - xstar i) ^ 2
        + n * (d * (η ^ 2 * M ^ 2)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.le_of_succ_le hn)
      have h2 := hone n (Nat.lt_of_succ_le hn)
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linarith
  have hfin := htel T le_rfl
  -- The initial potential is at most `d`, and the final one is nonnegative.
  have hΦ0 : ∑ i, (x 0 i - xstar i) ^ 2 ≤ d := by
    have hle : ∑ i, (x 0 i - xstar i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have a0 : 0 ≤ x 0 i := hx0.1 i
      have a1 : x 0 i ≤ 1 := hx0.2 i
      have b0 := hxs0 i
      have b1 := hxs1 i
      have hsq : (x 0 i - xstar i) ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith) (by linarith)
      rwa [one_pow] at hsq
    have hcard : ∑ _i : Fin d, (1 : ℝ) = d := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hΦT : 0 ≤ ∑ i, (x T i - xstar i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  -- The step size is tuned so that `T η² M² = 1`, hence the accumulated error is exactly `d`.
  have hTη : (T : ℝ) * (d * (η ^ 2 * M ^ 2)) = d := by
    have h : (T : ℝ) * (d * (η ^ 2 * M ^ 2)) = d * (((M * r) * η) ^ 2) := by
      rw [← hr2]; ring
    rw [h, hηMr, one_pow, mul_one]
  -- Therefore `2 η S ≤ 2 d`, i.e. `η S ≤ d`, for `S = ∑_{t<T} ⟨g t, x t - xstar⟩`.
  have hηS : η * ∑ t ∈ Finset.range T, ∑ i, g t i * (x t i - xstar i) ≤ d := by
    linarith
  -- Multiply by `M r = 1 / η` to get `S ≤ d M r`.
  have hS : ∑ t ∈ Finset.range T, ∑ i, g t i * (x t i - xstar i) ≤ d * M * r := by
    have h : ∑ t ∈ Finset.range T, ∑ i, g t i * (x t i - xstar i) =
        (M * r) * (η * ∑ t ∈ Finset.range T, ∑ i, g t i * (x t i - xstar i)) := by
      rw [← mul_assoc, hηMr, one_mul]
    rw [h]
    calc (M * r) * (η * ∑ t ∈ Finset.range T, ∑ i, g t i * (x t i - xstar i))
        ≤ (M * r) * d := mul_le_mul_of_nonneg_left hηS hMr.le
      _ = d * M * r := by ring
  -- Divide by `T = r * r`.
  have hTinv : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∑ i, g t i * (x t i - xstar i)
      ≤ (1 / (T : ℝ)) * (d * M * r) := mul_le_mul_of_nonneg_left hS hTinv
    _ = d * M / r := by
      rw [← hr2]
      field_simp
