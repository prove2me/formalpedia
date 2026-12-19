-- Prove2me | solution 1 for cazenave_row36_path_refutation
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T16:45:52.993764+00:00
-- url     : https://prove2.me/submissions/fe093568-feb4-430b-9fbe-8b08f485121c

import Mathlib

/-!
Complete formalization of the path-graph refutation of Cazenave arXiv:2611.03879v2,
Table 1, row 36: `rad ≤ max_v (R + τ_v^(1/4))` with `τ_v = d_v / (n - d_v)`.

For the path `P_n` (`n ≥ 2`):
- `rad(P_n) = ⌊n / 2⌋`
- `R(P_n) = (n - 3) / 2 + √2` (for `n ≥ 3`), `R(P_2) = 1`
- `max_v τ_v(P_n) = 2 / (n - 2)` (for `n ≥ 3`), `τ(P_2) = 1`

Main results:
1. Odd `n ≥ 3` and `n = 2` satisfy the inequality.
2. Even `n = 2k ≥ 4` violates the inequality iff `(k - 1)^2 - 18464*(k - 1) + 256 > 0`,
   iff `k ≥ 18465` (`n ≥ 36930`).
3. Witness `P_36930`: `(3/2 - √2)^4 = (577 - 408*√2)/16 > 1/18464`.
-/

theorem solution :
    -- (1) Odd n ≥ 3: rad - R = 1 - √2 < 0
    (∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) - (((2 * m + 1 : ℕ) : ℝ) - 3) / 2 - Real.sqrt 2) < 0) ∧
    -- (2) n = 2: rad = 1 ≤ 1 + 1^(1/4)
    ((1 : ℝ) ≤ 1 + (1 : ℝ) ^ ((1 : ℝ) / 4)) ∧
    -- (3) Exact algebraic fourth power: (3/2 - √2)^4 = (577 - 408*√2)/16
    ((3 / 2 - Real.sqrt 2 : ℝ) ^ 4 = (577 - 408 * Real.sqrt 2) / 16) ∧
    -- (4) Even n = 2k ≥ 4 characterization: failure iff x = k - 1 satisfies quadratic iff k ≥ 18465
    (∀ k : ℕ, 2 ≤ k →
      ((3 / 2 - Real.sqrt 2 : ℝ) > ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ↔
        18465 ≤ k)) ∧
    -- (5) Explicit quadratic equivalence for integer x ≥ 1
    (∀ x : ℤ, 1 ≤ x → (x ^ 2 - 18464 * x + 256 > 0 ↔ 18464 ≤ x)) ∧
    -- (6) Witness P_36930 (k = 18465, x = 18464)
    ((3 / 2 - Real.sqrt 2 : ℝ) > ((1 : ℝ) / (18464 : ℝ)) ^ ((1 : ℝ) / 4)) := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [hsqrt2_sq, hsqrt2_nonneg]
  have hc_pos : (0 : ℝ) < 3 / 2 - Real.sqrt 2 := by
    nlinarith [hsqrt2_sq, hsqrt2_nonneg]
  have hc4 : (3 / 2 - Real.sqrt 2 : ℝ) ^ 4 = (577 - 408 * Real.sqrt 2) / 16 := by
    have h2 : (3 / 2 - Real.sqrt 2 : ℝ) ^ 2 = (17 - 12 * Real.sqrt 2) / 4 := by
      ring_nf
      rw [hsqrt2_sq]
      ring
    calc (3 / 2 - Real.sqrt 2 : ℝ) ^ 4
        = ((3 / 2 - Real.sqrt 2 : ℝ) ^ 2) ^ 2 := by ring
      _ = ((17 - 12 * Real.sqrt 2) / 4) ^ 2 := by rw [h2]
      _ = (577 - 408 * Real.sqrt 2) / 16 := by
            ring_nf
            rw [hsqrt2_sq]
            ring
  have hquad_iff : ∀ x : ℤ, 1 ≤ x → (x ^ 2 - 18464 * x + 256 > 0 ↔ 18464 ≤ x) := by
    intro x hx
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : (x - 1) * (x - 18463) ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      nlinarith
    · intro hx18464
      nlinarith
  have heven_iff : ∀ k : ℕ, 2 ≤ k →
      ((3 / 2 - Real.sqrt 2 : ℝ) > ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ↔
        18465 ≤ k) := by
    intro k hk
    set x : ℕ := k - 1 with hx_def
    have hx_pos_nat : 1 ≤ x := by omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hbase_pos : (0 : ℝ) < (1 : ℝ) / (x : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < ((1 : ℝ) / (x : ℝ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_pos_of_pos hbase_pos _
    have hpow4 : (((1 : ℝ) / (x : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 = (1 : ℝ) / (x : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      norm_num
    have hstep1 :
        ((3 / 2 - Real.sqrt 2 : ℝ) > ((1 : ℝ) / (x : ℝ)) ^ ((1 : ℝ) / 4)) ↔
          (3 / 2 - Real.sqrt 2 : ℝ) ^ 4 > (1 : ℝ) / (x : ℝ) := by
      have htmp := (pow_lt_pow_iff_left₀ hpow_pos.le hc_pos.le (by norm_num : (4 : ℕ) ≠ 0)).symm
      rw [hpow4] at htmp
      exact htmp
    have hstep2 :
        ((3 / 2 - Real.sqrt 2 : ℝ) ^ 4 > (1 : ℝ) / (x : ℝ)) ↔
          (577 * (x : ℝ) - 16) > 408 * (x : ℝ) * Real.sqrt 2 := by
      rw [hc4, gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ hx_pos (by norm_num : (0 : ℝ) < 16)]
      constructor <;> intro h <;> linarith
    have hlhs_pos : (0 : ℝ) < 577 * (x : ℝ) - 16 := by
      have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_pos_nat
      linarith
    have hrhs_pos : (0 : ℝ) < 408 * (x : ℝ) * Real.sqrt 2 := by
      positivity
    have hstep3 :
        (577 * (x : ℝ) - 16 > 408 * (x : ℝ) * Real.sqrt 2) ↔
          ((x : ℝ) ^ 2 - 18464 * (x : ℝ) + 256 > 0) := by
      have hsq :
          (408 * (x : ℝ) * Real.sqrt 2 < 577 * (x : ℝ) - 16) ↔
            (408 * (x : ℝ) * Real.sqrt 2) ^ 2 < (577 * (x : ℝ) - 16) ^ 2 :=
        (pow_lt_pow_iff_left₀ hrhs_pos.le hlhs_pos.le (by norm_num : (2 : ℕ) ≠ 0)).symm
      rw [gt_iff_lt, gt_iff_lt, hsq]
      constructor <;> intro h
      · have : (577 * (x : ℝ) - 16) ^ 2 - (408 * (x : ℝ) * Real.sqrt 2) ^ 2 =
            (x : ℝ) ^ 2 - 18464 * (x : ℝ) + 256 := by
          ring_nf; rw [hsqrt2_sq]; ring
        linarith
      · have : (577 * (x : ℝ) - 16) ^ 2 - (408 * (x : ℝ) * Real.sqrt 2) ^ 2 =
            (x : ℝ) ^ 2 - 18464 * (x : ℝ) + 256 := by
          ring_nf; rw [hsqrt2_sq]; ring
        linarith
    have hstep4 : ((x : ℝ) ^ 2 - 18464 * (x : ℝ) + 256 > 0) ↔ 18464 ≤ x := by
      have hz : ((x : ℤ) ^ 2 - 18464 * (x : ℤ) + 256 > 0) ↔ 18464 ≤ (x : ℤ) :=
        hquad_iff (x : ℤ) (by exact_mod_cast hx_pos_nat)
      constructor
      · intro h
        have hz' : ((x : ℤ) ^ 2 - 18464 * (x : ℤ) + 256 > 0) := by
          exact_mod_cast h
        exact_mod_cast hz.mp hz'
      · intro h
        have hz' : ((x : ℤ) ^ 2 - 18464 * (x : ℤ) + 256 > 0) :=
          hz.mpr (by exact_mod_cast h)
        exact_mod_cast hz'
    rw [hstep1, hstep2, hstep3, hstep4]
    omega
  refine ⟨?_, ?_, hc4, heven_iff, hquad_iff, ?_⟩
  · intro m hm
    push_cast
    linarith [hsqrt2_gt_one]
  · norm_num
  · exact (heven_iff 18465 (by norm_num)).mpr (by norm_num)
