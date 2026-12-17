-- Prove2me | solution 1 for MounirSy.MainHannaDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:19.415335+00:00
-- url     : https://prove2.me/submissions/a8488454-2686-4a61-ac9a-6b56b31f1dfd

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/005-hanna-diagonal/HannaDiagonal.lean
import Definitions.hex_3d.hex_4e.Def_MounirSy_HannaDiagonal
/-!
# A binomial recurrence for OEIS A137644
Mounir Sy

The proof uses rational arithmetic, finite sums and an explicit telescoping
identity. The upper limits and both endpoint terms are part of the proof.
-/

namespace HannaDiagonal
open Finset



/-- Out-of-range binomial coefficients vanish with this choice of lower index. -/
def f (n k : ℕ) : ℚ := (Nat.choose (n+k) k : ℚ) * Nat.choose (n+k) (2*k)

theorem outside (n k : ℕ) (h : n < k) : f n k = 0 := by
  unfold f
  rw [Nat.choose_eq_zero_of_lt (show n+k < 2*k by omega)]
  simp

theorem pad (n N : ℕ) (h : n ≤ N) : a n = ∑ k ∈ range (N+1), f n k := by
  calc
    a n = ∑ k ∈ range (n+1), f n k := by
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      unfold f
      rw [Nat.choose_symm_of_eq_add (show n+k = (n-k) + 2*k by omega)]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      apply outside
      simp only [mem_range] at hk
      omega

theorem up (n k : ℕ) :
    (Nat.choose (n+1) k : ℚ) * ((n:ℚ)+1-k) = (Nat.choose n k : ℚ) * (n+1) := by
  by_cases h : k ≤ n+1
  · have h₀ := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at h₀
    push_cast at h₀
    exact h₀.symm
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+1 < k),
        Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

theorem diag (n k : ℕ) :
    (Nat.choose (n+1) (k+1) : ℚ) * ((k:ℚ)+1) = (Nat.choose n k : ℚ) * (n+1) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq n k)
  push_cast at h
  rw [← h, mul_comm]

theorem right (n k : ℕ) :
    (Nat.choose n (k+1) : ℚ) * ((k:ℚ)+1) = (Nat.choose n k : ℚ) * (n-k : ℚ) := by
  by_cases h : k ≤ n
  · have h₀ := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at h₀
    push_cast at h₀
    exact h₀
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1),
        Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

def b (k : ℚ) : ℚ := 2*k^2*(2*k-1)

theorem shift_n (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1) * (n+1-k : ℚ) = f n k * ((n:ℚ)+k+1)^2 := by
  have h₁ := up (n+k) k
  have h₂ := up (n+k) (2*k)
  push_cast at h₁ h₂
  unfold f
  rw [show n+1+k = n+k+1 by omega]
  linear_combination
    (Nat.choose (n+k+1) (2*k) : ℚ) * ((n:ℚ)+1-k) * h₁ +
    (Nat.choose (n+k) k : ℚ) * ((n:ℚ)+k+1) * h₂

theorem shift_k (n k : ℕ) :
    f n (k+1) * b (k+1) = f n k * ((n:ℚ)+k+1)^2 * (n-k : ℚ) := by
  have h₁ := diag (n+k) k
  have h₂ := diag (n+k) (2*k+1)
  have h₃ := right (n+k) (2*k)
  push_cast at h₁ h₂ h₃
  unfold f b
  rw [show n+(k+1) = n+k+1 by omega, show 2*(k+1) = 2*k+1+1 by omega]
  linear_combination
    (Nat.choose (n+k+1) (2*k+1+1) : ℚ) * (2*(k:ℚ)+2) * (2*(k:ℚ)+1) * h₁ +
    (Nat.choose (n+k) k : ℚ) * ((n:ℚ)+k+1) * (2*(k:ℚ)+1) * h₂ +
    (Nat.choose (n+k) k : ℚ) * ((n:ℚ)+k+1)^2 * h₃


def u (n k : ℚ) := (n+k)^2
def v (n k : ℚ) := n*(n-k)

def w0 (n k : ℚ) := u n k * u (n-1) k * u (n-2) k * u (n-3) k
def w1 (n k : ℚ) := v n k * u (n-1) k * u (n-2) k * u (n-3) k
def w2 (n k : ℚ) := v n k * v (n-1) k * u (n-2) k * u (n-3) k
def w3 (n k : ℚ) := v n k * v (n-1) k * v (n-2) k * u (n-3) k
def w4 (n k : ℚ) := v n k * v (n-1) k * v (n-2) k * v (n-3) k

def t (m k : ℕ) : ℚ := f (m+4) k / w0 (m+4) k

theorem w0_pos (m k : ℕ) : 0 < w0 (m+4) k := by
  unfold w0 u
  have h₁ : (m:ℚ)+4-1 = m+3 := by ring
  have h₂ : (m:ℚ)+4-2 = m+2 := by ring
  have h₃ : (m:ℚ)+4-3 = m+1 := by ring
  rw [h₁,h₂,h₃]
  positivity

theorem normalize0 (m k : ℕ) : f (m+4) k = w0 (m+4) k * t m k := by
  rw [t, mul_div_cancel₀ _ (w0_pos m k).ne']

theorem down (n k : ℕ) (z : ℚ) (h : f (n+1) k = u (n+1) k * z) :
    f n k = v (n+1) k * z := by
  apply mul_right_cancel₀ (show ((n:ℚ)+k+1)^2 ≠ 0 by positivity)
  rw [← shift_n, h]
  unfold u v
  ring

theorem normalize1 (m k : ℕ) : f (m+3) k = w1 (m+4) k * t m k := by
  let z := u ((m:ℚ)+4-1) k * u ((m:ℚ)+4-2) k * u ((m:ℚ)+4-3) k * t m k
  have h := down (m+3) k z (by
    rw [normalize0]
    push_cast
    unfold z w0 u
    ring)
  rw [h]
  push_cast
  unfold z w1 v
  ring

theorem normalize2 (m k : ℕ) : f (m+2) k = w2 (m+4) k * t m k := by
  let z := v (m+4) k * u ((m:ℚ)+4-2) k * u ((m:ℚ)+4-3) k * t m k
  have h := down (m+2) k z (by
    rw [normalize1]
    push_cast
    unfold z w1 u
    ring)
  rw [h]
  push_cast
  unfold z w2 v
  ring

theorem normalize3 (m k : ℕ) : f (m+1) k = w3 (m+4) k * t m k := by
  let z := v (m+4) k * v ((m:ℚ)+4-1) k * u ((m:ℚ)+4-3) k * t m k
  have h := down (m+1) k z (by
    rw [normalize2]
    push_cast
    unfold z w2 u
    ring)
  rw [h]
  push_cast
  unfold z w3 v
  ring

theorem normalize4 (m k : ℕ) : f m k = w4 (m+4) k * t m k := by
  let z := v (m+4) k * v ((m:ℚ)+4-1) k * v ((m:ℚ)+4-2) k * t m k
  have h := down m k z (by
    rw [normalize3]
    unfold z w3 u
    ring)
  rw [h]
  unfold z w4 v
  ring

set_option maxHeartbeats 800000 in
theorem t_move (m k : ℕ) :
    t m (k+1) * b (k+1) = t m k * u ((m:ℚ)+4-3) k * ((m:ℚ)+4-k) := by
  have h := shift_k (m+4) k
  rw [normalize0, normalize0] at h
  push_cast at h
  apply mul_left_cancel₀ (w0_pos m (k+1)).ne'
  push_cast
  rw [← mul_assoc, h]
  unfold w0 u
  ring


def c0 (n : ℚ) := 45*n*(n-1)
def c1 (n : ℚ) := -2*(157*n-66)*(n-1)
def c2 (n : ℚ) := 12*(-3*n^2+21*n-26)
def c3 (n : ℚ) := -2*(14*n+3)*(n-2)
def c4 (n : ℚ) := -4*(2*n-5)*(n-3)

/-- The polynomial part of a first-difference certificate. -/
def q (n k : ℚ) : ℚ := -n*(n-1) * (
  9*k^5 + (133*n-129)*k^4 + (534*n^2-1468*n+693)*k^3 +
  (982*n^3-4682*n^2+6215*n-1791)*k^2 +
  (881*n^4-6228*n^3+14731*n^2-12746*n+2490)*k +
  (n-3)*(n-2)*(341*n^3-1628*n^2+2015*n-540))

set_option maxHeartbeats 4000000 in
theorem certificate (n k : ℚ) :
    c0 n*w0 n k + c1 n*w1 n k + c2 n*w2 n k + c3 n*w3 n k + c4 n*w4 n k =
    u (n-3) k*(n-k)*q n (k+1) - b k*q n k := by
  unfold c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 u v q b
  ring

def g (m k : ℕ) := t m k * b k * q (m+4) k

theorem difference (m k : ℕ) :
    c0 (m+4)*f (m+4) k + c1 (m+4)*f (m+3) k + c2 (m+4)*f (m+2) k +
    c3 (m+4)*f (m+1) k + c4 (m+4)*f m k = g m (k+1) - g m k := by
  rw [normalize0, normalize1, normalize2, normalize3, normalize4]
  unfold g
  push_cast
  rw [t_move]
  linear_combination t m k * certificate (m+4) k

theorem boundary (m : ℕ) : g m 0 = 0 ∧ g m (m+5) = 0 := by
  constructor
  · simp [g, b]
  · simp [g, t, outside (m+4) (m+5) (by omega)]

/-- The recurrence holds from its first complete window, n = m+4. -/
theorem recurrence (m : ℕ) :
    c0 (m+4)*a (m+4) + c1 (m+4)*a (m+3) + c2 (m+4)*a (m+2) +
    c3 (m+4)*a (m+1) + c4 (m+4)*a m = 0 := by
  rw [pad (m+4) (m+4) le_rfl, pad (m+3) (m+4) (by omega),
      pad (m+2) (m+4) (by omega), pad (m+1) (m+4) (by omega), pad m (m+4) (by omega)]
  simp only [mul_sum, ← sum_add_distrib]
  simp_rw [difference]
  rw [sum_range_sub, (boundary m).1, (boundary m).2, sub_self]

theorem initial : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 16 ∧ a 3 = 95 := by
  norm_num [a, sum_range_succ, Nat.choose]

noncomputable section
open PowerSeries





set_option maxHeartbeats 1500000 in
theorem ode : operatorOn series = 0 := by
  apply PowerSeries.ext
  intro n
  rcases initial with ⟨h₀,h₁,h₂,h₃⟩
  match n with
  | 0 | 1 =>
    simp only [operatorOn, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_derivative, series, coeff_mk, map_zero, h₀, h₁, h₂, h₃]
    norm_num
  | m+2 =>
    have h := recurrence m
    unfold c0 c1 c2 c3 c4 at h
    match m with
    | 0 | 1 | k+2 =>
      simp only [operatorOn, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul,
        coeff_derivative, series, coeff_mk, map_zero]
      push_cast at h ⊢
      linear_combination h

end
/-- Mathar's explicit identity, the initial values, and D-finiteness. -/
theorem main :
    (a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 16 ∧ a 3 = 95) ∧
    (∀ m : ℕ, let n : ℚ := m+4
      45*n*(n-1)*a (m+4) - 2*(157*n-66)*(n-1)*a (m+3) +
      12*(-3*n^2+21*n-26)*a (m+2) - 2*(14*n+3)*(n-2)*a (m+1) -
      4*(2*n-5)*(n-3)*a m = 0) ∧
    operatorOn series = 0 := by
  refine ⟨initial, ?_, ode⟩
  intro m
  dsimp only
  have h := recurrence m
  unfold c0 c1 c2 c3 c4 at h
  linear_combination h

/- Axiom audit of all explicit named declarations. -/

end HannaDiagonal

open HannaDiagonal

theorem solution :
    (a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 16 ∧ a 3 = 95) ∧
    (∀ m : ℕ, let n : ℚ := m+4
      45*n*(n-1)*a (m+4) - 2*(157*n-66)*(n-1)*a (m+3) +
      12*(-3*n^2+21*n-26)*a (m+2) - 2*(14*n+3)*(n-2)*a (m+1) -
      4*(2*n-5)*(n-3)*a m = 0) ∧
    operatorOn series = 0 := HannaDiagonal.main
