-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.bisection_depth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:56:47.784675+00:00
-- url     : https://prove2.me/submissions/e3d2c5ff-0d42-4ab2-841f-a104ca2cd3d9

import Mathlib

set_option autoImplicit false

theorem depth_clog_half (c x : ℕ) (hc : 2 ≤ c) (hx : x ≤ c - c / 2) :
    Nat.clog 2 x + 1 ≤ Nat.clog 2 c := by
  have hK := Nat.le_pow_clog (by norm_num : 1 < 2) c
  have hpos := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < c)
  set K := Nat.clog 2 c
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [hK'] at hK ⊢
  have : x ≤ 2 ^ K' := by rw [pow_succ] at hK; omega
  have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 this
  omega

theorem solution (k d : ℕ) (c : ℕ → ℕ) (h0 : c 0 = k)
    (hstep : ∀ i < d, 2 ≤ c i ∧ c (i + 1) ≤ c i - c i / 2) :
    d ≤ Nat.clog 2 k := by
  have key : ∀ j, j ≤ d → Nat.clog 2 (c j) + j ≤ Nat.clog 2 k := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      obtain ⟨h2, h3⟩ := hstep j (by omega)
      have := depth_clog_half (c j) (c (j + 1)) h2 h3
      omega
  have := key d le_rfl
  omega
