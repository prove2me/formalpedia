-- Prove2me | solution 1 for MetricTSPSublinear.claim_7_1_ports_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:44:21.362873+00:00
-- url     : https://prove2.me/submissions/6a5e842f-6e25-4330-bf88-d2486704d2e7

import Mathlib

theorem solution {n : ℕ} {Seg Port : Type} [Fintype Seg] (σ L A τ : ℝ) (hσ : 0 < σ)
    (path : Fin n → List Seg) (y : Seg → ℝ) (guarded : Fin n → Bool)
    (dC : Fin n → Port → ℝ)
    (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
    (hdepth : ∀ v, guarded v = false → ((path v).length : ℝ) * σ ≤ L)
    (hport : ∀ v p, guarded v = false → L < dC v p)
    (hdC : ∀ v p, 0 ≤ dC v p)
    (hA : A = σ * (Fintype.card Seg : ℝ)) (hτ : τ = σ * ∑ e, y e) :
    (∀ v p, (if guarded v = true then 0 else σ * ((path v).map (fun e => 1 - y e)).sum) ≤ dC v p) ∧
    (∀ v p, guarded v = false → σ * ((path v).map (fun e => 1 - y e)).sum < dC v p) ∧
    ∑ e, σ * (1 - y e) = A - τ := by
  classical
  have hlist : ∀ l : List Seg, (l.map (fun e => 1 - y e)).sum ≤ (l.length : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      linarith [(hy a).1]
  have hun : ∀ v p, guarded v = false → σ * ((path v).map (fun e => 1 - y e)).sum < dC v p := by
    intro v p hv
    have h1 := mul_le_mul_of_nonneg_left (hlist (path v)) hσ.le
    linarith [hdepth v hv, hport v p hv]
  refine ⟨?_, hun, ?_⟩
  · intro v p
    by_cases hv : guarded v
    · simp [hv, hdC v p]
    · have hv' : guarded v = false := by simpa using hv
      simp only [hv']; exact (hun v p hv').le
  · rw [hA, hτ, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [mul_sub]
