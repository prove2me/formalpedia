-- Prove2me | solution 1 for FoundationsML.MultiClass.branching_program_merge_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:01:50.70399+00:00
-- url     : https://prove2.me/submissions/4e699df8-f068-443a-848e-e57fd2ea08b0

import Mathlib

open Set Finset

theorem solution (I : ℝ → ℝ) (θ ε γ J : ℝ) (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (w : ℕ) (u : ℕ → ℝ)
    (hnet : ∀ i, 0 < i → i ≤ w → ∀ q ∈ Icc (u (i - 1)) (u i), ∀ x ∈ Icc (u (i - 1)) (u i),
      I x ≤ max θ ((1 + ε) * I q))
    {C : Type*} [Fintype C] (π q : C → ℝ) (hπ : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1)
    (hInn : ∀ c, 0 ≤ I (q c)) (β : C → ℕ) (hβ : ∀ c, 0 < β c ∧ β c ≤ w)
    (hqβ : ∀ c, q c ∈ Icc (u (β c - 1)) (u (β c)))
    (hsplit : ∑ c, π c * I (q c) ≤ (1 - γ) * J) :
    let P : ℕ → ℝ := fun i => ∑ c ∈ univ.filter (fun c => β c = i), π c
    let Q : ℕ → ℝ := fun i => (∑ c ∈ univ.filter (fun c => β c = i), π c * q c) / P i
    (∀ i, 0 < P i → Q i ∈ Icc (u (i - 1)) (u i)) ∧
    ∑ i ∈ Finset.Icc 1 w, P i * I (Q i) ≤ (1 + ε) * (1 - γ) * J + θ := by
  intro P Q
  have hQ : ∀ i, 0 < P i → Q i ∈ Icc (u (i - 1)) (u i) := by
    intro i hP
    have hlo : P i * u (i - 1) ≤ ∑ c ∈ univ.filter (fun c => β c = i), π c * q c := by
      simp only [P, sum_mul]
      refine sum_le_sum fun c hc => ?_
      have hb : β c = i := (mem_filter.1 hc).2
      have := (hqβ c).1; rw [hb] at this
      exact mul_le_mul_of_nonneg_left this (hπ c)
    have hhi : ∑ c ∈ univ.filter (fun c => β c = i), π c * q c ≤ P i * u i := by
      simp only [P, sum_mul]
      refine sum_le_sum fun c hc => ?_
      have hb : β c = i := (mem_filter.1 hc).2
      have := (hqβ c).2; rw [hb] at this
      exact mul_le_mul_of_nonneg_left this (hπ c)
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hP]; linarith
    · rw [div_le_iff₀ hP]; linarith
  refine ⟨hQ, ?_⟩
  -- each merged node is bounded by its children
  have hnode : ∀ i ∈ Finset.Icc 1 w, P i * I (Q i) ≤
      ∑ c ∈ univ.filter (fun c => β c = i), π c * (θ + (1 + ε) * I (q c)) := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    rcases (sum_nonneg fun c _ => hπ c : 0 ≤ P i).eq_or_lt with h0 | hP
    · rw [show P i = 0 from h0.symm, zero_mul]
      exact sum_nonneg fun c _ => mul_nonneg (hπ c) (add_nonneg hθ (mul_nonneg (by linarith) (hInn c)))
    · simp only [P, sum_mul]
      refine sum_le_sum fun c hc => ?_
      have hb : β c = i := (mem_filter.1 hc).2
      have hqc := hqβ c; rw [hb] at hqc
      have h1 := hnet i (by omega) hi'.2 (q c) hqc (Q i) (hQ i hP)
      have h2 : max θ ((1 + ε) * I (q c)) ≤ θ + (1 + ε) * I (q c) :=
        max_le (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + ε) (hInn c)]) (by linarith)
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (hπ c)
  have hfib : ∑ i ∈ Finset.Icc 1 w, ∑ c ∈ univ.filter (fun c => β c = i), π c * (θ + (1 + ε) * I (q c))
      = ∑ c, π c * (θ + (1 + ε) * I (q c)) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := β)]
    intro c _; exact Finset.mem_Icc.2 ⟨(hβ c).1, (hβ c).2⟩
  calc ∑ i ∈ Finset.Icc 1 w, P i * I (Q i)
      ≤ ∑ i ∈ Finset.Icc 1 w, ∑ c ∈ univ.filter (fun c => β c = i), π c * (θ + (1 + ε) * I (q c)) :=
        sum_le_sum hnode
    _ = ∑ c, π c * (θ + (1 + ε) * I (q c)) := hfib
    _ = θ * ∑ c, π c + (1 + ε) * ∑ c, π c * I (q c) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring
    _ ≤ θ * 1 + (1 + ε) * ((1 - γ) * J) := by
        rw [hπ1]; gcongr
    _ = (1 + ε) * (1 - γ) * J + θ := by ring
