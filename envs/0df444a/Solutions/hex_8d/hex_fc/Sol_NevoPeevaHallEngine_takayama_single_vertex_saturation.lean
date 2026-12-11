-- Prove2me | solution 1 for NevoPeevaHallEngine.takayama_single_vertex_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:59:03.402382+00:00
-- url     : https://prove2.me/submissions/9fcb2671-a375-406a-826c-9c637c657d89

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
open NevoPeevaHallEngine

theorem finSum_aux (k0 : Nat) :
    ∀ (n : Nat) (c : Int) (f : Fin n → Int), 0 ≤ c → (∀ i : Fin n, i.val ≠ k0 → f i ≤ 0) →
      (∀ i, f i ≤ c) → finSum n f ≤ c := by
  intro n
  induction n with
  | zero => intro c f hc _ _; simp [finSum]; exact hc
  | succ k ih =>
    intro c f hc h0 hc'
    simp only [finSum]
    by_cases hk : k = k0
    · have h1 := ih 0 (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (Int.le_refl 0)
        (fun i _ => h0 _ (by simp; omega)) (fun i => h0 _ (by simp; omega))
      have h2 := hc' ⟨k, Nat.lt_succ_self k⟩
      omega
    · have h1 := ih c (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hc (fun i hi => h0 _ hi) (fun i => hc' _)
      have h2 := h0 ⟨k, Nat.lt_succ_self k⟩ hk
      omega

theorem solution {n : Nat} (G : SimpleGraph n)
    (v0 : Fin n) (q : Nat) (hq : 1 ≤ q) (Z : Fin n → Bool) :
    hallDefect G (singleWeight v0 (q - 1)) Z ≤ 2 * (q : Int) - 1 - ((q - 1 : Nat) : Int) := by
  have hle : ∀ v, hallContrib G (singleWeight v0 (q - 1)) Z v ≤ cond (v == v0) ((q - 1 : Nat) : Int) 0 := by
    intro v
    unfold hallContrib singleWeight
    by_cases h : v = v0
    · subst h; cases neighbor G Z v <;> cases Z v <;> simp
    · have : (v == v0) = false := beq_false_of_ne h
      rw [this]; cases neighbor G Z v <;> cases Z v <;> simp
  have := finSum_aux v0.val n ((q - 1 : Nat) : Int) (hallContrib G (singleWeight v0 (q - 1)) Z) (by omega)
    (fun i hi => by
      have h := hle i
      have : (i == v0) = false := beq_false_of_ne (fun e => hi (by rw [e]))
      rw [this] at h; simpa using h)
    (fun i => by
      have h := hle i
      cases hh : (i == v0) <;> rw [hh] at h <;> simp at h <;> omega)
  unfold hallDefect
  omega
