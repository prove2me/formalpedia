-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.claim_4_2_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:41:17.272138+00:00
-- url     : https://prove2.me/submissions/a5a2fab0-c635-46ba-8c18-7a79987c502a

import Mathlib

set_option autoImplicit false

theorem solution (p : ℕ) (hp : 0 < p) :
    ∃ f : Fin (2 * p) → Fin (2 * p), (∀ x, p ≤ (f x).val → (f x).val = p + x.val % p) ∧
      (∑ r : Fin (2 * p), ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (2 * p) ^ 2 =
        1 / p + (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p),
          ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2) / (4 * p ^ 2) := by
  have hmod : ∀ x : ℕ, x < 2 * p → x % p = if x < p then x else x - p := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlt : ∀ x : Fin (2 * p), p + x.val % p < 2 * p := by
    intro x; have := Nat.mod_lt x.val hp; omega
  refine ⟨fun x => ⟨p + x.val % p, hlt x⟩, fun x _ => rfl, ?_⟩
  -- fibre sizes
  have hc : ∀ r : Fin (2 * p),
      (Finset.univ.filter (fun x : Fin (2 * p) => (⟨p + x.val % p, hlt x⟩ : Fin (2 * p)) = r)).card
        = if r.val < p then 0 else 2 := by
    intro r
    split_ifs with h
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      rw [Fin.ext_iff] at hx; simp at hx; omega
    · rw [Finset.card_eq_two]
      refine ⟨⟨r.val - p, by omega⟩, r, ?_, ?_⟩
      · intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        have := hmod x.val x.isLt
        have hr := r.isLt
        constructor
        · intro hx; split_ifs at this <;> omega
        · intro hx; split_ifs at this <;> omega
  simp_rw [hc]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * p) => r.val < p),
      (((if r.val < p then 0 else 2 : ℕ)) : ℝ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    simp only [Finset.mem_filter] at hr; simp [hr.2]
  have h2 : ∑ r : Fin (2 * p), (((if r.val < p then 0 else 2 : ℕ)) : ℝ) ^ 2 = 4 * p := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (((if i < p then 0 else 2 : ℕ)) : ℝ) ^ 2),
      two_mul, Finset.sum_range_add]
    have e1 : ∑ x ∈ Finset.range p, (((if x < p then 0 else 2 : ℕ)) : ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun x hx => by simp [Finset.mem_range.mp hx])
    have e2 : ∑ x ∈ Finset.range p, (((if p + x < p then 0 else 2 : ℕ)) : ℝ) ^ 2 = 4 * p := by
      rw [Finset.sum_congr rfl (fun x _ => by rw [if_neg (by omega)])]
      simp; ring
    rw [e1, e2]; ring
  rw [h1, h2]
  field_simp
  ring
