-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.eventual_periodicity_monotone_residue
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:37:33.020321+00:00
-- url     : https://prove2.me/submissions/f97ab905-8111-47e0-bee4-f3fe022ab1ce

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_b5.hex_49.Thm_SetColoringErdosGyarfasSharp_nonincreasing_eventually_const_single

open SetColoringErdosGyarfasSharp

theorem solution (d M : Nat) (hd : 1 ≤ d) (a g : Nat → Nat)
    (ha_mono : ∀ s, a s ≤ a (s + d)) (ha_bd : ∀ s, a s ≤ M)
    (hg_mono : ∀ s, g (s + d) ≤ g s) :
    (∃ S0, ∀ s, S0 ≤ s → a (s + d) = a s) ∧
    (∃ S1, ∀ s, S1 ≤ s → g (s + d) = g s) := by
  have hnoninc_res : ∀ (f : Nat → Nat), (∀ s, f (s + d) ≤ f s) →
      ∃ S0, ∀ s, S0 ≤ s → f (s + d) = f s := by
    intro f hf
    have hprefix : ∀ m, ∃ K, ∀ r, r < m → ∀ k, K ≤ k → f (r + d * (k + 1)) = f (r + d * k) := by
      intro m
      induction m with
      | zero => exact ⟨0, fun _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
      | succ r ihr =>
        rcases ihr with ⟨K1, hK1⟩
        have h1 : ∀ k, f (r + d * (k + 1)) ≤ f (r + d * k) := by
          intro k
          have : r + d * (k + 1) = r + d * k + d := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this]; exact hf (r + d * k)
        rcases nonincreasing_eventually_const_single (f r) (fun k => f (r + d * k)) (by simp) h1 with ⟨K2, hK2⟩
        refine ⟨max K1 K2, fun j hj k hk => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · have e1 := hK2 (k + 1) (by omega)
          have e2 := hK2 k (by omega)
          rw [e1, e2]
        · exact hK1 j hlt k (by omega)
    rcases hprefix d with ⟨K, hK⟩
    refine ⟨d * K, fun s hs => ?_⟩
    let q := s / d
    let r := s % d
    have hdiv : d * q + r = s := Nat.div_add_mod s d
    have hr : r < d := Nat.mod_lt s (by omega)
    have hqK : K ≤ q := by
      have : d * K ≤ d * q + r := by omega
      by_cases hlt : q < K
      · have h1 : q + 1 ≤ K := hlt
        have h2 : d * (q + 1) ≤ d * K := Nat.mul_le_mul_left d h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      · omega
    have hstep := hK r hr q hqK
    have hs1 : r + d * q = s := by omega
    have hs2 : r + d * (q + 1) = s + d := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hs1, hs2] at hstep
    exact hstep
  have hg_res := hnoninc_res g hg_mono
  have ha_dual : ∀ s, (M - a (s + d)) ≤ (M - a s) := by
    intro s
    have h1 := ha_mono s
    have h2 := ha_bd (s + d)
    omega
  rcases hnoninc_res (fun s => M - a s) ha_dual with ⟨S0, hS0⟩
  refine ⟨⟨S0, fun s hs => ?_⟩, hg_res⟩
  have heq := hS0 s hs
  have h1 := ha_bd s
  have h2 := ha_bd (s + d)
  omega
