-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.monotone_residue_bounded_changes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:37:04.939098+00:00
-- url     : https://prove2.me/submissions/c7dd9291-a90e-4b33-9ada-70f4ed1a72bd

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_e5.hex_86.Thm_SetColoringErdosGyarfasSharp_nondecreasing_rises_bounded_single
import Theorems.hex_d9.hex_d7.Thm_SetColoringErdosGyarfasSharp_nonincreasing_drops_bounded_single
import Theorems.hex_18.hex_c0.Thm_SetColoringErdosGyarfasSharp_sumNat_le

open SetColoringErdosGyarfasSharp

theorem solution (d N M : Nat) (hd : 1 ≤ d) (a g : Nat → Nat)
    (ha_mono : ∀ s, a s ≤ a (s + d)) (ha_bd : ∀ s, a s ≤ M)
    (hg_mono : ∀ s, g (s + d) ≤ g s) :
    strictRiseCount d a N ≤ d * M ∧ strictDropCount d g N ≤ sumNat d g := by
  have hprefix_le : ∀ (f : Nat → Nat) (A B : Nat), A ≤ B → sumNat A f ≤ sumNat B f := by
    intro f A B hAB
    induction B with
    | zero =>
      have : A = 0 := by omega
      subst this; exact Nat.le_refl 0
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hAB with rfl | hlt
      · exact Nat.le_refl _
      · simp only [sumNat]; have := ih (by omega); omega
  have hNle : N ≤ d * N := by
    have := Nat.mul_le_mul_right N hd
    simpa using this
  have hrise : strictRiseCount d a N ≤ d * M := by
    unfold strictRiseCount
    have h1 := hprefix_le (fun s => if a s < a (s + d) then 1 else 0) N (d * N) hNle
    rw [residue_prefix_le_grid d N hd] at h1
    have h2 : sumNat d (fun r => sumNat N (fun k => if a (r + d * k) < a (r + d * k + d) then 1 else 0)) ≤
        sumNat d (fun _ => M) := by
      apply sumNat_le; intro r _
      have hr := nondecreasing_rises_bounded_single (fun k => a (r + d * k)) M
        (fun k => by
          have : r + d * (k + 1) = r + d * k + d := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this]; exact ha_mono (r + d * k))
        (fun k => ha_bd (r + d * k)) N
      have hcongr : sumNat N (fun k => if a (r + d * k) < a (r + d * k + d) then 1 else 0) =
          sumNat N (fun k => if a (r + d * k) < a (r + d * (k + 1)) then 1 else 0) := by
        apply sumNat_congr; intro k _
        have : r + d * (k + 1) = r + d * k + d := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [this]
      rw [hcongr]
      have hbdN := ha_bd (r + d * N)
      omega
    rw [sumNat_const] at h2
    omega
  have hdrop : strictDropCount d g N ≤ sumNat d g := by
    unfold strictDropCount
    have h1 := hprefix_le (fun s => if g (s + d) < g s then 1 else 0) N (d * N) hNle
    rw [residue_prefix_le_grid d N hd] at h1
    have h2 : sumNat d (fun r => sumNat N (fun k => if g (r + d * k + d) < g (r + d * k) then 1 else 0)) ≤
        sumNat d g := by
      apply sumNat_le; intro r _
      have hr := nonincreasing_drops_bounded_single (fun k => g (r + d * k))
        (fun k => by
          have : r + d * (k + 1) = r + d * k + d := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this]; exact hg_mono (r + d * k)) N
      have hcongr : sumNat N (fun k => if g (r + d * k + d) < g (r + d * k) then 1 else 0) =
          sumNat N (fun k => if g (r + d * (k + 1)) < g (r + d * k) then 1 else 0) := by
        apply sumNat_congr; intro k _
        have : r + d * (k + 1) = r + d * k + d := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [this]
      rw [hcongr]
      have h0 : g (r + d * 0) = g r := by simp
      omega
    omega
  exact ⟨hrise, hdrop⟩
