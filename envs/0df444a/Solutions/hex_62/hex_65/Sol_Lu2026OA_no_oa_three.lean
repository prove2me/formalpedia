-- Prove2me | solution 1 for Lu2026OA.no_oa_three
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:10:35.612651+00:00
-- url     : https://prove2.me/submissions/a2bea375-ddee-4ea3-ac68-cb769aaafba4

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution : ¬ HasOA 3 6 3 := by
  rintro ⟨A, hA⟩
  have hinj : ∀ a b d : Fin 6, a ≠ b → a ≠ d → b ≠ d → Function.Injective ![a, b, d] := by
    intro a b d h1 h2 h3 i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (simp at h; first | exact absurd h h1 | exact absurd h h2 | exact absurd h h3 | exact absurd h.symm h1 | exact absurd h.symm h2 | exact absurd h.symm h3)
  have hthird : ∀ a b : Fin 6, ∃ d : Fin 6, a ≠ d ∧ b ≠ d := by decide
  have hother : ∀ a : Fin 6, ∃ b : Fin 6, a ≠ b := by decide
  let r0 : Fin (3 ^ 3) := 0
  let ag : Fin (3 ^ 3) → Fin 6 → ℕ := fun r a => (decide (A r a = A r0 a)).toNat
  have cnt2 : ∀ x y : Fin 3,
      ∑ g : Fin 3 → Fin 3, (decide (g 0 = x)).toNat * (decide (g 1 = y)).toNat = 3 := by
    decide +kernel
  have cnt1 : ∀ x : Fin 3, ∑ g : Fin 3 → Fin 3, (decide (g 0 = x)).toNat = 9 := by
    decide +kernel
  have h2 : ∀ a b : Fin 6, a ≠ b → ∑ r, ag r a * ag r b = 3 := by
    intro a b hab
    obtain ⟨d, had, hbd⟩ := hthird a b
    have hb := hA _ (hinj a b d hab had hbd)
    let e := Equiv.ofBijective _ hb
    have := Equiv.sum_comp e
      (fun g => (decide (g 0 = A r0 a)).toNat * (decide (g 1 = A r0 b)).toNat)
    rw [cnt2] at this
    exact this
  have h1 : ∀ a : Fin 6, ∑ r, ag r a = 9 := by
    intro a
    obtain ⟨b, hab⟩ := hother a
    obtain ⟨d, had, hbd⟩ := hthird a b
    have hb := hA _ (hinj a b d hab had hbd)
    let e := Equiv.ofBijective _ hb
    have := Equiv.sum_comp e (fun g => (decide (g 0 = A r0 a)).toNat)
    rw [cnt1] at this
    exact this
  have boolLem : ∀ g : Fin 6 → Bool,
      (∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → g a = true → g b = true → g c = false) →
      ∑ a, ∑ b, (if a ≠ b then (g a).toNat * (g b).toNat else 0) ≤ ∑ a, (g a).toNat := by
    decide +kernel
  have h3 : ∀ r, ∑ a, ∑ b, (if a ≠ b then ag r a * ag r b else 0)
      ≤ ∑ a, ag r a + (if r = r0 then 24 else 0) := by
    intro r
    by_cases hr : r = r0
    · subst hr
      simp only [ag, decide_true, Bool.toNat_true, if_true]
      decide
    · rw [if_neg hr, Nat.add_zero]
      apply boolLem (fun a => decide (A r a = A r0 a))
      intro a b c hab hac hbc ha hb'
      by_contra hc
      beta_reduce at ha hb' hc
      simp only [decide_eq_true_eq, Bool.not_eq_false] at ha hb' hc ⊢
      apply hr
      apply (hA _ (hinj a b c hab hac hbc)).1
      funext i
      fin_cases i <;> simp [ha, hb', hc]
  have hQ : ∀ a : Fin 6, ∑ r, ∑ b, (if a ≠ b then ag r a * ag r b else 0)
      = ∑ b : Fin 6, (if a ≠ b then 3 else 0) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a ≠ b
    · simp only [if_pos hab]; exact h2 a b hab
    · push_neg at hab; subst hab; simp
  have hL : ∑ r, ∑ a, ∑ b, (if a ≠ b then ag r a * ag r b else 0) = 90 := by
    rw [Finset.sum_comm]; simp only [hQ]; decide
  have hR : ∑ r, (∑ a, ag r a + (if r = r0 then 24 else 0)) = 78 := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => h3 r)
  rw [hL, hR] at hsum
  omega


