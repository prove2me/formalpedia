-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_8_2_gadget_conclusion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:10:45.893235+00:00
-- url     : https://prove2.me/submissions/c2dd246a-d28f-4367-9fab-3b504430d205

import Theorems.hex_b6.hex_02.Thm_FullHolant_Supplement_lemma_F_8_2_two_copy_gadget
import Theorems.hex_19.hex_e2.Thm_FullHolant_Supplement_lemma_F_8_2_support

set_option autoImplicit false

open Finset

theorem solution (m : ℕ) (a b lam : ℂ) (B : Fin (m + 3) → Bool → Bool → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hlam : lam ≠ 0)
    (hB0 : ∀ k α, B k α α = 0) (hB1 : ∀ k α, B k α (!α) ≠ 0)
    (M : (Fin (m + 3) × Bool → Bool) → ℂ)
    (hM : ∀ x, M x = a * (if x = (fun _ => false) then 1 else 0) +
      b * (if x = (fun _ => true) then 1 else 0) + lam * ∏ k, B k (x (k, false)) (x (k, true)))
    (h : (Fin 4 → Bool) → ℂ)
    (hh : ∀ e : Fin 4 → Bool, h e =
      ∑ x1 : Fin (m + 3) × Bool → Bool, ∑ x2 : Fin (m + 3) × Bool → Bool,
          if x1 (0, false) = e 0 ∧ x1 (0, true) = e 1 ∧ x2 (0, false) = e 2 ∧ x2 (1, false) = e 3 ∧
            (∀ r s : Fin (m + 3) × Bool, r ≠ (0, false) → r ≠ (0, true) →
              ((r.2 = false ∧ s.2 = true ∧ r.1.val = s.1.val + 1) ∨
               (r.2 = true ∧ s.2 = false ∧ s.1.val = r.1.val + 1) ∨
               (r = (Fin.last (m + 2), true) ∧ s = r)) → x2 s ≠ x1 r)
          then M x1 * M x2 else 0) :
    (∀ e : Fin 4 → Bool, h e ≠ 0 ↔ (univ.filter (fun k => e k = true)).card = 2) ∧
    h ![false, false, true, true] = a * b ∧ h ![true, true, false, false] = a * b ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (g₁ g₂ : Bool → Bool → ℂ),
        g₁ false false = 0 → g₁ true true = 0 → g₂ false false = 0 → g₂ true true = 0 →
        h ≠ fun x => g₁ (x (σ 0)) (x (σ 1)) * g₂ (x (σ 2)) (x (σ 3))) := by
  obtain ⟨c, hc, hform⟩ := FullHolant.Supplement.lemma_F_8_2_two_copy_gadget m a b lam B
    ha hb hlam hB0 hB1 M hM
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hval : ∀ e : Fin 4 → Bool, h e =
      (if e 0 = false ∧ e 1 = false ∧ e 2 = true ∧ e 3 = true then a * b else 0) +
      (if e 0 = true ∧ e 1 = true ∧ e 2 = false ∧ e 3 = false then a * b else 0) +
      (if e 1 = !e 0 ∧ e 3 = !e 2 then c (e 0) (e 2) else 0) := by
    intro e; rw [hh e]; exact hform (e 0) (e 1) (e 2) (e 3)
  have hrep : ∀ e : Fin 4 → Bool, e = ![e 0, e 1, e 2, e 3] := by
    intro e; funext i; fin_cases i <;> rfl
  have part1 : ∀ e : Fin 4 → Bool, h e ≠ 0 ↔ (univ.filter (fun k => e k = true)).card = 2 := by
    intro e
    rw [hval e, hrep e]
    have hc' := hc
    generalize e 0 = e0, e 1 = e1, e 2 = f0, e 3 = f1
    have hcard : ∀ x : Fin 4 → Bool, (univ.filter (fun k => x k = true)).card =
        (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) +
          (if x 3 then 1 else 0) := by
      intro x
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hcard]
    cases e0 <;> cases e1 <;> cases f0 <;> cases f1 <;> simp [hab, hc']
  refine ⟨part1, ?_, ?_, ?_⟩
  · rw [hval]; simp
  · rw [hval]; simp
  · exact (FullHolant.Supplement.lemma_F_8_2_support h (fun x hx => (part1 x).mpr hx)).1
