-- Prove2me | solution 1 for ShallowSym.eq_4_5_certify
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:23:43.068357+00:00
-- url     : https://prove2.me/submissions/4d7bfe52-b61f-46e2-bc1e-897788e5cba6

import Mathlib
import Definitions.hex_43.hex_73.Def_ShallowSym_ShiftConstraint
import Definitions.hex_f2.hex_c1.Def_ShallowSym_TestPasses
import Definitions.hex_98.hex_99.Def_ShallowSym_pairFn

set_option autoImplicit false

namespace SSE
open ShallowSym

theorem sum_blockWeight {n k : ℕ} (β : Fin n → Fin k) (x : Cube n) :
    ∑ i, blockWeight β x i = weight x := by
  classical
  unfold blockWeight weight
  rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ext j; simp [and_comm]

theorem sum_zmod (m : ℕ) : ∑ z : ZMod (m + 1), z = (((m + 1).choose 2 : ℕ) : ZMod (m + 1)) := by
  have h1 : ∑ z : ZMod (m + 1), z = ∑ z : Fin (m + 1), (((z : ℕ) : ℕ) : ZMod (m + 1)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (ZMod.natCast_zmod_val z).symm
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => ((i : ℕ) : ZMod (m + 1))), ← Nat.cast_sum,
    Finset.sum_range_id, Nat.choose_two_right]


theorem part2 (m t n : ℕ) (β : Fin n → Fin (m + 1)) (s : Fin (m + 1) → ZMod (m + 1)) (x : Cube n)
    (hc : ShiftConstraint (m + 1) t s) (hs : TestPasses β s x) :
    ((weight x : ℕ) : ZMod (m + 1)) = ((t : ℕ) : ZMod (m + 1)) := by
  set w : Fin (m + 1) → ZMod (m + 1) := fun i => ((blockWeight β x i : ℕ) : ZMod (m + 1)) with hw
  unfold TestPasses at hs
  have hbij : Function.Bijective (fun i : Fin (m + 1) => w i + s i) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hs, by simp⟩
  have hsum : ∑ i, (w i + s i) = ∑ z : ZMod (m + 1), z :=
    Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, sum_zmod] at hsum
  have hwsum : ∑ i, w i = ((weight x : ℕ) : ZMod (m + 1)) := by
    simp only [hw]; rw [← Nat.cast_sum, sum_blockWeight]
  unfold ShiftConstraint at hc
  rw [hwsum, hc] at hsum
  linear_combination hsum

theorem part1 {n k : ℕ} (β : Fin n → Fin k) (s : Fin k → ZMod k) (x : Cube n) :
    TestPasses β s x ↔ ∀ i j : Fin k, i < j → pairFn β s i j x = true := by
  unfold TestPasses pairFn
  constructor
  · intro h i j hij
    simp only [decide_eq_true_eq]
    intro heq
    exact (ne_of_lt hij) (h heq)
  · intro h i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h i j hlt
      simp only [decide_eq_true_eq] at this
      exact this heq
    · have := h j i hlt
      simp only [decide_eq_true_eq] at this
      exact this heq.symm

end SSE

open ShallowSym in
theorem solution {n k : ℕ} [NeZero k] (β : Fin n → Fin k) (s : Fin k → ZMod k)
    (t : ℕ) (x : Cube n) :
    (TestPasses β s x ↔ ∀ i j : Fin k, i < j → pairFn β s i j x = true) ∧
    (ShiftConstraint k t s → TestPasses β s x →
      ((weight x : ℕ) : ZMod k) = ((t : ℕ) : ZMod k)) := by
  refine ⟨SSE.part1 β s x, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  exact SSE.part2 m t n β s x
