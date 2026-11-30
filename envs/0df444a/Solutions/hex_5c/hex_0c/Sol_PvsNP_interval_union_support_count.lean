-- Prove2me | solution 1 for PvsNP.interval_union_support_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T22:01:38.395992+00:00
-- url     : https://prove2.me/submissions/adc5e9c6-1091-47f5-93e5-f74d1ac34aa1

import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

theorem solution (positions slots : ℕ) :
    Nat.card {support : Finset (Fin positions) //
      ∃ endpoints : Fin slots → Option (Fin (positions + 1) × Fin (positions + 1)),
        ∀ i : Fin positions, i ∈ support ↔
          ∃ j a b, endpoints j = some (a, b) ∧ a.val ≤ i.val ∧ i.val < b.val} ≤
      (1 + (positions + 1) ^ 2) ^ slots := by
  classical
  let Codes := Fin slots → Option (Fin (positions + 1) × Fin (positions + 1))
  let Supports := {support : Finset (Fin positions) //
    ∃ endpoints : Codes, ∀ i : Fin positions, i ∈ support ↔
      ∃ j a b, endpoints j = some (a, b) ∧ a.val ≤ i.val ∧ i.val < b.val}
  let decode (endpoints : Codes) : Supports :=
    ⟨Finset.univ.filter (fun i =>
      ∃ j a b, endpoints j = some (a, b) ∧ a.val ≤ i.val ∧ i.val < b.val),
      ⟨endpoints, by simp⟩⟩
  have surjective : Function.Surjective decode := by
    intro support
    obtain ⟨endpoints, describes⟩ := support.property
    refine ⟨endpoints, Subtype.ext (Finset.ext fun i => ?_)⟩
    change i ∈ Finset.univ.filter (fun k =>
      ∃ j a b, endpoints j = some (a, b) ∧ a.val ≤ k.val ∧ k.val < b.val) ↔
      i ∈ support.val
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (describes i).symm
  calc
    _ ≤ Nat.card Codes := Nat.card_le_card_of_surjective decode surjective
    _ = _ := by simp only [Codes, Nat.card_fun, Finite.card_option, Nat.card_prod,
      Nat.card_fin, pow_two, Nat.add_comm]
