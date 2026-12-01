-- Prove2me | solution 1 for ThomasseCharbit.weighted_neighborhood_packing
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-01T06:07:38.774537+00:00
-- url     : https://prove2.me/submissions/e35a2103-cdea-4ea0-93cb-381fcb8b87a4

import Mathlib

set_option autoImplicit false

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (nonneg : ∀ x, 0 ≤ p x) (total : ∑ x, p x = 1)
    (v : V) (sources : Finset V) (ne : sources.Nonempty) (targets : V → Finset V)
    (heaviest : ∀ w ∈ sources, p w ≤ p v)
    (pairwise : ∀ i ∈ sources, ∀ j ∈ sources, i ≠ j → Disjoint (targets i) (targets j))
    (avoid : ∀ i ∈ sources, v ∉ targets i) :
    (∃ w ∈ sources, p w + (sources.card : ℝ) * (∑ x ∈ targets w, p x) ≤ 1) ∧
    ((∀ w ∈ sources, 1 ≤ p w + (sources.card : ℝ) * (∑ x ∈ targets w, p x)) →
      (∀ w ∈ sources, p w = p v) ∧
      (∀ x, x ≠ v → 0 < p x → ∃ w ∈ sources, x ∈ targets w)) := by
  let k : ℝ := sources.card
  let U := sources.biUnion targets
  let R := (Finset.univ : Finset V).erase v
  have hk : 0 < k := by
    change (0 : ℝ) < (sources.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ne
  have sub : U ⊆ R := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => avoid i hi (e ▸ hix), Finset.mem_univ _⟩
  have packed : ∑ x ∈ U, p x = ∑ w ∈ sources, ∑ x ∈ targets w, p x :=
    Finset.sum_biUnion pairwise
  have mass : (∑ x ∈ R, p x) + p v = 1 :=
    (Finset.sum_erase_add Finset.univ p (Finset.mem_univ v)).trans total
  have cap : (∑ x ∈ U, p x) ≤ ∑ x ∈ R, p x :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nonneg x)
  have own : (∑ w ∈ sources, p w) ≤ k * p v := by
    calc
      _ ≤ ∑ _w ∈ sources, p v := Finset.sum_le_sum heaviest
      _ = _ := by simp [k]
  let score (w : V) := p w + k * ∑ x ∈ targets w, p x
  have expanded : (∑ w ∈ sources, score w) = (∑ w ∈ sources, p w) + k * (∑ x ∈ U, p x) := by
    simp only [score, Finset.sum_add_distrib, ← Finset.mul_sum, packed]
  have bound : (∑ w ∈ sources, score w) ≤ k := by
    rw [expanded]
    calc
      _ ≤ k * p v + k * (∑ x ∈ R, p x) := add_le_add own (mul_le_mul_of_nonneg_left cap hk.le)
      _ = k := by rw [← mul_add, add_comm, mass, mul_one]
  constructor
  · change ∃ w ∈ sources, score w ≤ 1
    by_contra! high
    have strict := Finset.sum_lt_sum_of_nonempty ne high
    have unit : (∑ _w ∈ sources, (1 : ℝ)) = k := by simp [k]
    linarith
  · intro high
    change ∀ w ∈ sources, 1 ≤ score w at high
    have lb : k ≤ ∑ w ∈ sources, score w := by
      simpa [k] using Finset.sum_le_sum high
    have zero : (∑ w ∈ sources, (p v - p w)) = 0 := by
      have cap' := mul_le_mul_of_nonneg_left cap hk.le
      have eqk : k * p v + k * (∑ x ∈ R, p x) = k := by rw [← mul_add, add_comm, mass, mul_one]
      have ownEq : (∑ w ∈ sources, p w) = k * p v := by linarith [expanded]
      simp [Finset.sum_sub_distrib, ownEq, k]
    have mEqual : (∑ x ∈ U, p x) = ∑ x ∈ R, p x := by
      apply le_antisymm cap
      by_contra! h
      have lt := mul_lt_mul_of_pos_left h hk
      have eqk : k * p v + k * (∑ x ∈ R, p x) = k := by rw [← mul_add, add_comm, mass, mul_one]
      linarith [expanded]
    constructor
    · intro w hw
      have zw := (Finset.sum_eq_zero_iff_of_nonneg (fun t ht => sub_nonneg.mpr (heaviest t ht))).mp zero w hw
      linarith
    · intro x hx px
      apply Finset.mem_biUnion.mp
      by_contra absent
      have enlargedSub : insert x U ⊆ R := Finset.insert_subset (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩) sub
      have larger := Finset.sum_le_sum_of_subset_of_nonneg enlargedSub (fun y _ _ => nonneg y)
      rw [Finset.sum_insert absent] at larger
      linarith
