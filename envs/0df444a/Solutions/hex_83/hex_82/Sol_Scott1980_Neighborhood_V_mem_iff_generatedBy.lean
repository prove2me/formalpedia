-- Prove2me | solution 1 for Scott1980.Neighborhood.V_mem_iff_generatedBy
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:18:53.385392+00:00
-- url     : https://prove2.me/submissions/9e043e8b-27b6-4dfe-9ac3-b23740673929

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

private lemma testBit_bitmaskOf_aux (s : Finset ℕ) (i : ℕ) :
    (bitmaskOf s).testBit i = true ↔ i ∈ s := by
  unfold bitmaskOf
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

private lemma exists_levelSet_of_generatedBy {X : Set ℕ} (h : GeneratedBy generator X) :
    ∃ k m, X = levelSet k m := by
  induction h with
  | of i =>
    refine ⟨i + 1, bitmaskOf ((Finset.range (2 ^ (i + 1))).filter (fun r => r.testBit i)), ?_⟩
    ext n
    simp only [generator, mem_levelSet, Set.mem_ofPred_eq, testBit_bitmaskOf_aux,
      Finset.mem_filter, Finset.mem_range]
    have hmod : n % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt n (by positivity)
    have hbit : (n % 2 ^ (i + 1)).testBit i = n.testBit i := by
      rw [Nat.testBit_mod_two_pow]
      simp [Nat.lt_succ_self i]
    rw [hbit]
    exact ⟨fun h => ⟨hmod, h⟩, fun h => h.2⟩
  | univ => exact ⟨0, 1, levelSet_zero_one.symm⟩
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, m₁, rfl⟩
    rcases ih₂ with ⟨k₂, m₂, rfl⟩
    exact ⟨_, _, levelSet_inter k₁ m₁ k₂ m₂⟩
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, m₁, rfl⟩
    rcases ih₂ with ⟨k₂, m₂, rfl⟩
    refine ⟨max k₁ k₂, upsample k₁ (max k₁ k₂) m₁ ||| upsample k₂ (max k₁ k₂) m₂, ?_⟩
    rw [← levelSet_upsample (le_max_left k₁ k₂) (m := m₁),
      ← levelSet_upsample (le_max_right k₁ k₂) (m := m₂)]
    ext n
    simp only [mem_levelSet, Set.mem_union, Nat.testBit_or, Bool.or_eq_true]
  | compl _ ih =>
    rcases ih with ⟨k, m, rfl⟩
    refine ⟨k, bitmaskOf ((Finset.range (2 ^ k)).filter (fun r => !m.testBit r)), ?_⟩
    ext n
    simp only [Set.mem_compl_iff, mem_levelSet, testBit_bitmaskOf_aux, Finset.mem_filter,
      Finset.mem_range]
    have hmod : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
    cases hm : m.testBit (n % 2 ^ k) <;> simp [hmod]

private lemma generatedBy_affine_aux (k ℓ : ℕ) (hℓ : ℓ < 2 ^ k) :
    GeneratedBy generator (affine k ℓ) := by
  induction k generalizing ℓ with
  | zero =>
    have h0 : ℓ = 0 := by simpa using hℓ
    subst h0
    have heq : affine 0 0 = Set.univ := by ext n; simp [affine, Nat.mod_one]
    rw [heq]
    exact GeneratedBy.univ
  | succ k ih =>
    have hmod_lt : ℓ % 2 ^ k < 2 ^ k := Nat.mod_lt ℓ (by positivity)
    have hsub : ∀ n : ℕ, n % 2 ^ (k + 1) = ℓ ↔
        n % 2 ^ k = ℓ % 2 ^ k ∧ n.testBit k = ℓ.testBit k := by
      intro n
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := pow_dvd_pow 2 (Nat.le_succ k)
          rw [← Nat.mod_mod_of_dvd n hdvd, h]
        · have hb : (n % 2 ^ (k + 1)).testBit k = n.testBit k := by
            rw [Nat.testBit_mod_two_pow]; simp
          rw [← hb, h]
      · rintro ⟨hm, hbit⟩
        apply Nat.eq_of_testBit_eq
        intro j
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · have h1 : (n % 2 ^ (k + 1)).testBit j = n.testBit j := by
            rw [Nat.testBit_mod_two_pow]; simp [Nat.lt_trans hlt (Nat.lt_succ_self k)]
          have h2 : (n % 2 ^ k).testBit j = n.testBit j := by
            rw [Nat.testBit_mod_two_pow]; simp [hlt]
          have h3 : (ℓ % 2 ^ k).testBit j = ℓ.testBit j := by
            rw [Nat.testBit_mod_two_pow]; simp [hlt]
          rw [h1, ← h2, hm, h3]
        · rw [Nat.testBit_mod_two_pow]; simp [hbit]
        · have hk1 : k + 1 ≤ j := hgt
          have h1 : (n % 2 ^ (k + 1)).testBit j = false := by
            rw [Nat.testBit_mod_two_pow]; simp [Nat.not_lt.mpr hk1]
          have h2 : ℓ < 2 ^ j :=
            lt_of_lt_of_le hℓ (Nat.pow_le_pow_right (by omega : 0 < 2) hk1)
          have h3 : ℓ.testBit j = false := by
            rw [← Nat.mod_eq_of_lt h2, Nat.testBit_mod_two_pow]; simp
          rw [h1, h3]
    cases hℓbit : ℓ.testBit k
    · have heq : affine (k + 1) ℓ = affine k (ℓ % 2 ^ k) ∩ (generator k)ᶜ := by
        ext n
        simp [affine, generator, hsub n, hℓbit]
      rw [heq]
      exact GeneratedBy.inter (ih (ℓ % 2 ^ k) hmod_lt) (GeneratedBy.compl (GeneratedBy.of k))
    · have heq : affine (k + 1) ℓ = affine k (ℓ % 2 ^ k) ∩ generator k := by
        ext n
        simp [affine, generator, hsub n, hℓbit]
      rw [heq]
      exact GeneratedBy.inter (ih (ℓ % 2 ^ k) hmod_lt) (GeneratedBy.of k)

private lemma generatedBy_levelSet_aux (k m : ℕ) : GeneratedBy generator (levelSet k m) := by
  classical
  let s : Finset ℕ := (Finset.range (2 ^ k)).filter (fun ℓ => m.testBit ℓ)
  have hs : ∀ ℓ ∈ s, ℓ < 2 ^ k := fun ℓ hℓ =>
    Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
  have hbi : ∀ t : Finset ℕ, (∀ ℓ ∈ t, ℓ < 2 ^ k) →
      GeneratedBy generator (⋃ ℓ ∈ t, affine k ℓ) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      rw [← Set.compl_univ]
      exact GeneratedBy.compl GeneratedBy.univ
    | @insert a t ha ih =>
      have heq : (⋃ ℓ ∈ insert a t, affine k ℓ) = affine k a ∪ ⋃ ℓ ∈ t, affine k ℓ := by
        ext n; simp
      rw [heq]
      exact GeneratedBy.union
        (generatedBy_affine_aux k a (ht a (Finset.mem_insert_self a t)))
        (ih (fun ℓ hℓ => ht ℓ (Finset.mem_insert_of_mem hℓ)))
  have heq : levelSet k m = ⋃ ℓ ∈ s, affine k ℓ := by
    ext n
    simp only [mem_levelSet, Set.mem_iUnion, mem_affine, s, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      exact ⟨n % 2 ^ k, ⟨⟨Nat.mod_lt n (by positivity), h⟩, rfl⟩⟩
    · rintro ⟨ℓ, ⟨⟨_, hℓ⟩, rfl⟩⟩
      exact hℓ
  rw [heq]
  exact hbi s hs

theorem solution {X : Set ℕ} : V.mem X ↔ GeneratedBy generator X ∧ X.Nonempty := by
  constructor
  · rintro ⟨k, m, rfl, hne⟩
    exact ⟨generatedBy_levelSet_aux k m, hne⟩
  · rintro ⟨hgen, hne⟩
    obtain ⟨k, m, rfl⟩ := exists_levelSet_of_generatedBy hgen
    exact ⟨k, m, rfl, hne⟩
