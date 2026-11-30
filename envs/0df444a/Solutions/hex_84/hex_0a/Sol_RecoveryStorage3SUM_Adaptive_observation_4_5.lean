-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.observation_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:57:27.10288+00:00
-- url     : https://prove2.me/submissions/67e63b78-9e53-4b38-ba9b-1e54b44838ce

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

namespace RS3_obs45
open RecoveryStorage3SUM.Adaptive

lemma mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma part_subset {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

lemma mem_discovered {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (r : ℕ) (hr : r < run.p) {a : ℤ}
    (ha : a ∈ discovered B R run inv r) : ∃ b, (a, b) ∈ unmarkedClass A B R run.p r := by
  classical
  unfold discovered at ha
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
  obtain ⟨k, i, h⟩ := ha
  split at h
  · simp at h
  · rename_i x _
    split_ifs at h with hG
    · split at h
      · rename_i ab hab
        simp only [Finset.mem_singleton] at h
        subst h
        have hmem : ab ∈ partPairs (part (run.π k) i) B := List.mem_of_getElem? hab
        obtain ⟨h1, h2⟩ := mem_partPairs hmem
        unfold paddedMap at hG
        rw [hab] at hG
        simp only at hG
        split_ifs at hG with hm
        · omega
        · refine ⟨ab.2, ?_⟩
          unfold unmarkedClass
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨part_subset _ _ h1, h2⟩, hG, hm⟩
      · simp at h
    · simp at h

theorem main {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap r : ℕ) (hr : r < run.p) :
    (∀ a ∈ discovered B R run inv r, ∃ b, (a, b) ∈ unmarkedClass A B R run.p r) ∧
      recoverOutput B R run inv cap r ⊆ unmarkedClass A B R run.p r := by
  classical
  refine ⟨fun a ha => mem_discovered B R run inv r hr ha, ?_⟩
  intro x hx
  unfold recoverOutput at hx
  simp only [Finset.mem_filter, List.mem_toFinset] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hx3 := List.mem_of_mem_take hx1
  unfold expansion at hx3
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at hx3
  obtain ⟨a, ha, b, hb, rfl⟩ := hx3
  obtain ⟨b', hb'⟩ := mem_discovered B R run inv r hr ha
  have haA : a ∈ A := by
    unfold unmarkedClass at hb'
    simp only [Finset.mem_filter, Finset.mem_product] at hb'
    exact hb'.1.1
  unfold bucket at hb
  simp only [Finset.mem_sort, Finset.mem_filter] at hb
  obtain ⟨hbB, hres⟩ := hb
  unfold unmarkedClass
  simp only [Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨haA, hbB⟩, ?_, hx2⟩
  have hp : (0 : ℤ) < run.p := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hr)
  unfold residue at hres ⊢
  have h1 : 0 ≤ b % (run.p : ℤ) := Int.emod_nonneg _ hp.ne'
  have h2 : 0 ≤ ((r : ℤ) - a) % (run.p : ℤ) := Int.emod_nonneg _ hp.ne'
  have hres' : b % (run.p : ℤ) = ((r : ℤ) - a) % (run.p : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hres
    simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    exact this
  have : (a + b) % (run.p : ℤ) = (r : ℤ) % run.p := by
    rw [Int.add_emod, hres', ← Int.add_emod]
    congr 1; ring
  rw [this, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]
  simp

end RS3_obs45

open RecoveryStorage3SUM.Adaptive in
theorem solution {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap r : ℕ) (hr : r < run.p) :
    (∀ a ∈ discovered B R run inv r, ∃ b, (a, b) ∈ unmarkedClass A B R run.p r) ∧
      recoverOutput B R run inv cap r ⊆ unmarkedClass A B R run.p r := by
  exact RS3_obs45.main B R run inv cap r hr