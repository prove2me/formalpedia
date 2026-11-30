-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:57:27.180232+00:00
-- url     : https://prove2.me/submissions/6e6eb537-5786-4e2b-8614-44c3963b3c02

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

namespace RS3_lemma48
open RecoveryStorage3SUM.Adaptive

lemma l48_mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma l48_part_subset {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

lemma l48_mem_discovered {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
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
        obtain ⟨h1, h2⟩ := l48_mem_partPairs hmem
        unfold paddedMap at hG
        rw [hab] at hG
        simp only at hG
        split_ifs at hG with hm
        · omega
        · refine ⟨ab.2, ?_⟩
          unfold unmarkedClass
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨l48_part_subset _ _ h1, h2⟩, hG, hm⟩
      · simp at h
    · simp at h

lemma l48_residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

lemma l48_bucket_res (B : Finset ℤ) (p r : ℕ) (hr : r < p) (a b : ℤ)
    (hb : b ∈ bucket B p r a) : b ∈ B ∧ residue p (a + b) = r := by
  classical
  unfold bucket at hb
  simp only [Finset.mem_sort, Finset.mem_filter] at hb
  obtain ⟨hbB, hres⟩ := hb
  refine ⟨hbB, ?_⟩
  have hp : (0 : ℤ) < p := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hr)
  unfold residue at hres ⊢
  have h1 : 0 ≤ b % (p : ℤ) := Int.emod_nonneg _ hp.ne'
  have h2 : 0 ≤ ((r : ℤ) - a) % (p : ℤ) := Int.emod_nonneg _ hp.ne'
  have hres' : b % (p : ℤ) = ((r : ℤ) - a) % (p : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hres
    simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    exact this
  have : (a + b) % (p : ℤ) = (r : ℤ) % p := by
    rw [Int.add_emod, hres', ← Int.add_emod]
    congr 1; ring
  rw [this, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]
  simp

theorem main (δ : ℝ) {A : Finset ℤ} {K : ℕ} (B R : Finset ℤ)
    (run : Attempt A K (numParts A.card δ)) (inv : Fin K → Fin (numParts A.card δ) → ℕ → Option ℕ)
    (c : ℤ) (hp : 0 < run.p) (hclean : CleanFor B R run.p c)
    (hM : ((unmarkedClass A B R run.p (residue run.p c)).card : ℝ) ≤ 2 * heavyThreshold A.card δ) :
    (expansion B R run inv (residue run.p c)).length ≤ numParts A.card δ := by
  classical
  set r := residue run.p c with hrdef
  have hr : r < run.p := l48_residue_lt run.p hp c
  set M := unmarkedClass A B R run.p r with hMdef
  set D := discovered B R run inv r with hDdef
  -- slice of M at first coordinate a
  let slice : ℤ → Finset ℤ := fun a => (M.filter fun x => x.1 = a).image Prod.snd
  have hbucket : ∀ a ∈ D, (bucket B run.p r a).length ≤ (slice a).card + 1 := by
    intro a _
    have hnd : (bucket B run.p r a).Nodup := by
      unfold bucket; exact Finset.sort_nodup _ _
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : (bucket B run.p r a).toFinset ⊆ slice a ∪ {c - a} := by
      intro b hb
      rw [List.mem_toFinset] at hb
      obtain ⟨hbB, hres⟩ := l48_bucket_res B run.p r hr a b hb
      by_cases hm : a + b ∈ markedSet R B
      · have := hclean _ hm (by rw [hres])
        apply Finset.mem_union_right
        rw [Finset.mem_singleton]; omega
      · apply Finset.mem_union_left
        obtain ⟨b', hb'⟩ := l48_mem_discovered B R run inv r hr (by assumption)
        have haA : a ∈ A := by
          simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product] at hb'
          exact hb'.1.1
        simp only [slice, Finset.mem_image, Finset.mem_filter]
        refine ⟨(a, b), ⟨?_, rfl⟩, rfl⟩
        simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨haA, hbB⟩, hres, hm⟩
    calc (bucket B run.p r a).toFinset.card ≤ (slice a ∪ {c - a}).card := Finset.card_le_card hsub
      _ ≤ (slice a).card + ({c - a} : Finset ℤ).card := Finset.card_union_le _ _
      _ = (slice a).card + 1 := by simp
  have hlen : (expansion B R run inv r).length = ∑ a ∈ D, (bucket B run.p r a).length := by
    unfold expansion
    rw [List.length_flatMap]
    simp only [List.length_map]
    conv_rhs => rw [← Finset.sort_toFinset D (· ≤ ·)]
    rw [List.sum_toFinset _ (Finset.sort_nodup _ _)]
  have hslices : ∑ a ∈ D, (slice a).card ≤ M.card := by
    have hcard : ∀ a, (slice a).card ≤ (M.filter fun x => x.1 = a).card := fun a =>
      Finset.card_image_le
    calc ∑ a ∈ D, (slice a).card ≤ ∑ a ∈ D, (M.filter fun x => x.1 = a).card :=
          Finset.sum_le_sum fun a _ => hcard a
      _ = (D.biUnion fun a => M.filter fun x => x.1 = a).card := by
          rw [Finset.card_biUnion]
          intro a _ a' _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx hx'
          simp only [Finset.mem_filter] at hx hx'
          exact hne (hx.2.symm.trans hx'.2)
      _ ≤ M.card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_filter] at hx
          obtain ⟨_, _, hx, _⟩ := hx
          exact hx
  have hD : D.card ≤ M.card := by
    have hinj : ∀ a ∈ D, ∃ x ∈ M, x.1 = a := by
      intro a ha
      obtain ⟨b, hb⟩ := l48_mem_discovered B R run inv r hr ha
      exact ⟨(a, b), hb, rfl⟩
    calc D.card ≤ (M.image Prod.fst).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨x, hx, rfl⟩ := hinj a ha
          exact Finset.mem_image_of_mem _ hx
      _ ≤ M.card := Finset.card_image_le
  have htot : (expansion B R run inv r).length ≤ 2 * M.card := by
    rw [hlen]
    calc ∑ a ∈ D, (bucket B run.p r a).length ≤ ∑ a ∈ D, ((slice a).card + 1) :=
          Finset.sum_le_sum hbucket
      _ = ∑ a ∈ D, (slice a).card + D.card := by rw [Finset.sum_add_distrib]; simp
      _ ≤ 2 * M.card := by omega
  have hτ : 0 ≤ heavyThreshold A.card δ := by
    unfold heavyThreshold
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  have h6 : (expansion B R run inv r).length ≤ (numParts A.card δ : ℝ) := by
    calc ((expansion B R run inv r).length : ℝ) ≤ 2 * (M.card : ℝ) := by exact_mod_cast htot
      _ ≤ 4 * heavyThreshold A.card δ := by linarith
      _ ≤ 6 * heavyThreshold A.card δ := by linarith
      _ ≤ (numParts A.card δ : ℝ) := Nat.le_ceil _
  exact_mod_cast h6

end RS3_lemma48

open RecoveryStorage3SUM.Adaptive in
theorem solution (δ : ℝ) {A : Finset ℤ} {K : ℕ} (B R : Finset ℤ)
    (run : Attempt A K (numParts A.card δ)) (inv : Fin K → Fin (numParts A.card δ) → ℕ → Option ℕ)
    (c : ℤ) (hp : 0 < run.p) (hclean : CleanFor B R run.p c)
    (hM : ((unmarkedClass A B R run.p (residue run.p c)).card : ℝ) ≤ 2 * heavyThreshold A.card δ) :
    (expansion B R run inv (residue run.p c)).length ≤ numParts A.card δ := by
  exact RS3_lemma48.main δ B R run inv c hp hclean hM