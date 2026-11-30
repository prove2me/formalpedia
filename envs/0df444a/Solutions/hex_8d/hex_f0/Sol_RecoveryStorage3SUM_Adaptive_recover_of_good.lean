-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.recover_of_good
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:06:39.595076+00:00
-- url     : https://prove2.me/submissions/14024ba7-490d-41de-b01d-9af29c6b3bd9

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine

set_option autoImplicit false

namespace RS3_T1
open RecoveryStorage3SUM.Adaptive

lemma t1_mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma t1_part_subset {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

lemma t1_mem_discovered {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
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
        obtain ⟨h1, h2⟩ := t1_mem_partPairs hmem
        unfold paddedMap at hG
        rw [hab] at hG
        simp only at hG
        split_ifs at hG with hm
        · omega
        · refine ⟨ab.2, ?_⟩
          unfold unmarkedClass
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨t1_part_subset _ _ h1, h2⟩, hG, hm⟩
      · simp at h
    · simp at h

lemma t1_residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

lemma t1_bucket_res (B : Finset ℤ) (p r : ℕ) (hr : r < p) (a b : ℤ)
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

lemma t1_out_subset {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap r : ℕ) (hr : r < run.p) :
    recoverOutput B R run inv cap r ⊆ unmarkedClass A B R run.p r := by
  classical
  intro x hx
  unfold recoverOutput at hx
  simp only [Finset.mem_filter, List.mem_toFinset] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hx3 := List.mem_of_mem_take hx1
  unfold expansion at hx3
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at hx3
  obtain ⟨a, ha, b, hb, rfl⟩ := hx3
  obtain ⟨b', hb'⟩ := t1_mem_discovered B R run inv r hr ha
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

theorem exp_len {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ)
    (run : Attempt A K L) (inv : Fin K → Fin L → ℕ → Option ℕ)
    (c : ℤ) (hp : 0 < run.p) (hclean : CleanFor B R run.p c) :
    (expansion B R run inv (residue run.p c)).length ≤
      2 * (unmarkedClass A B R run.p (residue run.p c)).card := by
  classical
  set r := residue run.p c with hrdef
  have hr : r < run.p := t1_residue_lt run.p hp c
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
      obtain ⟨hbB, hres⟩ := t1_bucket_res B run.p r hr a b hb
      by_cases hm : a + b ∈ markedSet R B
      · have := hclean _ hm (by rw [hres])
        apply Finset.mem_union_right
        rw [Finset.mem_singleton]; omega
      · apply Finset.mem_union_left
        obtain ⟨b', hb'⟩ := t1_mem_discovered B R run inv r hr (by assumption)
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
      obtain ⟨b, hb⟩ := t1_mem_discovered B R run inv r hr ha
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
  exact htot

lemma mem_partPairs_iff {X B : Finset ℤ} (a b : ℤ) :
    (a, b) ∈ partPairs X B ↔ a ∈ X ∧ b ∈ B := by
  unfold partPairs
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

lemma length_partPairs (X B : Finset ℤ) : (partPairs X B).length = X.card * B.card := by
  unfold partPairs
  rw [List.length_flatMap]
  simp only [List.length_map, Finset.length_sort]
  rw [List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul]

lemma bucket_mem (B : Finset ℤ) (p r : ℕ) (hp : 0 < p) (a b : ℤ) (hb : b ∈ B)
    (hres : residue p (a + b) = r) : b ∈ bucket B p r a := by
  classical
  unfold bucket
  simp only [Finset.mem_sort, Finset.mem_filter]
  refine ⟨hb, ?_⟩
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h0 : 0 ≤ (a + b) % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
  have hr : ((r : ℕ) : ℤ) = (a + b) % (p : ℤ) := by
    rw [← hres]; unfold residue; rw [Int.toNat_of_nonneg h0]
  have h1 : (r : ℤ) - a ≡ b [ZMOD p] := by
    have := (Int.mod_modEq (a + b) p).sub_right a
    rw [← hr] at this
    simpa using this
  unfold residue
  rw [h1.eq]

theorem main {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p)
    (hsize : ∀ k i, (part (run.π k) i).card * B.card ≤ 2 * run.p)
    (hinv : ∀ k i, CorrectInverter (2 * run.p) (paddedMap (part (run.π k) i) B R run.p) (inv k i))
    (hclean : CleanFor B R run.p c)
    (hcap : 2 * (unmarkedClass A B R run.p (residue run.p c)).card ≤ cap)
    (hiso : ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (run.π k) i ∧
        ∀ ab' ∈ unmarkedClass A B R run.p (residue run.p c), ab'.1 ∈ part (run.π k) i → ab'.1 = ab.1) :
    recoverOutput B R run inv cap (residue run.p c) = unmarkedClass A B R run.p (residue run.p c) := by
  classical
  set r := residue run.p c with hrdef
  have hr : r < run.p := t1_residue_lt run.p hp c
  set M := unmarkedClass A B R run.p r with hMdef
  -- discovery
  have hdisc : ∀ ab ∈ M, ab.1 ∈ discovered B R run inv r := by
    intro ab hab
    obtain ⟨k, i, hai, hisol⟩ := hiso ab hab
    have habM := hab
    simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product] at habM
    obtain ⟨⟨_, hbB⟩, hres, hunm⟩ := habM
    set X := part (run.π k) i with hX
    have hmemP : (ab.1, ab.2) ∈ partPairs X B := (mem_partPairs_iff _ _).2 ⟨hai, hbB⟩
    obtain ⟨x₀, hx₀, hget⟩ := List.getElem_of_mem hmemP
    have hx₀2 : x₀ < 2 * run.p := by
      have h1 := length_partPairs X B
      have h2 : X.card * B.card ≤ 2 * run.p := hsize k i
      omega
    have hG₀ : paddedMap X B R run.p x₀ = r := by
      unfold paddedMap
      rw [List.getElem?_eq_getElem hx₀, hget]
      simp [hunm, hres]
    have hI := hinv k i r (by omega)
    unfold InvertsAt at hI
    revert hI
    rcases hq : inv k i r with _ | x
    · intro hI; exact absurd hG₀ (hI x₀ hx₀2)
    · intro hI
      obtain ⟨_, hGx⟩ := hI
      -- analyze paddedMap at x
      have hcase : ∃ ab', (partPairs X B)[x]? = some ab' ∧ ab'.1 + ab'.2 ∉ markedSet R B ∧
          residue run.p (ab'.1 + ab'.2) = r := by
        unfold paddedMap at hGx
        revert hGx
        rcases hpp : (partPairs X B)[x]? with _ | ab'
        · intro h; simp only at h; omega
        · intro h
          simp only at h
          split_ifs at h with hm
          · omega
          · exact ⟨ab', rfl, hm, h⟩
      obtain ⟨ab', hpp, hm', hres'⟩ := hcase
      have hab'mem : ab' ∈ partPairs X B := List.mem_of_getElem? hpp
      obtain ⟨h1, h2⟩ := t1_mem_partPairs hab'mem
      have hab'M : ab' ∈ M := by
        simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨t1_part_subset _ _ h1, h2⟩, hres', hm'⟩
      have heq : ab'.1 = ab.1 := hisol ab' hab'M h1
      unfold discovered
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨k, i, ?_⟩
      rw [hq]
      simp only
      have hG' : paddedMap (part (run.π k) i) B R run.p x = r := hGx
      rw [if_pos hG']
      rw [show (partPairs (part (run.π k) i) B)[x]? = some ab' from hpp]
      simp [heq]
  -- expansion contains M
  have hexp : ∀ ab ∈ M, ab ∈ expansion B R run inv r := by
    intro ab hab
    have hd := hdisc ab hab
    have habM := hab
    simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product] at habM
    obtain ⟨⟨_, hbB⟩, hres, _⟩ := habM
    unfold expansion
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort]
    exact ⟨ab.1, hd, ab.2, bucket_mem B run.p r hp ab.1 ab.2 hbB hres, rfl⟩
  have hlen : (expansion B R run inv r).length ≤ 2 * M.card := exp_len B R run inv c hp hclean
  have htake : (expansion B R run inv r).take cap = expansion B R run inv r :=
    List.take_of_length_le (by omega)
  apply Finset.Subset.antisymm (t1_out_subset B R run inv cap r hr)
  intro ab hab
  unfold recoverOutput
  rw [htake]
  simp only [Finset.mem_filter, List.mem_toFinset]
  refine ⟨hexp ab hab, ?_⟩
  simp only [hMdef, unmarkedClass, Finset.mem_filter] at hab
  exact hab.2.2

end RS3_T1

open RecoveryStorage3SUM.Adaptive in
theorem solution {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p)
    (hsize : ∀ k i, (part (run.π k) i).card * B.card ≤ 2 * run.p)
    (hinv : ∀ k i, CorrectInverter (2 * run.p) (paddedMap (part (run.π k) i) B R run.p) (inv k i))
    (hclean : CleanFor B R run.p c)
    (hcap : 2 * (unmarkedClass A B R run.p (residue run.p c)).card ≤ cap)
    (hiso : ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (run.π k) i ∧
        ∀ ab' ∈ unmarkedClass A B R run.p (residue run.p c), ab'.1 ∈ part (run.π k) i → ab'.1 = ab.1) :
    recoverOutput B R run inv cap (residue run.p c) = unmarkedClass A B R run.p (residue run.p c) :=
  RS3_T1.main B R run inv cap c hp hsize hinv hclean hcap hiso
