-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.coverage_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:43:12.977166+00:00
-- url     : https://prove2.me/submissions/24fbc756-f51d-44fb-9eb6-9a415c7f7783

import Definitions.hex_0a.hex_3f.Def_MLAMaxDelay_RandomizedTimer_Model
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular

open MLAMaxDelay.RandomizedTimer

namespace RC_TR

variable {V : Type} [Fintype V] [DecidableEq V]

lemma mem_footprint (T : WeightedTree V) (I : Input V) (A : Finset ℕ) (v : V) :
    v ∈ footprint T I A ↔ v = T.root ∨
      ∃ r ∈ A, HarelTarjan.Compressed.IsAncestor T.toRootedTree v (I.location r) := by
  classical
  unfold footprint
  simp

lemma footprint_union (T : WeightedTree V) (I : Input V) (A B : Finset ℕ) :
    footprint T I (A ∪ B) = footprint T I A ∪ footprint T I B := by
  ext v
  simp only [mem_footprint, Finset.mem_union]
  constructor
  · rintro (h | ⟨r, hr, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases hr with hr | hr
      · exact Or.inl (Or.inr ⟨r, hr, h⟩)
      · exact Or.inr (Or.inr ⟨r, hr, h⟩)
  · rintro ((h | ⟨r, hr, h⟩) | (h | ⟨r, hr, h⟩))
    · exact Or.inl h
    · exact Or.inr ⟨r, Or.inl hr, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, Or.inr hr, h⟩

lemma footprint_mono (T : WeightedTree V) (I : Input V) {A B : Finset ℕ} (h : A ⊆ B) :
    footprint T I A ⊆ footprint T I B := by
  intro v
  simp only [mem_footprint]
  rintro (h' | ⟨r, hr, h'⟩)
  · exact Or.inl h'
  · exact Or.inr ⟨r, h hr, h'⟩

lemma spatialWeight_mono (T : WeightedTree V) {S S' : Finset V} (h : S ⊆ S') :
    spatialWeight T S ≤ spatialWeight T S' := by
  unfold spatialWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ h)
  intro v hv _
  exact T.nonneg v (Finset.ne_of_mem_erase hv)

lemma spatialWeight_nonneg (T : WeightedTree V) (S : Finset V) : 0 ≤ spatialWeight T S := by
  unfold spatialWeight
  exact Finset.sum_nonneg (fun v hv => T.nonneg v (Finset.ne_of_mem_erase hv))

lemma spatialWeight_union_inter (T : WeightedTree V) (S S' : Finset V) :
    spatialWeight T (S ∪ S') + spatialWeight T (S ∩ S') =
      spatialWeight T S + spatialWeight T S' := by
  unfold spatialWeight
  have h2 : (S ∩ S').erase T.root = S.erase T.root ∩ S'.erase T.root := by
    ext v; simp only [Finset.mem_erase, Finset.mem_inter]; tauto
  rw [Finset.erase_union_distrib, h2]
  exact Finset.sum_union_inter

lemma kappa_nonneg (T : WeightedTree V) (I : Input V) (A : Finset ℕ) : 0 ≤ kappa T I A :=
  spatialWeight_nonneg T _

lemma kappa_mono (T : WeightedTree V) (I : Input V) {A B : Finset ℕ} (h : A ⊆ B) :
    kappa T I A ≤ kappa T I B :=
  spatialWeight_mono T (footprint_mono T I h)

lemma kappa_empty (T : WeightedTree V) (I : Input V) : kappa T I ∅ = 0 := by
  unfold kappa spatialWeight
  have : footprint T I ∅ = {T.root} := by
    ext v; simp [mem_footprint]
  rw [this]; simp

lemma kappa_submod (T : WeightedTree V) (I : Input V) (A B : Finset ℕ) :
    kappa T I (A ∪ B) + kappa T I (A ∩ B) ≤ kappa T I A + kappa T I B := by
  unfold kappa
  rw [footprint_union]
  have e := spatialWeight_union_inter T (footprint T I A) (footprint T I B)
  have : footprint T I (A ∩ B) ⊆ footprint T I A ∩ footprint T I B :=
    Finset.subset_inter (footprint_mono T I Finset.inter_subset_left)
      (footprint_mono T I Finset.inter_subset_right)
  linarith [spatialWeight_mono T this]

lemma kappa_subadd (T : WeightedTree V) (I : Input V) (A B : Finset ℕ) :
    kappa T I (A ∪ B) ≤ kappa T I A + kappa T I B := by
  linarith [kappa_submod T I A B, kappa_nonneg T I (A ∩ B)]

lemma kappa_dr (T : WeightedTree V) (I : Input V) (A B Y : Finset ℕ) (h : A ⊆ B) :
    kappa T I (B ∪ Y) - kappa T I B ≤ kappa T I (A ∪ Y) - kappa T I A := by
  have h1 := kappa_submod T I (A ∪ Y) B
  have hu : A ∪ Y ∪ B = B ∪ Y := by
    ext x; simp only [Finset.mem_union]; constructor
    · rintro ((hx | hx) | hx)
      · exact Or.inl (h hx)
      · exact Or.inr hx
      · exact Or.inl hx
    · rintro (hx | hx)
      · exact Or.inr hx
      · exact Or.inl (Or.inr hx)
  have hi : A ⊆ (A ∪ Y) ∩ B := Finset.subset_inter Finset.subset_union_left h
  rw [hu] at h1
  linarith [kappa_mono T I hi]

end RC_TR

open RC_TR in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    kappa T I ∅ = 0 ∧ (∀ A, 0 ≤ kappa T I A) ∧
    (∀ A B, A ⊆ B → kappa T I A ≤ kappa T I B) ∧
    (∀ A B, kappa T I (A ∪ B) ≤ kappa T I A + kappa T I B) ∧
    SubsamplingSM.Offline.IsSubmodular (kappa T I) ∧
    (∀ A B, kappa T I (A ∪ B) + kappa T I (A ∩ B) ≤ kappa T I A + kappa T I B) ∧
    (∀ A B Y, A ⊆ B → kappa T I (B ∪ Y) - kappa T I B ≤
      kappa T I (A ∪ Y) - kappa T I A) := by
  refine ⟨kappa_empty T I, kappa_nonneg T I, fun A B h => kappa_mono T I h,
    kappa_subadd T I, ?_, kappa_submod T I, fun A B Y h => kappa_dr T I A B Y h⟩
  intro A B e hAB _
  have := kappa_dr T I A B {e} hAB
  rw [Finset.insert_eq, Finset.insert_eq, Finset.union_comm {e} B, Finset.union_comm {e} A]
  exact this
