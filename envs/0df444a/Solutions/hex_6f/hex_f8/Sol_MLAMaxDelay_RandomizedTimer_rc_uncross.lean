-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_uncross
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:46:56.560176+00:00
-- url     : https://prove2.me/submissions/fce87802-bede-4a2f-8af1-fbacb87aa4e6

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

open MLAMaxDelay.RandomizedTimer

set_option linter.unusedSectionVars false

namespace RC_UX

variable {V : Type} [Fintype V] [DecidableEq V]

lemma epochs_pairwise (I : Input V) : (epochs I).Pairwise (· < ·) := by
  unfold epochs
  exact List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)

lemma mem_epochs (I : Input V) (x : ℝ) : x ∈ epochs I ↔ ∃ r ∈ I.requests, I.arrival r = x := by
  unfold epochs
  rw [Finset.mem_sort, Finset.mem_image]

lemma epochTime_eq (I : Input V) (h : ℕ) (hh : h < (epochs I).length) :
    epochTime I h = (epochs I)[h] := by
  unfold epochTime
  rw [List.getElem?_eq_getElem hh]; rfl

lemma epochTime_lt_iff (I : Input V) (h1 h2 : ℕ) (hh1 : h1 < (epochs I).length)
    (hh2 : h2 < (epochs I).length) : epochTime I h1 < epochTime I h2 ↔ h1 < h2 := by
  rw [epochTime_eq I h1 hh1, epochTime_eq I h2 hh2]
  have hp := List.pairwise_iff_getElem.1 (epochs_pairwise I)
  constructor
  · intro hlt
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h | h
    · exact absurd (hp h2 h1 hh2 hh1 h) (not_lt.2 hlt.le)
    · subst h; exact lt_irrefl _ hlt
  · intro hlt; exact hp h1 h2 hh1 hh2 hlt

lemma epochTime_le_iff (I : Input V) (h1 h2 : ℕ) (hh1 : h1 < (epochs I).length)
    (hh2 : h2 < (epochs I).length) : epochTime I h1 ≤ epochTime I h2 ↔ h1 ≤ h2 := by
  rw [← not_lt, ← not_lt, epochTime_lt_iff I h2 h1 hh2 hh1]

lemma exists_index (I : Input V) (r : ℕ) (hr : r ∈ I.requests) :
    ∃ h, h < (epochs I).length ∧ I.arrival r = epochTime I h := by
  have : I.arrival r ∈ epochs I := (mem_epochs I _).2 ⟨r, hr, rfl⟩
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.1 this
  exact ⟨k, hk, by rw [epochTime_eq I k hk, he]⟩

lemma mem_intervalRequests (I : Input V) (i j r : ℕ) :
    r ∈ intervalRequests I i j ↔ r ∈ I.requests ∧
      ∃ h, i ≤ h ∧ h < j ∧ h < (epochs I).length ∧ I.arrival r = epochTime I h := by
  classical
  unfold intervalRequests
  rw [Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, he⟩
    simp only [List.length_take, List.length_drop] at hk
    have hk1 : k < j - i := lt_of_lt_of_le hk (min_le_left _ _)
    have hk2 : k < (epochs I).length - i := lt_of_lt_of_le hk (min_le_right _ _)
    refine ⟨i + k, by omega, by omega, by omega, ?_⟩
    rw [epochTime_eq I _ (by omega), ← he]
    simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨h, hih, hhj, hhn, he⟩
    refine ⟨h - i, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · rw [he, epochTime_eq I h hhn]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega

lemma intervalRequests_full (I : Input V) :
    intervalRequests I 0 (epochs I).length = I.requests := by
  ext r
  rw [mem_intervalRequests]
  constructor
  · exact fun h => h.1
  · intro hr
    obtain ⟨h, hh, he⟩ := exists_index I r hr
    exact ⟨hr, h, Nat.zero_le _, hh, hh, he⟩

lemma intervalRequests_empty (I : Input V) (i : ℕ) : intervalRequests I i i = ∅ := by
  ext r
  rw [mem_intervalRequests]
  simp only [Finset.notMem_empty, iff_false, not_and]
  rintro _ ⟨h, h1, h2, -⟩; omega

/-! arrival extrema -/

lemma firstArrival_le (I : Input V) {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    firstArrival I A ≤ I.arrival r := by
  unfold firstArrival
  rw [dif_pos ⟨r, hr⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)

lemma le_lastArrival (I : Input V) {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    I.arrival r ≤ lastArrival I A := by
  unfold lastArrival
  rw [dif_pos ⟨r, hr⟩]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hr)

lemma exists_firstArrival (I : Input V) {A : Finset ℕ} (hA : A.Nonempty) :
    ∃ r ∈ A, I.arrival r = firstArrival I A := by
  unfold firstArrival
  rw [dif_pos hA]
  obtain ⟨r, hr, he⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hA.image I.arrival))
  exact ⟨r, hr, he⟩

lemma exists_lastArrival (I : Input V) {A : Finset ℕ} (hA : A.Nonempty) :
    ∃ r ∈ A, I.arrival r = lastArrival I A := by
  unfold lastArrival
  rw [dif_pos hA]
  obtain ⟨r, hr, he⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hA.image I.arrival))
  exact ⟨r, hr, he⟩

/-! kappa subadditivity -/

lemma footprint_union (T : WeightedTree V) (I : Input V) (A B : Finset ℕ) :
    footprint T I (A ∪ B) = footprint T I A ∪ footprint T I B := by
  classical
  unfold footprint
  ext v
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (h | ⟨r, hr, hv⟩)
    · exact Or.inl (Or.inl h)
    · rcases hr with hr | hr
      · exact Or.inl (Or.inr ⟨r, hr, hv⟩)
      · exact Or.inr (Or.inr ⟨r, hr, hv⟩)
  · rintro ((h | ⟨r, hr, hv⟩) | (h | ⟨r, hr, hv⟩))
    · exact Or.inl h
    · exact Or.inr ⟨r, Or.inl hr, hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, Or.inr hr, hv⟩

lemma spatialWeight_union_le (T : WeightedTree V) (S S' : Finset V) :
    spatialWeight T (S ∪ S') ≤ spatialWeight T S + spatialWeight T S' := by
  unfold spatialWeight
  rw [Finset.erase_union_distrib, ← Finset.sum_union_inter]
  have : 0 ≤ ∑ v ∈ S.erase T.root ∩ S'.erase T.root, T.weight v :=
    Finset.sum_nonneg (fun v hv => T.nonneg v
      (Finset.ne_of_mem_erase (Finset.mem_inter.1 hv).1))
  linarith

lemma kappa_union_le (T : WeightedTree V) (I : Input V) (A B : Finset ℕ) :
    kappa T I (A ∪ B) ≤ kappa T I A + kappa T I B := by
  unfold kappa
  rw [footprint_union]
  exact spatialWeight_union_le T _ _

lemma idealCost_union_le (T : WeightedTree V) (I : Input V) (A B : Finset ℕ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h1 : firstArrival I A ≤ lastArrival I B) (h2 : firstArrival I B ≤ lastArrival I A) :
    idealCost T I (A ∪ B) ≤ idealCost T I A + idealCost T I B := by
  unfold idealCost
  have hk := kappa_union_le T I A B
  have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  obtain ⟨r, hr, hre⟩ := exists_firstArrival I hAB
  obtain ⟨s, hs, hse⟩ := exists_lastArrival I hAB
  have hfA := exists_firstArrival I hA
  have hfB := exists_firstArrival I hB
  obtain ⟨a1, ha1, ha1e⟩ := hfA
  obtain ⟨b1, hb1, hb1e⟩ := hfB
  have hA' : firstArrival I A ≤ lastArrival I A := by
    rw [← ha1e]; exact le_lastArrival I ha1
  have hB' : firstArrival I B ≤ lastArrival I B := by
    rw [← hb1e]; exact le_lastArrival I hb1
  have hf : min (firstArrival I A) (firstArrival I B) ≤ firstArrival I (A ∪ B) := by
    rw [← hre]
    rcases Finset.mem_union.1 hr with h | h
    · exact le_trans (min_le_left _ _) (firstArrival_le I h)
    · exact le_trans (min_le_right _ _) (firstArrival_le I h)
  have hl : lastArrival I (A ∪ B) ≤ max (lastArrival I A) (lastArrival I B) := by
    rw [← hse]
    rcases Finset.mem_union.1 hs with h | h
    · exact le_trans (le_lastArrival I h) (le_max_left _ _)
    · exact le_trans (le_lastArrival I h) (le_max_right _ _)
  have key : max (lastArrival I A) (lastArrival I B) - min (firstArrival I A) (firstArrival I B)
      ≤ (lastArrival I A - firstArrival I A) + (lastArrival I B - firstArrival I B) := by
    rcases le_total (lastArrival I A) (lastArrival I B) with h | h <;>
    rcases le_total (firstArrival I A) (firstArrival I B) with h' | h' <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h, h'] <;> linarith
  linarith

/-! Step A: merging -/

def DisjIntervals (I : Input V) (P : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
    lastArrival I A < firstArrival I B ∨ lastArrival I B < firstArrival I A

lemma merge_all (T : WeightedTree V) (I : Input V) :
    ∀ m (P : Finset (Finset ℕ)), P.card = m → IsPartition I P →
      ∃ P', IsPartition I P' ∧ DisjIntervals I P' ∧
        ∑ B ∈ P', idealCost T I B ≤ ∑ B ∈ P, idealCost T I B := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P hcard hP
  by_cases hex : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧
      ¬ (lastArrival I A < firstArrival I B ∨ lastArrival I B < firstArrival I A)
  · obtain ⟨A, hA, B, hB, hAB, hnot⟩ := hex
    push Not at hnot
    obtain ⟨hne, hdisj, hcov⟩ := hP
    set R := (P.erase A).erase B with hR
    have hBA : B ∈ P.erase A := Finset.mem_erase.2 ⟨hAB.symm, hB⟩
    have hPeq : P = insert A (insert B R) := by
      rw [hR, Finset.insert_erase hBA, Finset.insert_erase hA]
    have hAR : A ∉ R := by simp [hR]
    have hBR : B ∉ R := by simp [hR]
    have hRsub : ∀ C ∈ R, C ∈ P ∧ C ≠ A ∧ C ≠ B := by
      intro C hC
      simp only [hR, Finset.mem_erase] at hC
      exact ⟨hC.2.2, hC.2.1, hC.1⟩
    set P' := insert (A ∪ B) R with hP'
    have hcard' : P'.card < m := by
      have h1 : P'.card ≤ R.card + 1 := Finset.card_insert_le _ _
      have h2 : P.card = R.card + 2 := by
        rw [hPeq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hBR]
        simp only [Finset.mem_insert, not_or]; exact ⟨hAB, hAR⟩
      omega
    have hP'part : IsPartition I P' := by
      refine ⟨?_, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.1 hC with h | h
        · rw [h]; exact (hne A hA).mono Finset.subset_union_left
        · exact hne C (hRsub C h).1
      · intro C hC D hD hCD
        rcases Finset.mem_insert.1 hC with h | h <;> rcases Finset.mem_insert.1 hD with h' | h'
        · exact absurd (h.trans h'.symm) hCD
        · obtain ⟨hD1, hD2, hD3⟩ := hRsub D h'
          rw [h]
          exact Finset.disjoint_union_left.2 ⟨hdisj A hA D hD1 (Ne.symm hD2),
            hdisj B hB D hD1 (Ne.symm hD3)⟩
        · obtain ⟨hC1, hC2, hC3⟩ := hRsub C h
          rw [h']
          exact Finset.disjoint_union_right.2 ⟨hdisj C hC1 A hA hC2, hdisj C hC1 B hB hC3⟩
        · exact hdisj C (hRsub C h).1 D (hRsub D h').1 hCD
      · rw [← hcov, hPeq, hP', Finset.biUnion_insert, Finset.biUnion_insert,
          Finset.biUnion_insert]
        simp only [id, Finset.union_assoc]
    obtain ⟨P'', h1, h2, h3⟩ := ih _ hcard' P' rfl hP'part
    refine ⟨P'', h1, h2, le_trans h3 ?_⟩
    have hnotin : A ∪ B ∉ R := by
      intro hin
      obtain ⟨hC1, hC2, -⟩ := hRsub _ hin
      have hd := hdisj A hA (A ∪ B) hC1 (Ne.symm hC2)
      obtain ⟨x, hx⟩ := hne A hA
      exact Finset.disjoint_left.1 hd hx (Finset.mem_union_left _ hx)
    rw [hP', Finset.sum_insert hnotin, hPeq, Finset.sum_insert, Finset.sum_insert hBR]
    · have := idealCost_union_le T I A B (hne A hA) (hne B hB) hnot.2 hnot.1
      linarith
    · simp only [Finset.mem_insert, not_or]; exact ⟨hAB, hAR⟩
  · push Not at hex
    exact ⟨P, hP, fun A hA B hB hAB => hex A hA B hB hAB, le_refl _⟩

/-! Step B: peeling the first epoch -/

lemma peel (T : WeightedTree V) (I : Input V) :
    ∀ m (i : ℕ) (P : Finset (Finset ℕ)), P.card = m → i ≤ (epochs I).length →
      (∀ B ∈ P, B.Nonempty) → (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) →
      DisjIntervals I P → P.biUnion id = intervalRequests I i (epochs I).length →
      ∃ L : List EpochBlock, PartitionsInterval i (epochs I).length L ∧
        (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum
          ≤ ∑ B ∈ P, idealCost T I B := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i P hcard hin hne hdisj hDI hcov
  set n := (epochs I).length with hn
  rcases Nat.lt_or_eq_of_le hin with hlt | heq
  · -- a request at epoch i
    obtain ⟨r, hr, hre⟩ := (mem_epochs I _).1 (List.getElem_mem (l := epochs I) hlt)
    have hri : r ∈ intervalRequests I i n :=
      (mem_intervalRequests I i n r).2 ⟨hr, i, le_rfl, hlt, hlt, by rw [hre, epochTime_eq I i hlt]⟩
    rw [← hcov, Finset.mem_biUnion] at hri
    obtain ⟨B, hB, hrB⟩ := hri
    have hBsub : ∀ t ∈ B, t ∈ intervalRequests I i n := by
      intro t ht; rw [← hcov]; exact Finset.mem_biUnion.2 ⟨B, hB, ht⟩
    have hfB : firstArrival I B = epochTime I i := by
      apply le_antisymm
      · rw [epochTime_eq I i hlt, ← hre]; exact firstArrival_le I hrB
      · obtain ⟨t, ht, hte⟩ := exists_firstArrival I (hne B hB)
        obtain ⟨-, h, hih, -, hhn, he⟩ := (mem_intervalRequests I i n t).1 (hBsub t ht)
        rw [← hte, he]; exact (epochTime_le_iff I i h hlt hhn).2 hih
    obtain ⟨s, hs, hse⟩ := exists_lastArrival I (hne B hB)
    obtain ⟨-, h0, hih0, -, hh0n, he0⟩ := (mem_intervalRequests I i n s).1 (hBsub s hs)
    have hlB : lastArrival I B = epochTime I h0 := by rw [← hse, he0]
    set q := h0 + 1 with hq
    have hBeq : B = intervalRequests I i q := by
      ext t
      rw [mem_intervalRequests]
      constructor
      · intro ht
        obtain ⟨htr, h, hih, -, hhn, he⟩ := (mem_intervalRequests I i n t).1 (hBsub t ht)
        refine ⟨htr, h, hih, ?_, hhn, he⟩
        have : I.arrival t ≤ lastArrival I B := le_lastArrival I ht
        rw [he, hlB, epochTime_le_iff I h h0 hhn hh0n] at this
        omega
      · rintro ⟨htr, h, hih, hhq, hhn, he⟩
        have htin : t ∈ intervalRequests I i n :=
          (mem_intervalRequests I i n t).2 ⟨htr, h, hih, hhn, hhn, he⟩
        rw [← hcov, Finset.mem_biUnion] at htin
        obtain ⟨C, hC, htC⟩ := htin
        by_cases hCB : C = B
        · rw [← hCB]; exact htC
        · exfalso
          have hfC : firstArrival I C ≤ I.arrival t := firstArrival_le I htC
          have hlC : I.arrival t ≤ lastArrival I C := le_lastArrival I htC
          have h1 : I.arrival t ≤ lastArrival I B := by
            rw [he, hlB]; exact (epochTime_le_iff I h h0 hhn hh0n).2 (by omega)
          have h2 : firstArrival I B ≤ I.arrival t := by
            rw [he, hfB]; exact (epochTime_le_iff I i h hlt hhn).2 hih
          rcases hDI B hB C hC (Ne.symm hCB) with h3 | h3 <;> linarith
    have hqn : q ≤ n := by omega
    have hcov' : (P.erase B).biUnion id = intervalRequests I q n := by
      ext t
      rw [Finset.mem_biUnion, mem_intervalRequests]
      constructor
      · rintro ⟨C, hC, htC⟩
        obtain ⟨hCB, hCP⟩ := Finset.mem_erase.1 hC
        have htin : t ∈ intervalRequests I i n := by
          rw [← hcov]; exact Finset.mem_biUnion.2 ⟨C, hCP, htC⟩
        obtain ⟨htr, h, hih, hhn', hhn, he⟩ := (mem_intervalRequests I i n t).1 htin
        refine ⟨htr, h, ?_, hhn', hhn, he⟩
        by_contra hc
        have : t ∈ B := by
          rw [hBeq, mem_intervalRequests]; exact ⟨htr, h, hih, by omega, hhn, he⟩
        exact Finset.disjoint_left.1 (hdisj C hCP B hB hCB) htC this
      · rintro ⟨htr, h, hqh, hhn', hhn, he⟩
        have htin : t ∈ intervalRequests I i n :=
          (mem_intervalRequests I i n t).2 ⟨htr, h, by omega, hhn', hhn, he⟩
        rw [← hcov, Finset.mem_biUnion] at htin
        obtain ⟨C, hC, htC⟩ := htin
        refine ⟨C, Finset.mem_erase.2 ⟨?_, hC⟩, htC⟩
        intro hCB
        have htB : t ∈ intervalRequests I i q := by
          rw [← hBeq, ← hCB]; exact htC
        rw [mem_intervalRequests] at htB
        obtain ⟨-, h', -, hh'q, hh'n, he'⟩ := htB
        have : h = h' := by
          rw [he] at he'
          have a1 := (epochTime_le_iff I h h' hhn hh'n).1 he'.le
          have a2 := (epochTime_le_iff I h' h hh'n hhn).1 he'.ge
          omega
        omega
    have hcardlt : (P.erase B).card < m := by
      rw [Finset.card_erase_of_mem hB]; have := Finset.card_pos.2 ⟨B, hB⟩; omega
    obtain ⟨L, hL, hsum⟩ := ih _ hcardlt q (P.erase B) rfl hqn
      (fun C hC => hne C (Finset.mem_of_mem_erase hC))
      (fun A hA C hC hAC => hdisj A (Finset.mem_of_mem_erase hA) C (Finset.mem_of_mem_erase hC) hAC)
      (fun A hA C hC hAC => hDI A (Finset.mem_of_mem_erase hA) C (Finset.mem_of_mem_erase hC) hAC)
      hcov'
    refine ⟨(i, q) :: L, ⟨rfl, by omega, hqn, hL⟩, ?_⟩
    rw [← Finset.add_sum_erase P _ hB, List.map_cons, List.sum_cons]
    have hc : intervalC T I i q + epochTime I (q - 1) - epochTime I i = idealCost T I B := by
      unfold idealCost intervalC
      rw [← hBeq, hfB, hlB]
      simp [hq]
    simp only at hc ⊢
    linarith
  · -- i = n: nothing left
    have hP : P = ∅ := by
      rw [heq, intervalRequests_empty] at hcov
      by_contra hc
      obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.2 hc
      obtain ⟨x, hx⟩ := hne B hB
      have : x ∈ P.biUnion id := Finset.mem_biUnion.2 ⟨B, hB, hx⟩
      rw [hcov] at this; simp at this
    refine ⟨[], heq, ?_⟩
    simp [hP]

theorem uncross_main (T : WeightedTree V) (I : Input V) (P : Finset (Finset ℕ))
    (hP : IsPartition I P) :
    ∃ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L ∧
      (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum ≤
        ∑ B ∈ P, idealCost T I B := by
  obtain ⟨P', hP', hDI, hle⟩ := merge_all T I _ P rfl hP
  obtain ⟨L, hL, hs⟩ := peel T I _ 0 P' rfl (Nat.zero_le _) hP'.1 hP'.2.1 hDI
    (by rw [hP'.2.2, intervalRequests_full])
  exact ⟨L, hL, le_trans hs hle⟩

end RC_UX

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (P : Finset (Finset ℕ))
    (hP : IsPartition I P) :
    ∃ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L ∧
      (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum ≤ ∑ B ∈ P, idealCost T I B :=
  RC_UX.uncross_main T I P hP
