-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.offline_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:50:05.983231+00:00
-- url     : https://prove2.me/submissions/111d0f0d-b809-4241-9dbb-87153dfd80e2

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential
import Theorems.hex_57.hex_fb.Thm_MLAMaxDelay_RandomizedTimer_rc_dp_correct
import Theorems.hex_1f.hex_f5.Thm_MLAMaxDelay_RandomizedTimer_partition_optimum
import Theorems.hex_bd.hex_58.Thm_MLAMaxDelay_RandomizedTimer_rc_intervalD_partition
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false
namespace RC_DP
open MLAMaxDelay.RandomizedTimer

variable {V : Type} [Fintype V] [DecidableEq V]

lemma epochs_sortedLT (I : Input V) : (epochs I).SortedLT := Finset.sortedLT_sort _

lemma epochs_pairwise (I : Input V) : (epochs I).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (epochs_sortedLT I)

lemma mem_epochs (I : Input V) (x : ℝ) : x ∈ epochs I ↔ ∃ r ∈ I.requests, I.arrival r = x := by
  unfold epochs; rw [Finset.mem_sort, Finset.mem_image]

lemma epochTime_eq (I : Input V) (i : ℕ) (h : i < (epochs I).length) :
    epochTime I i = (epochs I)[i] := by
  unfold epochTime; rw [List.getElem?_eq_getElem h]; rfl

lemma epochTime_lt (I : Input V) {i k : ℕ} (h : i < k) (hk : k < (epochs I).length) :
    epochTime I i < epochTime I k := by
  rw [epochTime_eq I i (by omega), epochTime_eq I k hk]
  exact List.pairwise_iff_getElem.1 (epochs_pairwise I) i k (by omega) hk h

lemma epochTime_le (I : Input V) {i k : ℕ} (h : i ≤ k) (hk : k < (epochs I).length) :
    epochTime I i ≤ epochTime I k := by
  rcases h.lt_or_eq with h | h
  · exact (epochTime_lt I h hk).le
  · rw [h]

lemma epochTime_lt_iff (I : Input V) {i k : ℕ} (hi : i < (epochs I).length)
    (hk : k < (epochs I).length) : epochTime I i < epochTime I k ↔ i < k := by
  constructor
  · intro h; by_contra h'
    exact absurd (epochTime_le I (not_lt.1 h') hi) (not_le.2 h)
  · intro h; exact epochTime_lt I h hk

lemma epochTime_le_iff (I : Input V) {i k : ℕ} (hi : i < (epochs I).length)
    (hk : k < (epochs I).length) : epochTime I i ≤ epochTime I k ↔ i ≤ k := by
  rw [← not_lt, epochTime_lt_iff I hk hi, not_lt]

lemma epochTime_inj (I : Input V) {i k : ℕ} (hi : i < (epochs I).length)
    (hk : k < (epochs I).length) (h : epochTime I i = epochTime I k) : i = k :=
  le_antisymm ((epochTime_le_iff I hi hk).1 h.le) ((epochTime_le_iff I hk hi).1 h.ge)

lemma epochTime_nonneg (I : Input V) (i : ℕ) : 0 ≤ epochTime I i := by
  by_cases h : i < (epochs I).length
  · rw [epochTime_eq I i h]
    obtain ⟨r, hr, he⟩ := (mem_epochs I _).1 (List.getElem_mem h)
    rw [← he]; exact I.nonneg r hr
  · unfold epochTime; rw [List.getElem?_eq_none (by omega)]; simp

lemma exists_index (I : Input V) {r : ℕ} (hr : r ∈ I.requests) :
    ∃ k, k < (epochs I).length ∧ I.arrival r = epochTime I k := by
  have : I.arrival r ∈ epochs I := (mem_epochs I _).2 ⟨r, hr, rfl⟩
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem this
  exact ⟨k, hk, by rw [epochTime_eq I k hk, he]⟩

lemma epoch_has_request (I : Input V) {k : ℕ} (hk : k < (epochs I).length) :
    ∃ r ∈ I.requests, I.arrival r = epochTime I k := by
  rw [epochTime_eq I k hk]; exact (mem_epochs I _).1 (List.getElem_mem hk)

lemma mem_intervalRequests (I : Input V) (i j r : ℕ) :
    r ∈ intervalRequests I i j ↔ r ∈ I.requests ∧
      ∃ k, i ≤ k ∧ k < j ∧ k < (epochs I).length ∧ I.arrival r = epochTime I k := by
  classical
  unfold intervalRequests
  rw [Finset.mem_filter]
  apply and_congr_right; intro _
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨m, hm, he⟩
    simp only [List.length_take, List.length_drop] at hm
    refine ⟨i + m, by omega, by omega, by omega, ?_⟩
    rw [epochTime_eq I _ (by omega), ← he]
    simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨k, hik, hkj, hkn, he⟩
    refine ⟨k - i, by simp; omega, ?_⟩
    rw [he, epochTime_eq I _ hkn]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

lemma intervalRequests_union (I : Input V) {i k j : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) :
    intervalRequests I i k ∪ intervalRequests I k j = intervalRequests I i j := by
  ext r
  simp only [Finset.mem_union, mem_intervalRequests]
  constructor
  · rintro (⟨h, m, a, b, c, d⟩ | ⟨h, m, a, b, c, d⟩)
    · exact ⟨h, m, a, by omega, c, d⟩
    · exact ⟨h, m, by omega, b, c, d⟩
  · rintro ⟨h, m, a, b, c, d⟩
    by_cases hm : m < k
    · exact Or.inl ⟨h, m, a, hm, c, d⟩
    · exact Or.inr ⟨h, m, by omega, b, c, d⟩

lemma intervalRequests_disjoint (I : Input V) {i k k' j : ℕ} (h : k ≤ k') :
    Disjoint (intervalRequests I i k) (intervalRequests I k' j) := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  rw [mem_intervalRequests] at h1 h2
  obtain ⟨-, m, -, hm, hmn, hme⟩ := h1
  obtain ⟨-, m', hm', -, hmn', hme'⟩ := h2
  have := epochTime_inj I hmn hmn' (hme.symm.trans hme')
  omega

lemma intervalRequests_nonempty (I : Input V) {i j : ℕ} (h : i < j) (hj : j ≤ (epochs I).length) :
    (intervalRequests I i j).Nonempty := by
  obtain ⟨r, hr, he⟩ := epoch_has_request I (k := i) (by omega)
  exact ⟨r, (mem_intervalRequests I i j r).2 ⟨hr, i, le_rfl, h, by omega, he⟩⟩

lemma intervalRequests_full (I : Input V) :
    intervalRequests I 0 (epochs I).length = I.requests := by
  ext r
  rw [mem_intervalRequests]
  constructor
  · exact fun h => h.1
  · intro hr
    obtain ⟨k, hk, he⟩ := exists_index I hr
    exact ⟨hr, k, by omega, hk, hk, he⟩

lemma firstArrival_interval (I : Input V) {i j : ℕ} (h : i < j) (hj : j ≤ (epochs I).length) :
    firstArrival I (intervalRequests I i j) = epochTime I i := by
  have hne := intervalRequests_nonempty I h hj
  unfold firstArrival
  rw [dif_pos hne]
  apply le_antisymm
  · obtain ⟨r, hr, he⟩ := epoch_has_request I (k := i) (by omega)
    rw [← he]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
      ((mem_intervalRequests I i j r).2 ⟨hr, i, le_rfl, h, by omega, he⟩))
  · apply Finset.le_min'
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨-, m, hm, -, hmn, hme⟩ := (mem_intervalRequests I i j r).1 hr
    rw [hme]; exact epochTime_le I hm hmn

end RC_DP
namespace RC_DP
open MLAMaxDelay.RandomizedTimer

variable {V : Type} [Fintype V] [DecidableEq V]

lemma PI_le : ∀ {i j : ℕ} {L : List EpochBlock}, PartitionsInterval i j L → i ≤ j
  | _, _, [], h => by simp only [PartitionsInterval] at h; omega
  | _, _, _ :: _, h => by
    simp only [PartitionsInterval] at h
    have := PI_le h.2.2.2; omega

lemma PI_mem : ∀ {i j : ℕ} {L : List EpochBlock}, PartitionsInterval i j L →
    ∀ b ∈ L, i ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ j
  | _, _, [], _, b, hb => by simp at hb
  | _, _, c :: L, h, b, hb => by
    simp only [PartitionsInterval] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨a1, a2, a3, -⟩ := h; exact ⟨by omega, by omega, by omega⟩
    · have := PI_mem h.2.2.2 b hb; omega

lemma PI_pairwise : ∀ {i j : ℕ} {L : List EpochBlock}, PartitionsInterval i j L →
    L.Pairwise (fun b b' => b.2 ≤ b'.1)
  | _, _, [], _ => List.Pairwise.nil
  | _, _, c :: L, h => by
    simp only [PartitionsInterval] at h
    refine List.Pairwise.cons (fun b hb => (PI_mem h.2.2.2 b hb).1) (PI_pairwise h.2.2.2)

lemma PI_append : ∀ {i k j : ℕ} {L1 L2 : List EpochBlock}, PartitionsInterval i k L1 →
    PartitionsInterval k j L2 → PartitionsInterval i j (L1 ++ L2)
  | _, _, _, [], _, h1, h2 => by simp only [PartitionsInterval] at h1; subst h1; simpa using h2
  | _, _, _, c :: L1, _, h1, h2 => by
    simp only [PartitionsInterval] at h1
    simp only [List.cons_append, PartitionsInterval]
    have := PI_le h1.2.2.2; have := PI_le h2
    exact ⟨h1.1, h1.2.1, by omega, PI_append h1.2.2.2 h2⟩

lemma PI_singleton {i j : ℕ} (h : i < j) : PartitionsInterval i j [(i, j)] := by
  simp [PartitionsInterval, h]

lemma PI_snoc_inv : ∀ {i j : ℕ} {L : List EpochBlock}, PartitionsInterval i j L → L ≠ [] →
    ∃ L' p, L = L' ++ [(p, j)] ∧ PartitionsInterval i p L' ∧ p < j
  | _, _, [], _, hne => absurd rfl hne
  | i, j, c :: L, h, _ => by
    simp only [PartitionsInterval] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hL : L = []
    · subst hL
      simp only [PartitionsInterval] at h4
      refine ⟨[], i, ?_, rfl, by omega⟩
      obtain ⟨c1, c2⟩ := c; simp only at h1 h4; subst h1; subst h4; rfl
    · obtain ⟨L', p, rfl, hp, hpj⟩ := PI_snoc_inv h4 hL
      refine ⟨c :: L', p, rfl, ?_, hpj⟩
      simp only [PartitionsInterval]
      have := PI_le hp
      exact ⟨h1, h2, by omega, hp⟩

/-- block cost -/
noncomputable def bc (T : WeightedTree V) (I : Input V) (b : EpochBlock) : ℝ :=
  intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1

/-- block service -/
noncomputable def bs (T : WeightedTree V) (I : Input V) (b : EpochBlock) : Service V :=
  (epochTime I (b.2-1), footprint T I (intervalRequests I b.1 b.2))

lemma mem_footprint (T : WeightedTree V) (I : Input V) (A : Finset ℕ) (v : V) :
    v ∈ footprint T I A ↔ v = T.root ∨
      ∃ r ∈ A, HarelTarjan.Compressed.IsAncestor T.toRootedTree v (I.location r) := by
  classical
  unfold footprint
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]

lemma location_mem_footprint (T : WeightedTree V) (I : Input V) {A : Finset ℕ} {r : ℕ}
    (hr : r ∈ A) : I.location r ∈ footprint T I A :=
  (mem_footprint T I A _).2 (Or.inr ⟨r, hr, 0, rfl⟩)

lemma footprint_rooted (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    RootedService T.toRootedTree (footprint T I A) := by
  refine ⟨(mem_footprint T I A _).2 (Or.inl rfl), fun v hv => ?_⟩
  rcases (mem_footprint T I A v).1 hv with h | ⟨r, hr, k, hk⟩
  · subst h; rw [T.parent_root]; exact (mem_footprint T I A _).2 (Or.inl rfl)
  · refine (mem_footprint T I A _).2 (Or.inr ⟨r, hr, k+1, ?_⟩)
    rw [Function.iterate_succ_apply', hk]

lemma cleared_block (T : WeightedTree V) (I : Input V) {i q : ℕ} (hiq : i < q)
    (hq : q ≤ (epochs I).length) :
    cleared I (intervalRequests I i (epochs I).length) (bs T I (i, q)) = intervalRequests I i q := by
  classical
  ext r
  unfold cleared bs
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, -⟩
    obtain ⟨hr, m, hm, -, hmn, hme⟩ := (mem_intervalRequests I _ _ r).1 h1
    have : m ≤ q - 1 := (epochTime_le_iff I hmn (by omega)).1 (hme ▸ h2)
    exact (mem_intervalRequests I _ _ r).2 ⟨hr, m, hm, by omega, hmn, hme⟩
  · intro h
    obtain ⟨hr, m, hm, hmq, hmn, hme⟩ := (mem_intervalRequests I _ _ r).1 h
    refine ⟨(mem_intervalRequests I _ _ r).2 ⟨hr, m, hm, hmn, hmn, hme⟩, ?_,
      location_mem_footprint T I h⟩
    rw [hme]; exact epochTime_le I (by omega) (by omega)

lemma charge_block (T : WeightedTree V) (I : Input V) {i q : ℕ} (hiq : i < q)
    (hq : q ≤ (epochs I).length) :
    serviceCharge T I (intervalRequests I i q) (bs T I (i, q)) = bc T I (i, q) := by
  unfold serviceCharge bs bc
  rw [if_neg (intervalRequests_nonempty I hiq hq).ne_empty, firstArrival_interval I hiq hq]
  unfold intervalC kappa
  simp only; ring

lemma sdiff_block (I : Input V) {i q : ℕ} (hiq : i ≤ q) (hq : q ≤ (epochs I).length) :
    intervalRequests I i (epochs I).length \ intervalRequests I i q =
      intervalRequests I q (epochs I).length := by
  rw [← intervalRequests_union I hiq hq, Finset.union_sdiff_cancel_left
    (intervalRequests_disjoint I le_rfl)]

lemma trace_blocks (T : WeightedTree V) (I : Input V) : ∀ (L : List EpochBlock) (i : ℕ),
    PartitionsInterval i (epochs I).length L →
    traceFrom T I (intervalRequests I i (epochs I).length) (L.map (bs T I)) =
      L.map (fun b => (bs T I b, intervalRequests I b.1 b.2, bc T I b))
  | [], _, _ => rfl
  | c :: L, i, h => by
    simp only [PartitionsInterval] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨c1, c2⟩ := c
    simp only at h1 h2 h3 h4; subst h1
    simp only [List.map_cons, traceFrom]
    rw [cleared_block T I h2 h3, charge_block T I h2 h3, sdiff_block I h2.le h3,
      trace_blocks T I L c2 h4]

lemma remaining_blocks (T : WeightedTree V) (I : Input V) : ∀ (L : List EpochBlock) (i : ℕ),
    PartitionsInterval i (epochs I).length L →
    remainingAfter I (intervalRequests I i (epochs I).length) (L.map (bs T I)) = ∅
  | [], i, h => by
    simp only [PartitionsInterval] at h
    simp only [List.map_nil, remainingAfter]
    subst h
    ext r; simp only [Finset.notMem_empty, iff_false]
    intro hr
    obtain ⟨-, m, h1, h2, -⟩ := (mem_intervalRequests I _ _ r).1 hr
    omega
  | c :: L, i, h => by
    simp only [PartitionsInterval] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨c1, c2⟩ := c
    simp only at h1 h2 h3 h4; subst h1
    simp only [List.map_cons, remainingAfter]
    rw [cleared_block T I h2 h3, sdiff_block I h2.le h3]
    exact remaining_blocks T I L c2 h4

theorem blocks_feasible_cost (T : WeightedTree V) (I : Input V) (L : List EpochBlock)
    (hL : PartitionsInterval 0 (epochs I).length L) :
    Feasible T I (L.map (bs T I)) ∧ rawCost T I (L.map (bs T I)) = (L.map (bc T I)).sum := by
  have hfull := intervalRequests_full I
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.pairwise_map]
    refine (PI_pairwise hL).imp_of_mem (fun {b b'} hb hb' hbb => ?_)
    have := PI_mem hL b hb; have := PI_mem hL b' hb'
    exact epochTime_le I (by omega) (by omega)
  · intro s hs
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨epochTime_nonneg I _, footprint_rooted T I _⟩
  · rw [← hfull]; exact remaining_blocks T I L 0 hL
  · unfold rawCost trace
    rw [← hfull, trace_blocks T I L 0 hL, List.map_map]
    rfl

end RC_DP
namespace RC_DP
open MLAMaxDelay.RandomizedTimer

variable {V : Type} [Fintype V] [DecidableEq V]

lemma restrict_full (I : Input V) (A : Finset ℕ) (h : A = I.requests) :
    restrictInput I A = I := by
  subst h; cases I; simp [restrictInput]

lemma intervalD_full (T : WeightedTree V) (I : Input V) :
    intervalD T I 0 (epochs I).length = optimumReal T I := by
  unfold intervalD
  rw [restrict_full I _ (intervalRequests_full I)]

lemma part (T : WeightedTree V) (I : Input V) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ (epochs I).length) :
    (∀ L : List EpochBlock, PartitionsInterval i j L → intervalD T I i j ≤ (L.map (bc T I)).sum) ∧
    ∃ L : List EpochBlock, PartitionsInterval i j L ∧ intervalD T I i j = (L.map (bc T I)).sum :=
  rc_intervalD_partition T I i j hij hjn

end RC_DP

open MLAMaxDelay.RandomizedTimer RC_DP in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    (offlineAlgorithm T I).value = optimumReal T I ∧
    ENNReal.ofReal (offlineAlgorithm T I).value = optimum T I ∧
    Feasible T I (offlineAlgorithm T I).schedule ∧
    cost T I (offlineAlgorithm T I).schedule = optimum T I ∧
    (∀ i j : ℕ, i < j → j ≤ (epochs I).length →
      intervalD T I i j = finiteMinimum i j (fun p =>
        intervalD T I i p + intervalC T I p j + epochTime I (j-1) - epochTime I p)) := by
  obtain ⟨hf, hraw, ⟨L, hL, hv⟩, hmin⟩ := rc_dp_correct T I
  change (offlineAlgorithm T I).value = (L.map (bc T I)).sum at hv
  change ∀ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L →
    (offlineAlgorithm T I).value ≤ (L.map (bc T I)).sum at hmin
  obtain ⟨hD1, L', hL', hD2⟩ := part T I (Nat.zero_le _) le_rfl
  have hval : (offlineAlgorithm T I).value = optimumReal T I := by
    rw [← intervalD_full]
    exact le_antisymm ((hmin L' hL').trans hD2.ge) (hv ▸ hD1 L hL)
  have hfin := (partition_optimum T I).2.1
  have hopt : ENNReal.ofReal (offlineAlgorithm T I).value = optimum T I := by
    rw [hval]; unfold optimumReal; exact ENNReal.ofReal_toReal hfin
  refine ⟨hval, hopt, hf, ?_, ?_⟩
  · unfold cost; rw [if_pos hf, hraw, hopt]
  · intro i j hij hjn
    have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.2 ⟨le_rfl, hij⟩⟩
    unfold finiteMinimum
    rw [dif_pos hne]
    have hf' : ∀ p, intervalD T I i p + intervalC T I p j + epochTime I (j-1) - epochTime I p =
        intervalD T I i p + bc T I (p, j) := fun p => by unfold bc; simp only; ring
    apply le_antisymm
    · apply Finset.le_min'
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.1 hp
      obtain ⟨-, Lp, hLp, hLpv⟩ := part T I hp1 (by omega)
      rw [hf', hLpv]
      have := (part T I hij.le hjn).1 (Lp ++ [(p, j)]) (PI_append hLp (PI_singleton hp2))
      simpa using this
    · obtain ⟨-, Lj, hLj, hLjv⟩ := part T I hij.le hjn
      have hne' : Lj ≠ [] := by rintro rfl; simp [PartitionsInterval] at hLj; omega
      obtain ⟨Lq, p, rfl, hLq, hpj⟩ := PI_snoc_inv hLj hne'
      have hip := PI_le hLq
      refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _
        (Finset.mem_Ico.2 ⟨hip, hpj⟩))).trans ?_
      rw [hf', hLjv]
      have := (part T I hip (by omega)).1 Lq hLq
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      linarith
