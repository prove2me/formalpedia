-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_dp_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:28.159204+00:00
-- url     : https://prove2.me/submissions/ad2d313a-8636-4970-b9f5-bba296aeafc6

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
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

lemma foldl_argmin (f : ℕ → ℝ) : ∀ (l : List ℕ) (b : ℕ),
    ((l.foldl (fun best p => if f p < f best then p else best) b) = b ∨
      (l.foldl (fun best p => if f p < f best then p else best) b) ∈ l) ∧
    f (l.foldl (fun best p => if f p < f best then p else best) b) ≤ f b ∧
    ∀ x ∈ l, f (l.foldl (fun best p => if f p < f best then p else best) b) ≤ f x
  | [], b => by simp
  | x :: l, b => by
    simp only [List.foldl_cons]
    set b' := if f x < f b then x else b with hb'
    obtain ⟨h1, h2, h3⟩ := foldl_argmin f l b'
    have hb'b : f b' ≤ f b := by rw [hb']; split_ifs with h <;> linarith
    have hb'x : f b' ≤ f x := by rw [hb']; split_ifs with h <;> linarith
    refine ⟨?_, h2.trans hb'b, ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1, hb']; split_ifs
        · exact Or.inr (List.mem_cons_self)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h2.trans hb'x
      · exact h3 y hy

lemma length_dpTable (T : WeightedTree V) (I : Input V) : ∀ j, (dpTable T I j).length = j + 1
  | 0 => rfl
  | j+1 => by simp [dpTable, length_dpTable T I j]

lemma entryAt_prefix (T : WeightedTree V) (I : Input V) (p : ℕ) : ∀ j, p ≤ j →
    entryAt (dpTable T I j) p = entryAt (dpTable T I p) p
  | 0, h => by rw [Nat.le_zero.1 h]
  | j+1, h => by
    rcases h.lt_or_eq with h | h
    · rw [← entryAt_prefix T I p j (by omega)]
      unfold entryAt
      simp only [dpTable]
      rw [List.getElem?_append_left (by rw [length_dpTable]; omega)]
    · rw [h]

noncomputable def E (T : WeightedTree V) (I : Input V) (j : ℕ) : DPEntry V :=
  entryAt (dpTable T I j) j

lemma E_succ (T : WeightedTree V) (I : Input V) (j : ℕ) :
    E T I (j+1) = ⟨dpCandidate T I (dpTable T I j) (j+1) (bestPredecessor T I (dpTable T I j) (j+1)),
      bestPredecessor T I (dpTable T I j) (j+1),
      (entryAt (dpTable T I j) (bestPredecessor T I (dpTable T I j) (j+1))).schedule ++
        [(epochTime I j, footprint T I (intervalRequests I
          (bestPredecessor T I (dpTable T I j) (j+1)) (j+1)))]⟩ := by
  unfold E entryAt
  simp only [dpTable]
  rw [List.getElem?_append_right (by rw [length_dpTable])]
  simp [length_dpTable]
  rfl

lemma cand_eq (T : WeightedTree V) (I : Input V) (j p : ℕ) (hp : p ≤ j) :
    dpCandidate T I (dpTable T I j) (j+1) p = (E T I p).value + bc T I (p, j+1) := by
  unfold dpCandidate bc E
  rw [entryAt_prefix T I p j hp]
  simp only; ring

theorem dp_inv (T : WeightedTree V) (I : Input V) : ∀ j, j ≤ (epochs I).length →
    (∃ L, PartitionsInterval 0 j L ∧ (E T I j).value = (L.map (bc T I)).sum ∧
      (E T I j).schedule = L.map (bs T I)) ∧
    ∀ L, PartitionsInterval 0 j L → (E T I j).value ≤ (L.map (bc T I)).sum := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  cases j with
  | zero =>
    refine ⟨⟨[], rfl, rfl, rfl⟩, fun L hL => ?_⟩
    cases L with
    | nil => exact le_refl _
    | cons b L =>
      have := PI_mem hL b List.mem_cons_self; omega
  | succ j =>
    set tab := dpTable T I j
    set p := bestPredecessor T I tab (j+1) with hp
    obtain ⟨hpm, hpb, hpx⟩ := foldl_argmin (dpCandidate T I tab (j+1)) (List.range (j+1)) 0
    have hpj : p ≤ j := by
      rcases hpm with h | h
      · rw [hp]; unfold bestPredecessor; rw [h]; omega
      · have := List.mem_range.1 h; unfold bestPredecessor at hp; omega
    have hval : (E T I (j+1)).value = (E T I p).value + bc T I (p, j+1) := by
      rw [E_succ]; exact cand_eq T I j p hpj
    refine ⟨?_, fun L hL => ?_⟩
    · obtain ⟨⟨L, hL, hLv, hLs⟩, -⟩ := ih p (by omega) (by omega)
      refine ⟨L ++ [(p, j+1)], PI_append hL (PI_singleton (by omega)), ?_, ?_⟩
      · rw [hval, hLv]; simp
      · rw [E_succ]
        simp only
        unfold E at hLs
        rw [entryAt_prefix T I p j hpj, hLs]
        simp [bs]
        rfl
    · have hne : L ≠ [] := by rintro rfl; simp [PartitionsInterval] at hL
      obtain ⟨L', q, rfl, hL', hq⟩ := PI_snoc_inv hL hne
      have h1 := (ih q (by omega) (by omega)).2 L' hL'
      have h2 : dpCandidate T I tab (j+1) p ≤ dpCandidate T I tab (j+1) q := by
        have := hpx q (List.mem_range.2 (by omega))
        unfold bestPredecessor at hp; rw [hp]; exact this
      rw [cand_eq T I j p hpj, cand_eq T I j q (by omega)] at h2
      rw [hval]; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      linarith

end RC_DP
open MLAMaxDelay.RandomizedTimer RC_DP in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    Feasible T I (offlineAlgorithm T I).schedule ∧
    rawCost T I (offlineAlgorithm T I).schedule = (offlineAlgorithm T I).value ∧
    (∃ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L ∧
      (offlineAlgorithm T I).value = (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum) ∧
    ∀ L : List EpochBlock, PartitionsInterval 0 (epochs I).length L →
      (offlineAlgorithm T I).value ≤ (L.map (fun b => intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1)).sum := by
  obtain ⟨⟨L, hL, hv, hs⟩, hmin⟩ := dp_inv T I (epochs I).length le_rfl
  have he : offlineAlgorithm T I = E T I (epochs I).length := rfl
  obtain ⟨hf, hc⟩ := blocks_feasible_cost T I L hL
  rw [he, hs]
  exact ⟨hf, by rw [hc, hv], ⟨L, hL, hv⟩, hmin⟩
