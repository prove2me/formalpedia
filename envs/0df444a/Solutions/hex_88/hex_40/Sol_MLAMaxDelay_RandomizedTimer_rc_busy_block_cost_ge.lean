-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_busy_block_cost_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:51:39.084878+00:00
-- url     : https://prove2.me/submissions/016f2fb8-ca45-43ea-8a73-0ae5515d3632

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential
import Theorems.hex_b6.hex_49.Thm_MLAMaxDelay_RandomizedTimer_offline_correct
import Theorems.hex_6d.hex_75.Thm_MLAMaxDelay_RandomizedTimer_coverage_properties
import Theorems.hex_62.hex_7d.Thm_MLAMaxDelay_RandomizedTimer_interval_bounds
import Theorems.hex_20.hex_d9.Thm_MLAMaxDelay_RandomizedTimer_rc_greedy_props

open MLAMaxDelay.RandomizedTimer

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RC_BB

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Epoch basics -/

lemma epochs_sortedLT (I : Input V) : (epochs I).SortedLT := by
  unfold epochs; exact Finset.sortedLT_sort _

lemma epochTime_eq (I : Input V) (t : ℕ) (ht : t < (epochs I).length) :
    epochTime I t = (epochs I)[t] := by
  unfold epochTime; simp [List.getElem?_eq_getElem ht]

lemma epochTime_lt (I : Input V) {s t : ℕ} (hst : s < t) (ht : t < (epochs I).length) :
    epochTime I s < epochTime I t := by
  rw [epochTime_eq I s (by omega), epochTime_eq I t ht]
  exact (epochs_sortedLT I).getElem_lt_getElem_of_lt hst

lemma epochTime_le (I : Input V) {s t : ℕ} (hst : s ≤ t) (ht : t < (epochs I).length) :
    epochTime I s ≤ epochTime I t := by
  rcases hst.lt_or_eq with h | h
  · exact (epochTime_lt I h ht).le
  · rw [h]

lemma mem_epochs (I : Input V) (x : ℝ) : x ∈ epochs I ↔ ∃ r ∈ I.requests, I.arrival r = x := by
  unfold epochs; rw [Finset.mem_sort, Finset.mem_image]

lemma epochTime_nonneg (I : Input V) (t : ℕ) : 0 ≤ epochTime I t := by
  by_cases ht : t < (epochs I).length
  · rw [epochTime_eq I t ht]
    obtain ⟨r, hr, hx⟩ := (mem_epochs I _).1 (List.getElem_mem ht)
    rw [← hx]; exact I.nonneg r hr
  · unfold epochTime; simp [List.getElem?_eq_none (by omega : (epochs I).length ≤ t)]

lemma arrival_index (I : Input V) {r : ℕ} (hr : r ∈ I.requests) :
    ∃ t, t < (epochs I).length ∧ I.arrival r = epochTime I t := by
  have : I.arrival r ∈ epochs I := (mem_epochs I _).2 ⟨r, hr, rfl⟩
  obtain ⟨t, ht, he⟩ := List.getElem_of_mem this
  exact ⟨t, ht, by rw [epochTime_eq I t ht, he]⟩

lemma epoch_request (I : Input V) {t : ℕ} (ht : t < (epochs I).length) :
    ∃ r ∈ I.requests, I.arrival r = epochTime I t := by
  rw [epochTime_eq I t ht]; exact (mem_epochs I _).1 (List.getElem_mem ht)

lemma epochTime_inj (I : Input V) {s t : ℕ} (hs : s < (epochs I).length)
    (ht : t < (epochs I).length) (h : epochTime I s = epochTime I t) : s = t := by
  rcases lt_trichotomy s t with h' | h' | h'
  · exact absurd h (epochTime_lt I h' ht).ne
  · exact h'
  · exact absurd h (epochTime_lt I h' hs).ne'

lemma mem_drop_take (l : List ℝ) (i j : ℕ) (x : ℝ) :
    x ∈ (l.drop i).take (j - i) ↔ ∃ t, i ≤ t ∧ t < j ∧ ∃ h : t < l.length, l[t] = x := by
  constructor
  · intro hx
    obtain ⟨u, hu, he⟩ := List.getElem_of_mem hx
    simp only [List.length_take, List.length_drop] at hu
    refine ⟨i + u, by omega, by omega, by omega, ?_⟩
    rw [← he]; simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨t, hit, htj, htl, he⟩
    have : (l.drop i).take (j - i) = (l.drop i).take (j - i) := rfl
    rw [List.mem_iff_getElem]
    refine ⟨t - i, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      rw [← he]; congr 1; omega

lemma mem_iR (I : Input V) (i j : ℕ) (r : ℕ) :
    r ∈ intervalRequests I i j ↔ r ∈ I.requests ∧
      ∃ t, i ≤ t ∧ t < j ∧ t < (epochs I).length ∧ I.arrival r = epochTime I t := by
  classical
  unfold intervalRequests
  rw [Finset.mem_filter, mem_drop_take]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [epochTime_eq I t h3, h4]⟩
  · rintro ⟨t, h1, h2, h3, h4⟩; exact ⟨t, h1, h2, h3, by rw [h4, epochTime_eq I t h3]⟩

lemma iR_subset_req (I : Input V) (i j : ℕ) : intervalRequests I i j ⊆ I.requests := by
  intro r hr; exact ((mem_iR I i j r).1 hr).1

lemma iR_full (I : Input V) : intervalRequests I 0 (epochs I).length = I.requests := by
  ext r; rw [mem_iR]
  constructor
  · exact fun h => h.1
  · intro hr
    obtain ⟨t, ht, he⟩ := arrival_index I hr
    exact ⟨hr, t, Nat.zero_le _, ht, ht, he⟩

lemma iR_union (I : Input V) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    intervalRequests I i j ∪ intervalRequests I j k = intervalRequests I i k := by
  ext r; simp only [Finset.mem_union, mem_iR]
  constructor
  · rintro (⟨h, t, h1, h2, h3, h4⟩ | ⟨h, t, h1, h2, h3, h4⟩)
    · exact ⟨h, t, h1, by omega, h3, h4⟩
    · exact ⟨h, t, by omega, h2, h3, h4⟩
  · rintro ⟨h, t, h1, h2, h3, h4⟩
    by_cases htj : t < j
    · exact Or.inl ⟨h, t, h1, htj, h3, h4⟩
    · exact Or.inr ⟨h, t, by omega, h2, h3, h4⟩

lemma iR_sdiff (I : Input V) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    intervalRequests I i k \ intervalRequests I i j = intervalRequests I j k := by
  ext r; simp only [Finset.mem_sdiff, mem_iR]
  constructor
  · rintro ⟨⟨h, t, h1, h2, h3, h4⟩, hn⟩
    refine ⟨h, t, ?_, h2, h3, h4⟩
    by_contra hc
    exact hn ⟨h, t, h1, by omega, h3, h4⟩
  · rintro ⟨h, t, h1, h2, h3, h4⟩
    refine ⟨⟨h, t, by omega, h2, h3, h4⟩, ?_⟩
    rintro ⟨-, u, u1, u2, u3, u4⟩
    have := epochTime_inj I u3 h3 (u4.symm.trans h4)
    omega

lemma iR_mono (I : Input V) {i j k : ℕ} (hjk : j ≤ k) :
    intervalRequests I i j ⊆ intervalRequests I i k := by
  intro r hr; rw [mem_iR] at hr ⊢
  obtain ⟨h, t, h1, h2, h3, h4⟩ := hr
  exact ⟨h, t, h1, by omega, h3, h4⟩

lemma iR_nonempty (I : Input V) {i k : ℕ} (hik : i < k) (hk : k ≤ (epochs I).length) :
    (intervalRequests I i k).Nonempty := by
  obtain ⟨r, hr, he⟩ := epoch_request I (by omega : i < (epochs I).length)
  exact ⟨r, (mem_iR I i k r).2 ⟨hr, i, le_rfl, hik, by omega, he⟩⟩

lemma iR_single (I : Input V) {k : ℕ} (hk : k < (epochs I).length) :
    I.requests.filter (fun r => I.arrival r = epochTime I k) = intervalRequests I k (k+1) := by
  ext r; rw [Finset.mem_filter, mem_iR]
  constructor
  · rintro ⟨h, he⟩; exact ⟨h, k, le_rfl, by omega, hk, he⟩
  · rintro ⟨h, t, h1, h2, h3, h4⟩
    exact ⟨h, by rw [h4, show t = k by omega]⟩

lemma firstArrival_iR (I : Input V) {i k : ℕ} (hik : i < k) (hk : k ≤ (epochs I).length) :
    firstArrival I (intervalRequests I i k) = epochTime I i := by
  have hne := iR_nonempty I hik hk
  unfold firstArrival; rw [dif_pos hne]
  apply le_antisymm
  · obtain ⟨r, hr, he⟩ := epoch_request I (by omega : i < (epochs I).length)
    rw [← he]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_iR I i k r).2 ⟨hr, i, le_rfl, hik, by omega, he⟩))
  · apply Finset.le_min'
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨-, t, h1, h2, h3, h4⟩ := (mem_iR I i k r).1 hr
    rw [h4]; exact epochTime_le I h1 h3

lemma lastArrival_iR_le (I : Input V) {i k : ℕ} (hik : i < k) (hk : k ≤ (epochs I).length) :
    lastArrival I (intervalRequests I i k) ≤ epochTime I (k-1) := by
  have hne := iR_nonempty I hik hk
  unfold lastArrival; rw [dif_pos hne]
  apply Finset.max'_le
  intro y hy
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨-, t, h1, h2, h3, h4⟩ := (mem_iR I i k r).1 hr
  rw [h4]; exact epochTime_le I (by omega) (by omega)


/-! ## Timer steps (general, reusable) -/

lemma step_none (T : WeightedTree V) (I : Input V) (θ : ℝ) (C : List TimedBatch) (a : ℝ) :
    timerStep T I θ ⟨none, C⟩ a = ⟨some (I.requests.filter (fun r => I.arrival r = a)), C⟩ := by
  unfold timerStep; simp only

lemma step_acc (T : WeightedTree V) (I : Input V) (θ : ℝ) (B : Finset ℕ) (C : List TimedBatch) (a : ℝ)
    (h : a ≤ deadline T I θ B) :
    timerStep T I θ ⟨some B, C⟩ a = ⟨some (B ∪ I.requests.filter (fun r => I.arrival r = a)), C⟩ := by
  unfold timerStep; simp only [if_pos h]

lemma step_rej (T : WeightedTree V) (I : Input V) (θ : ℝ) (B : Finset ℕ) (C : List TimedBatch) (a : ℝ)
    (h : ¬ a ≤ deadline T I θ B) :
    timerStep T I θ ⟨some B, C⟩ a =
      ⟨some (I.requests.filter (fun r => I.arrival r = a)), C ++ [⟨B, deadline T I θ B⟩]⟩ := by
  unfold timerStep; simp only [if_neg h]

/-- finishing map used by `timerBlocks` -/
noncomputable def fin (T : WeightedTree V) (I : Input V) (θ : ℝ) (st : TimerState) : List TimedBatch :=
  match st.active with
  | none => st.completed
  | some B => st.completed ++ [⟨B, deadline T I θ B⟩]

lemma timerBlocks_eq (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    timerBlocks T I θ = fin T I θ ((epochs I).foldl (timerStep T I θ) ⟨none, []⟩) := rfl

/-! ## Deadlines and interval values -/

lemma deadline_iR (T : WeightedTree V) (I : Input V) (θ : ℝ) {i k : ℕ} (hik : i < k)
    (hk : k ≤ (epochs I).length) :
    deadline T I θ (intervalRequests I i k) = epochTime I i + intervalH T I θ i k := by
  unfold deadline intervalH
  rw [firstArrival_iR I hik hk, (offline_correct T (restrictInput I (intervalRequests I i k))).1]
  unfold intervalD intervalC; ring

lemma fm_le (i j : ℕ) (f : ℕ → ℝ) {p : ℕ} (hp : p ∈ Finset.Ico i j) :
    finiteMinimum i j f ≤ f p := by
  unfold finiteMinimum; rw [dif_pos ⟨p, hp⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)

lemma fm_mem (i j : ℕ) (f : ℕ → ℝ) (hij : i < j) :
    ∃ p ∈ Finset.Ico i j, finiteMinimum i j f = f p := by
  have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.2 ⟨le_rfl, hij⟩⟩
  unfold finiteMinimum; rw [dif_pos hne]
  obtain ⟨p, hp, he⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne.image f))
  exact ⟨p, hp, he.symm⟩

lemma C_mono (T : WeightedTree V) (I : Input V) {i j k : ℕ} (hjk : j ≤ k) :
    intervalC T I i j ≤ intervalC T I i k :=
  (coverage_properties T I).2.2.1 _ _ (iR_mono I hjk)

lemma C_nonneg (T : WeightedTree V) (I : Input V) (i j : ℕ) : 0 ≤ intervalC T I i j :=
  (coverage_properties T I).2.1 _

/-- The offset `E(i,j) = D(i,j) - C(i,j)` is nondecreasing in `j` (paper p. 10). -/
lemma E_mono (T : WeightedTree V) (I : Input V) {i j : ℕ} (hij : i < j)
    (hj : j + 1 ≤ (epochs I).length) :
    intervalD T I i j - intervalC T I i j ≤ intervalD T I i (j+1) - intervalC T I i (j+1) := by
  have hrec := (offline_correct T I).2.2.2.2
  have cp := coverage_properties T I
  obtain ⟨p, hp, hpe⟩ := fm_mem i (j+1) (fun p =>
      intervalD T I i p + intervalC T I p (j+1) + epochTime I (j+1-1) - epochTime I p) (by omega)
  rw [← hrec i (j+1) (by omega) hj] at hpe
  simp only [Nat.add_sub_cancel] at hpe
  obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.1 hp
  have hY : intervalRequests I i j ∪ intervalRequests I j (j+1) = intervalRequests I i (j+1) :=
    iR_union I hij.le (by omega)
  rcases (Nat.lt_succ_iff.1 hp2).lt_or_eq with hpj | hpj
  · -- p < j
    have h1 : intervalD T I i j ≤ intervalD T I i p + intervalC T I p j + epochTime I (j-1) - epochTime I p := by
      rw [hrec i j hij (by omega)]
      exact fm_le i j _ (Finset.mem_Ico.2 ⟨hp1, hpj⟩)
    have h2 := cp.2.2.2.2.2.2 (intervalRequests I p j) (intervalRequests I i j)
      (intervalRequests I j (j+1)) (by
        intro r hr; rw [mem_iR] at hr ⊢
        obtain ⟨h, t, t1, t2, t3, t4⟩ := hr; exact ⟨h, t, by omega, t2, t3, t4⟩)
    rw [hY, iR_union I hpj.le (by omega)] at h2
    have h3 : epochTime I (j-1) ≤ epochTime I j := epochTime_le I (by omega) (by omega)
    unfold intervalC at *
    linarith
  · -- p = j
    subst hpj
    have h2 := cp.2.2.2.1 (intervalRequests I i p) (intervalRequests I p (p+1))
    rw [hY] at h2
    unfold intervalC at *
    linarith

lemma h_mono (T : WeightedTree V) (I : Input V) {θ : ℝ} (hθ : 0 ≤ θ) {i j : ℕ} (hij : i < j)
    (hj : j + 1 ≤ (epochs I).length) :
    intervalH T I θ i j ≤ intervalH T I θ i (j+1) := by
  have h1 := E_mono T I hij hj
  have h2 := C_mono T I (i := i) (Nat.le_succ j)
  unfold intervalH
  nlinarith

lemma h_first_nonneg (T : WeightedTree V) (I : Input V) {θ : ℝ} (hθ : 0 ≤ θ) {i : ℕ}
    (hi : i + 1 ≤ (epochs I).length) : 0 ≤ intervalH T I θ i (i+1) := by
  have h1 := (interval_bounds T I i (i+1) (by omega) hi).1
  have h2 := C_nonneg T I i (i+1)
  unfold intervalH
  nlinarith

/-- Deadline of a connected block is no earlier than its last epoch. -/
lemma deadline_ge_last (T : WeightedTree V) (I : Input V) {θ : ℝ} (hθ : 0 ≤ θ) {i k : ℕ}
    (hik : i < k) (hk : k ≤ (epochs I).length) (hc : Connected T I θ i k) :
    epochTime I (k-1) ≤ epochTime I i + intervalH T I θ i k := by
  -- h(i, m) ≥ h(i, i+1) ≥ 0 and h(i,m) ≤ h(i,k) for i < m ≤ k
  have hmono : ∀ m, i < m → m ≤ k → intervalH T I θ i m ≤ intervalH T I θ i k := by
    intro m hm hmk
    induction k, hmk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hmk ih =>
      exact (ih (by omega) (by omega) (fun r hr => hc r (by
        simp only [Finset.mem_Ioo] at hr ⊢; omega))).trans (h_mono T I hθ (by omega) hk)
  rcases (Nat.lt_iff_add_one_le.1 hik).lt_or_eq with h | h
  · have := hc (k-1) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
    have h2 := hmono (k-1) (by omega) (by omega)
    linarith
  · subst h
    have := h_first_nonneg T I hθ hk
    simp only [Nat.add_sub_cancel]
    linarith

/-! ## Greedy partition structure -/

lemma tw_range (p : ℕ → Bool) (m : ℕ) :
    ((List.range m).takeWhile p).length ≤ m ∧
    (∀ q < ((List.range m).takeWhile p).length, p q = true) ∧
    (((List.range m).takeWhile p).length < m → p ((List.range m).takeWhile p).length = false) := by
  rw [List.takeWhile_eq_take_findIdx_not, List.length_take]
  have hle : (List.range m).findIdx (fun a => !p a) ≤ (List.range m).length := List.findIdx_le_length
  rw [Nat.min_eq_left hle]
  simp only [List.length_range] at hle
  refine ⟨hle, fun q hq => ?_, fun hL => ?_⟩
  · have := List.not_of_lt_findIdx hq
    simp only [List.getElem_range, Bool.not_eq_false'] at this
    simpa using this
  · have := List.findIdx_getElem (xs := List.range m) (p := fun a => !p a) (w := by simpa using hL)
    simp only [List.getElem_range] at this
    simpa using this

lemma connected_mono (T : WeightedTree V) (I : Input V) (θ : ℝ) {i k k' : ℕ} (h : k' ≤ k)
    (hc : Connected T I θ i k) : Connected T I θ i k' := by
  intro r hr; exact hc r (by simp only [Finset.mem_Ioo] at hr ⊢; omega)

lemma greedy_cons (T : WeightedTree V) (I : Input V) (θ : ℝ) (j fuel i : ℕ) (hij : i < j) :
    ∃ k, greedyFrom T I θ j (fuel+1) i = (i,k) :: greedyFrom T I θ j fuel k ∧ i < k ∧ k ≤ j ∧
      Connected T I θ i k ∧ (k < j → ¬ Connected T I θ i (k+1)) := by
  classical
  simp only [greedyFrom, if_pos hij]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨h1, h2, h3⟩ := tw_range (fun q => decide (Connected T I θ i (i+q+1))) (j-i)
  set L := ((List.range (j-i)).takeWhile (fun q => decide (Connected T I θ i (i+q+1)))).length
  have hL : 0 < L := by
    by_contra h0
    have h0' : L = 0 := by omega
    have := h3 (by omega)
    rw [h0'] at this
    simp only [decide_eq_false_iff_not] at this
    exact this (fun r hr => by simp only [Finset.mem_Ioo] at hr; omega)
  refine ⟨by omega, by omega, ?_, fun hk => ?_⟩
  · have := h2 (L-1) (by omega)
    simp only [decide_eq_true_eq] at this
    rwa [show i + (L-1) + 1 = i + L by omega] at this
  · have := h3 (by omega)
    simp only [decide_eq_false_iff_not] at this
    rwa [show i + L + 1 = i + L + 1 from rfl] at this

lemma greedy_nil (T : WeightedTree V) (I : Input V) (θ : ℝ) (j fuel : ℕ) :
    greedyFrom T I θ j fuel j = [] := by
  cases fuel <;> simp [greedyFrom]

/-- At a rejection boundary `k` of a block starting at `i`, the strict cut holds. -/
lemma cut_of_not_connected (T : WeightedTree V) (I : Input V) (θ : ℝ) {i k : ℕ}
    (hc : Connected T I θ i k) (hn : ¬ Connected T I θ i (k+1)) (hik : i < k) :
    epochTime I i + intervalH T I θ i k < epochTime I k := by
  by_contra hcon
  apply hn
  intro r hr
  simp only [Finset.mem_Ioo] at hr
  rcases (Nat.lt_succ_iff.1 hr.2).lt_or_eq with h | h
  · exact hc r (Finset.mem_Ioo.2 ⟨hr.1, h⟩)
  · subst h; linarith

/-! ## Timer fold = greedy partition -/

/-- the timed batch of the epoch block `[b.1, b.2)` -/
noncomputable def blk (T : WeightedTree V) (I : Input V) (θ : ℝ) (b : EpochBlock) : TimedBatch :=
  ⟨intervalRequests I b.1 b.2, epochTime I b.1 + intervalH T I θ b.1 b.2⟩

lemma drop_cons (I : Input V) {k : ℕ} (hk : k < (epochs I).length) :
    (epochs I).drop k = epochTime I k :: (epochs I).drop (k+1) := by
  rw [List.drop_eq_getElem_cons hk, epochTime_eq I k hk]

lemma fold_within (T : WeightedTree V) (I : Input V) (θ : ℝ) (C : List TimedBatch) {i K : ℕ}
    (hK : K ≤ (epochs I).length) (hc : Connected T I θ i K) :
    ∀ k, i < k → k ≤ K →
      ((epochs I).drop (i+1)).foldl (timerStep T I θ) ⟨some (intervalRequests I i (i+1)), C⟩ =
      ((epochs I).drop k).foldl (timerStep T I θ) ⟨some (intervalRequests I i k), C⟩ := by
  intro k hik hkK
  induction k, (Nat.succ_le_of_lt hik : i + 1 ≤ k) using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih (by omega) (by omega), drop_cons I (by omega : k < (epochs I).length), List.foldl_cons]
    have hacc : epochTime I k ≤ deadline T I θ (intervalRequests I i k) := by
      rw [deadline_iR T I θ (by omega) (by omega)]
      have := hc k (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
      linarith
    rw [step_acc T I θ _ C _ hacc, iR_single I (by omega), iR_union I (by omega) (by omega)]

lemma fold_main (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    ∀ d i, (epochs I).length - i = d → i < (epochs I).length → ∀ fuel C,
      (epochs I).length - i ≤ fuel →
      fin T I θ (((epochs I).drop (i+1)).foldl (timerStep T I θ)
          ⟨some (intervalRequests I i (i+1)), C⟩) =
        C ++ (greedyFrom T I θ (epochs I).length fuel i).map (blk T I θ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i hd hi fuel C hfuel
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨k, hg, hik, hkn, hc, hnc⟩ := greedy_cons T I θ (epochs I).length f i hi
  rw [hg, fold_within T I θ C hkn hc k hik le_rfl, List.map_cons]
  rcases hkn.lt_or_eq with hk | hk
  · rw [drop_cons I hk, List.foldl_cons]
    have hrej : ¬ epochTime I k ≤ deadline T I θ (intervalRequests I i k) := by
      rw [deadline_iR T I θ hik hk.le]
      have := cut_of_not_connected T I θ hc (hnc hk) hik
      linarith
    rw [step_rej T I θ _ C _ hrej, iR_single I hk]
    rw [ih ((epochs I).length - k) (by omega) k rfl hk f _ (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, blk,
      deadline_iR T I θ hik hk.le]
  · subst hk
    rw [List.drop_length, List.foldl_nil, greedy_nil, List.map_nil]
    simp only [fin, blk, deadline_iR T I θ hik le_rfl]

theorem timerBlocks_greedy (T : WeightedTree V) (I : Input V) (θ : ℝ) :
    timerBlocks T I θ = (greedyPartition T I θ).map (blk T I θ) := by
  rw [timerBlocks_eq]
  unfold greedyPartition
  rcases Nat.eq_zero_or_pos (epochs I).length with h0 | hpos
  · have hE : epochs I = [] := List.eq_nil_of_length_eq_zero h0
    rw [hE]; simp [fin, greedyFrom]
  · have hE : epochs I = epochTime I 0 :: (epochs I).drop (0+1) := by
      simpa using drop_cons I hpos
    conv_lhs => rw [hE, List.foldl_cons, step_none, iR_single I hpos]
    have := fold_main T I θ _ 0 rfl hpos (epochs I).length [] (by omega)
    simpa using this

/-! ## Trace of the timer services -/

lemma mem_footprint (T : WeightedTree V) (I : Input V) (A : Finset ℕ) (v : V) :
    v ∈ footprint T I A ↔ v = T.root ∨
      ∃ r ∈ A, HarelTarjan.Compressed.IsAncestor T.toRootedTree v (I.location r) := by
  classical
  unfold footprint
  simp

lemma loc_mem_footprint (T : WeightedTree V) (I : Input V) {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    I.location r ∈ footprint T I A :=
  (mem_footprint T I A _).2 (Or.inr ⟨r, hr, 0, rfl⟩)

lemma footprint_rooted (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    RootedService T.toRootedTree (footprint T I A) := by
  refine ⟨(mem_footprint T I A _).2 (Or.inl rfl), fun v hv => ?_⟩
  rcases (mem_footprint T I A v).1 hv with h | ⟨r, hr, m, hm⟩
  · subst h; rw [T.parent_root]; exact (mem_footprint T I A _).2 (Or.inl rfl)
  · refine (mem_footprint T I A _).2 (Or.inr ⟨r, hr, m+1, ?_⟩)
    rw [Function.iterate_succ_apply', hm]

lemma cleared_block (T : WeightedTree V) (I : Input V) {θ : ℝ} (hθ : 0 ≤ θ) {i k : ℕ}
    (hik : i < k) (hk : k ≤ (epochs I).length) (hc : Connected T I θ i k)
    (hcut : k < (epochs I).length → epochTime I i + intervalH T I θ i k < epochTime I k) :
    cleared I (intervalRequests I i (epochs I).length)
      (epochTime I i + intervalH T I θ i k, footprint T I (intervalRequests I i k)) =
      intervalRequests I i k := by
  classical
  have hlast := deadline_ge_last T I hθ hik hk hc
  ext r
  unfold cleared
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, harr, -⟩
    obtain ⟨hreq, t, t1, t2, t3, t4⟩ := (mem_iR I _ _ r).1 hr
    refine (mem_iR I _ _ r).2 ⟨hreq, t, t1, ?_, t3, t4⟩
    by_contra hkt
    have hkn : k < (epochs I).length := by omega
    have := hcut hkn
    have := epochTime_le I (not_lt.1 hkt) t3
    rw [t4] at harr
    linarith
  · intro hr
    refine ⟨iR_mono I hk hr, ?_, loc_mem_footprint T I hr⟩
    obtain ⟨-, t, t1, t2, t3, t4⟩ := (mem_iR I _ _ r).1 hr
    rw [t4]
    exact (epochTime_le I (by omega) (by omega)).trans hlast

noncomputable def svc (T : WeightedTree V) (I : Input V) (θ : ℝ) (b : EpochBlock) : Service V :=
  ((blk T I θ b).time, footprint T I (blk T I θ b).batch)

noncomputable def ent (T : WeightedTree V) (I : Input V) (θ : ℝ) (b : EpochBlock) :
    Service V × Finset ℕ × ℝ :=
  (svc T I θ b, intervalRequests I b.1 b.2, intervalD T I b.1 b.2 + θ * intervalC T I b.1 b.2)

lemma trace_main (T : WeightedTree V) (I : Input V) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ d i, (epochs I).length - i = d → i ≤ (epochs I).length → ∀ fuel,
      (epochs I).length - i ≤ fuel →
      let G := greedyFrom T I θ (epochs I).length fuel i
      let S := G.map (svc T I θ)
      remainingAfter I (intervalRequests I i (epochs I).length) S = ∅ ∧
      traceFrom T I (intervalRequests I i (epochs I).length) S = G.map (ent T I θ) ∧
      S.Pairwise (fun s t => s.1 ≤ t.1) ∧ (∀ s ∈ S, epochTime I i ≤ s.1) ∧
      (∀ b ∈ G, i ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ (epochs I).length ∧ Connected T I θ b.1 b.2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i hd hi fuel hfuel
  rcases hi.lt_or_eq with hi | hi
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨k, hg, hik, hkn, hc, hnc⟩ := greedy_cons T I θ (epochs I).length f i hi
    have hcut : k < (epochs I).length → epochTime I i + intervalH T I θ i k < epochTime I k :=
      fun hk => cut_of_not_connected T I θ hc (hnc hk) hik
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih ((epochs I).length - k) (by omega) k rfl hkn f (by omega)
    simp only at ih1 ih2 ih3 ih4 ih5 ⊢
    rw [hg]
    simp only [List.map_cons]
    have hcl : cleared I (intervalRequests I i (epochs I).length) (svc T I θ (i, k)) =
        intervalRequests I i k := cleared_block T I hθ hik hkn hc hcut
    have hsd : intervalRequests I i (epochs I).length \ intervalRequests I i k =
        intervalRequests I k (epochs I).length := iR_sdiff I hik.le hkn
    have hlast := deadline_ge_last T I hθ hik hkn hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [remainingAfter, hcl, hsd]; exact ih1
    · simp only [traceFrom, hcl, hsd, ih2]
      congr 1
      simp only [ent, Prod.mk.injEq, true_and]
      unfold serviceCharge
      rw [if_neg (Finset.nonempty_iff_ne_empty.1 (iR_nonempty I hik hkn))]
      simp only [svc, blk, firstArrival_iR I hik hkn]
      unfold intervalH intervalC kappa
      ring
    · refine List.Pairwise.cons (fun t ht => ?_) ih3
      have h1 := ih4 t ht
      rcases hkn.lt_or_eq with hk | hk
      · have := hcut hk
        simp only [svc, blk]; linarith
      · subst hk
        rw [greedy_nil] at ht; simp at ht
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp only [svc, blk]
        have := epochTime_le I (by omega : i ≤ k - 1) (by omega)
        linarith
      · have h1 := ih4 t ht
        have := epochTime_le I hik.le (by
          rcases hkn.lt_or_eq with hk | hk
          · exact hk
          · subst hk; rw [greedy_nil] at ht; simp at ht)
        linarith
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨le_rfl, hik, hkn, hc⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih5 b hb
        exact ⟨by omega, h2, h3, h4⟩
  · subst hi
    simp only [greedy_nil, List.map_nil]
    have : intervalRequests I (epochs I).length (epochs I).length = ∅ := by
      ext r; simp only [mem_iR, Finset.notMem_empty, iff_false]; omega
    simp [remainingAfter, traceFrom, this]

end RC_BB

open RC_BB in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) :
    let J := positiveInput T I
    let P := timerBlocks T J θ
    Feasible T J (timerServices T J θ) ∧
    (∀ k : ℕ, k < P.length →
      ∃ b : TimedBatch, P[k]? = some b ∧ lastArrival J b.batch ≤ b.time ∧
        ∃ e : Service V × Finset ℕ × ℝ,
          (trace T J (timerServices T J θ))[k]? = some e ∧
          e.2.1 = b.batch ∧ e.2.2 =
            optimumReal T (restrictInput J b.batch) + θ * kappa T J b.batch) ∧
    P = (greedyPartition T J θ).map (fun b =>
      ⟨intervalRequests J b.1 b.2, epochTime J b.1 + intervalH T J θ b.1 b.2⟩) ∧
    WeaklyGreedy T J θ 0 (epochs J).length (greedyPartition T J θ) ∧
    StrictCuts T J θ (greedyPartition T J θ) := by
  intro J P
  have hP : P = (greedyPartition T J θ).map (blk T J θ) := timerBlocks_greedy T J θ
  have hS : timerServices T J θ = (greedyPartition T J θ).map (svc T J θ) := by
    unfold timerServices; rw [show timerBlocks T J θ = P from rfl, hP, List.map_map]; rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := trace_main T J hθ0 _ 0 rfl (Nat.zero_le _) (epochs J).length
    (by omega)
  simp only [iR_full] at h1 h2 h3 h4 h5
  have htr : trace T J (timerServices T J θ) = (greedyPartition T J θ).map (ent T J θ) := by
    unfold trace; rw [hS]; exact h2
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hP, rc_greedy_props T J θ⟩
  · rw [hS]; exact h3
  · rw [hS]; intro s hs
    refine ⟨(epochTime_nonneg J 0).trans (h4 s hs), ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
    exact footprint_rooted T J _
  · rw [hS]; exact h1
  · intro k hk
    have hk' : k < (greedyPartition T J θ).length := by rw [hP, List.length_map] at hk; exact hk
    set b := (greedyPartition T J θ)[k] with hb
    obtain ⟨hb1, hb2, hb3, hb4⟩ := h5 b (List.getElem_mem hk')
    refine ⟨blk T J θ b, by rw [hP, List.getElem?_map, List.getElem?_eq_getElem hk']; rfl, ?_,
      ent T J θ b, by rw [htr, List.getElem?_map, List.getElem?_eq_getElem hk']; rfl, rfl, rfl⟩
    exact (lastArrival_iR_le J hb2 hb3).trans (deadline_ge_last T J hθ0 hb2 hb3 hb4)
