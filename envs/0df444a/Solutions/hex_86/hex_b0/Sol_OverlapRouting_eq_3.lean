-- Prove2me | solution 1 for OverlapRouting.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:03:21.032305+00:00
-- url     : https://prove2.me/submissions/45b22c6b-704a-4481-9f79-cf319f3d9620

import Mathlib
import Definitions.hex_90.hex_83.Def_OverlapRouting_costAO

namespace OverlapRouting.E3

open OverlapRouting

lemma go_spec {α : Type*} (n : ℕ) (hn : 1 ≤ n) :
    ∀ (xs : List α) (acc₁ : Array α) (acc₂ : Array (List α)), 1 ≤ acc₁.size → acc₁.size ≤ n →
      ∃ R : List (List α), List.toChunks.go n xs acc₁ acc₂ = acc₂.toList ++ R ∧
        R.length = (acc₁.size + xs.length + n - 1) / n ∧ ∀ t ∈ R, t ≠ [] ∧ t.length ≤ n := by
  intro xs
  induction xs with
  | nil =>
    intro acc₁ acc₂ h1 h2
    refine ⟨[acc₁.toList], ?_, ?_, ?_⟩
    · simp [List.toChunks.go]
    · simp only [List.length_singleton, List.length_nil, add_zero]
      symm; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      refine ⟨?_, by rw [Array.length_toList]; exact h2⟩
      intro h
      have : acc₁.toList.length = 0 := by rw [h]; rfl
      rw [Array.length_toList] at this; omega
  | cons x xs ih =>
    intro acc₁ acc₂ h1 h2
    by_cases ha : acc₁.size = n
    · obtain ⟨R, hR, hl, ht⟩ := ih ((Array.mkEmpty n).push x) (acc₂.push acc₁.toList)
        (by simp) (by simp; omega)
      refine ⟨acc₁.toList :: R, ?_, ?_, ?_⟩
      · rw [List.toChunks.go]; simp only [ha, beq_self_eq_true, if_true]
        rw [hR]; simp
      · have hs : ((Array.mkEmpty n).push x : Array α).size = 1 := rfl
        rw [hs] at hl
        simp only [List.length_cons, hl]
        rw [ha]
        have : n + (xs.length + 1) + n - 1 = (0 + 1 + xs.length + n - 1) + 1 * n := by omega
        rw [this, Nat.add_mul_div_right _ _ (by omega)]
      · intro t htm
        rcases List.mem_cons.1 htm with rfl | htm
        · refine ⟨?_, by rw [Array.length_toList]; exact h2⟩
          intro h
          have : acc₁.toList.length = 0 := by rw [h]; rfl
          rw [Array.length_toList] at this; omega
        · exact ht t htm
    · obtain ⟨R, hR, hl, ht⟩ := ih (acc₁.push x) acc₂ (by simp) (by simp; omega)
      refine ⟨R, ?_, ?_, ht⟩
      · rw [List.toChunks.go]; simp [ha, hR]
      · rw [hl, Array.size_push]; congr 1; simp only [List.length_cons]; omega

lemma toChunks_spec {α : Type*} (n : ℕ) (hn : 1 ≤ n) (l : List α) :
    (l.toChunks n).length = (l.length + n - 1) / n ∧
      ∀ t ∈ l.toChunks n, t ≠ [] ∧ t.length ≤ n := by
  rcases l with _ | ⟨x, xs⟩
  · simp only [List.toChunks, List.length_nil, List.not_mem_nil, false_imp_iff, implies_true,
      and_true, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨R, hR, hl, ht⟩ := go_spec (m + 1) hn xs #[x] #[] (by simp) (by simp)
    have e : (x :: xs).toChunks (m + 1) = List.toChunks.go (m + 1) xs #[x] #[] := rfl
    rw [e, hR]
    simp only [List.nil_append]
    refine ⟨?_, ht⟩
    rw [hl]; simp; ring_nf


lemma count_flat (n : ℕ) (f : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (((List.range n).flatMap fun i => List.replicate (f i) i).filter
      (fun i => decide (p i))).length = ∑ i ∈ (Finset.range n).filter p, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p n
    · rw [if_pos hp, Finset.sum_insert (by simp)]
      simp [hp, add_comm]
    · rw [if_neg hp]
      simp [hp]

lemma length_flat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).flatMap fun i => List.replicate (f i) i).length = ∑ i ∈ Finset.range n, f i := by
  have := count_flat n f (fun _ => True)
  simpa using this

lemma telescope (dem : ℕ → ℕ) (u a : ℕ) :
    ∀ b, a ≤ b → ∑ i ∈ Finset.Ico a b, min (dem i) (u - ∑ k ∈ Finset.Ico a i, dem k) =
      min u (∑ i ∈ Finset.Ico a b, dem i) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab, ih]
    omega

lemma mem_route_succ (N' k i : ℕ) :
    i ∈ primaryRoute N' (k + 1) ↔ k * N' ≤ i ∧ i < (k + 1) * N' := by
  simp [primaryRoute, Finset.mem_Ico]

lemma not_mem_succ_of_mem (N' j i : ℕ) (h : i ∈ primaryRoute N' j) :
    i ∉ primaryRoute N' (j + 1) := by
  rw [mem_route_succ]
  simp only [primaryRoute, Finset.mem_Ico] at h
  omega

lemma ov_le (N' Q M : ℕ) (dem : ℕ → ℕ) (k i : ℕ) : overlapAmount N' Q M dem k i ≤ dem i := by
  unfold overlapAmount; split_ifs
  · exact min_le_left _ _
  · exact Nat.zero_le _

lemma ue_le (N' Q M : ℕ) (dem : ℕ → ℕ) (k : ℕ) :
    usedExcess N' Q M dem k ≤ groupDemand N' dem (k + 1) := by
  unfold usedExcess; split_ifs
  · exact min_le_right _ _
  · exact Nat.zero_le _

lemma ue_le_excess (N' Q M : ℕ) (dem : ℕ → ℕ) (k : ℕ) :
    usedExcess N' Q M dem k ≤ excess N' Q dem k := by
  unfold usedExcess; split_ifs
  · exact min_le_left _ _
  · exact Nat.zero_le _

lemma sum_ov (N' Q M : ℕ) (dem : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ primaryRoute N' (k + 1), overlapAmount N' Q M dem k i = usedExcess N' Q M dem k := by
  rw [Finset.sum_congr rfl (fun i hi => by rw [overlapAmount, if_pos hi])]
  have hP : primaryRoute N' (k + 1) = Finset.Ico (k * N') ((k + 1) * N') := by
    simp [primaryRoute]
  have hg : groupDemand N' dem (k + 1) = ∑ i ∈ Finset.Ico (k * N') ((k + 1) * N'), dem i := by
    rw [groupDemand, hP]
  rw [hP, telescope dem _ _ _ (Nat.mul_le_mul_right _ (Nat.le_succ k)), ← hg]
  exact min_eq_left (ue_le N' Q M dem k)

lemma ov_zero (N' Q M : ℕ) (dem : ℕ → ℕ) (k i : ℕ) (h : usedExcess N' Q M dem k = 0) :
    overlapAmount N' Q M dem k i = 0 := by
  unfold overlapAmount; split_ifs <;> simp [h]

lemma ov_out (N' Q M : ℕ) (dem : ℕ → ℕ) (k i : ℕ) (h : i ∉ primaryRoute N' (k + 1)) :
    overlapAmount N' Q M dem k i = 0 := by
  unfold overlapAmount; rw [if_neg h]

lemma mem_route_iff (N' k i : ℕ) (hN : 1 ≤ N') : i ∈ primaryRoute N' k ↔ k = i / N' + 1 := by
  simp only [primaryRoute, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
      rcases k with _ | k
      · simp at h2
      · simp⟩
    simp only [add_tsub_cancel_right] at h1
    rw [Nat.div_eq_of_lt_le h1 h2]
  · rintro rfl
    simp only [add_tsub_cancel_right]
    exact ⟨Nat.div_mul_le_self i N', by
      have := Nat.lt_mul_div_succ i (show 0 < N' by omega); rw [mul_comm]; exact this⟩

theorem main (N' Q M : ℕ) (hQ : 1 ≤ Q) (dem : ℕ → ℕ) (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
    (vehicleTrips N' Q M dem j).length = trips N' Q dem j ∧
    (∀ t ∈ vehicleTrips N' Q M dem j, t ≠ [] ∧ t.length ≤ Q) ∧
    ((unitLabels N' Q M dem j).filter (fun i => i ∈ primaryRoute N' j)).length =
      workload N' Q dem j ∧
    ((unitLabels N' Q M dem j).filter (fun i => i ∈ primaryRoute N' (j + 1))).length =
      usedExcess N' Q M dem j ∧
    workload N' Q dem j + usedExcess N' Q M dem j ≤ Q * trips N' Q dem j ∧
    (∀ i < N' * M, ∑ k ∈ Finset.Icc 1 M, served N' Q M dem k i = dem i) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  -- count on the primary route
  have hA : ((unitLabels N' Q M dem (j' + 1)).filter (fun i => i ∈ primaryRoute N' (j' + 1))).length =
      workload N' Q dem (j' + 1) := by
    rw [unitLabels, count_flat]
    have hF : (Finset.range (N' * M)).filter (fun i => i ∈ primaryRoute N' (j' + 1)) =
        primaryRoute N' (j' + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hi
      rw [mem_route_succ] at hi
      have := Nat.mul_le_mul_right N' hjM
      rw [mul_comm N' M]; omega
    rw [hF, Finset.sum_congr rfl (fun i hi => by rw [served, if_pos hi]),
      Finset.sum_tsub_distrib _ (fun i _ => ov_le N' Q M dem _ i)]
    simp only [add_tsub_cancel_right]
    rw [sum_ov, workload]
    simp only [add_tsub_cancel_right]
    unfold usedExcess
    rw [if_pos (by omega), groupDemand]
    omega
  -- count on the next route
  have hB : ((unitLabels N' Q M dem (j' + 1)).filter
      (fun i => i ∈ primaryRoute N' (j' + 1 + 1))).length = usedExcess N' Q M dem (j' + 1) := by
    rw [unitLabels, count_flat, ← sum_ov N' Q M dem (j' + 1)]
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [served, if_neg (fun h => not_mem_succ_of_mem N' _ i h (Finset.mem_filter.1 hi).2)])]
    apply Finset.sum_subset
    · intro i hi; exact (Finset.mem_filter.1 hi).2
    · intro i hi hn
      apply ov_zero
      have hjm : ¬ j' + 1 < M := by
        intro hlt
        apply hn
        refine Finset.mem_filter.2 ⟨?_, hi⟩
        rw [mem_route_succ] at hi
        have := Nat.mul_le_mul_right N' (show j' + 1 + 1 ≤ M by omega)
        rw [Finset.mem_range, mul_comm N' M]; omega
      unfold usedExcess; rw [if_neg hjm]
  -- total length of the unit list
  have hL : (unitLabels N' Q M dem (j' + 1)).length =
      workload N' Q dem (j' + 1) + usedExcess N' Q M dem (j' + 1) := by
    rw [← hA, ← hB, unitLabels, count_flat, count_flat, length_flat, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (N' * M)) (fun i => i ∈ primaryRoute N' (j' + 1))]
    congr 1
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, fun h => not_mem_succ_of_mem N' _ i h hi.2⟩
    · intro i hi hn
      simp only [Finset.mem_filter, not_and] at hi hn
      rw [served, if_neg hi.2]
      exact ov_out N' Q M dem _ i (hn hi.1)
  -- trip count arithmetic
  set w := workload N' Q dem (j' + 1) with hw
  set e := usedExcess N' Q M dem (j' + 1) with he
  have hex : excess N' Q dem (j' + 1) = Q * ((w + Q - 1) / Q) - w := by
    rw [excess, Nat.ceilDiv_eq_add_pred_div, hw, workload]
    simp only [add_tsub_cancel_right]
  have htr : trips N' Q dem (j' + 1) = (w + Q - 1) / Q := by
    rw [trips, Nat.ceilDiv_eq_add_pred_div]
  have hee : e ≤ Q * ((w + Q - 1) / Q) - w := hex ▸ ue_le_excess N' Q M dem (j' + 1)
  set r := (w + Q - 1) / Q with hr
  have h1 : r * Q ≤ w + Q - 1 := Nat.div_mul_le_self _ _
  have h2 : w + Q - 1 < Q * (r + 1) := Nat.lt_mul_div_succ _ (by omega)
  rw [mul_add, mul_one] at h2
  rw [mul_comm] at h1
  have hlen : (vehicleTrips N' Q M dem (j' + 1)).length = r := by
    rw [vehicleTrips, (toChunks_spec Q hQ _).1, hL]
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [add_mul, one_mul, mul_comm]; omega)
  refine ⟨by rw [hlen, htr], (toChunks_spec Q hQ _).2, hA, hB, by rw [htr]; omega, ?_⟩
  -- every customer is fully served
  intro i hi
  have hN : 1 ≤ N' := by
    rcases N' with _ | N'
    · simp at hi
    · omega
  have hqM : i / N' + 1 ≤ M := Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul hi)
  have hmem : ∀ k, i ∈ primaryRoute N' k ↔ k = i / N' + 1 := fun k => mem_route_iff N' k i hN
  generalize i / N' = q at hqM hmem
  have hs : ∀ k ∈ Finset.Icc 1 M, served N' Q M dem k i =
      (if k = q + 1 then dem i - overlapAmount N' Q M dem q i else 0) +
        (if k = q then overlapAmount N' Q M dem k i else 0) := by
    intro k _
    by_cases hk : k = q + 1
    · subst hk
      rw [served, if_pos ((hmem _).2 rfl), if_pos rfl, if_neg (show ¬ (q + 1 = q) by omega)]
      simp
    · rw [served, if_neg (fun h => hk ((hmem _).1 h)), if_neg hk, zero_add]
      by_cases hk' : k = q
      · rw [if_pos hk']
      · rw [if_neg hk']
        exact ov_out N' Q M dem k i (fun h => hk' (show k = q by
          have := (hmem _).1 h; omega))
  rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos
    (Finset.mem_Icc.2 ⟨show 1 ≤ q + 1 by omega, hqM⟩)]
  rw [Finset.sum_congr rfl (fun k _ => show (if k = q then overlapAmount N' Q M dem k i else 0) =
      (if k = q then overlapAmount N' Q M dem q i else 0) by split_ifs with h <;> simp [h]),
    Finset.sum_ite_eq']
  have hov := ov_le N' Q M dem q i
  split_ifs with hm
  · omega
  · have : q = 0 := by simp only [Finset.mem_Icc] at hm; omega
    rw [this, ov_zero]
    · simp
    · unfold usedExcess; split_ifs <;> simp [excess]

end OverlapRouting.E3

theorem solution (N' Q M : ℕ) (hQ : 1 ≤ Q) (dem : ℕ → ℕ) (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
    (OverlapRouting.vehicleTrips N' Q M dem j).length = OverlapRouting.trips N' Q dem j ∧
    (∀ t ∈ OverlapRouting.vehicleTrips N' Q M dem j, t ≠ [] ∧ t.length ≤ Q) ∧
    ((OverlapRouting.unitLabels N' Q M dem j).filter
        (fun i => i ∈ OverlapRouting.primaryRoute N' j)).length =
      OverlapRouting.workload N' Q dem j ∧
    ((OverlapRouting.unitLabels N' Q M dem j).filter
        (fun i => i ∈ OverlapRouting.primaryRoute N' (j + 1))).length =
      OverlapRouting.usedExcess N' Q M dem j ∧
    OverlapRouting.workload N' Q dem j + OverlapRouting.usedExcess N' Q M dem j ≤
      Q * OverlapRouting.trips N' Q dem j ∧
    (∀ i < N' * M, ∑ k ∈ Finset.Icc 1 M, OverlapRouting.served N' Q M dem k i = dem i) :=
  OverlapRouting.E3.main N' Q M hQ dem j hj hjM
