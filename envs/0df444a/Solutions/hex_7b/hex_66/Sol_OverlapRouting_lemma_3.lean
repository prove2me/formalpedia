-- Prove2me | solution 1 for OverlapRouting.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-02T13:35:26.657332+00:00
-- url     : https://prove2.me/submissions/acc8613d-99e3-4682-af57-58d6674568ad

import Definitions.hex_0b.hex_97.Def_OverlapRouting_ZAO


namespace OverlapRouting
namespace LemmaThree

variable {n Q M : ℕ} {dem : ℕ → ℕ}

theorem primary_iff {j i : ℕ} :
    i ∈ primaryRoute n j ↔ (j - 1) * n ≤ i ∧ i < j * n :=
  Finset.mem_Ico

theorem primary_subset_range {j : ℕ} (hj : j ≤ M) :
    primaryRoute n j ⊆ Finset.range (n * M) := by
  intro i hi
  exact Finset.mem_range.mpr
    (by simpa [Nat.mul_comm n M] using (primary_iff.mp hi).2.trans_le (Nat.mul_le_mul_right n hj))

def demandPrefix (dem : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a b, dem i

theorem demandPrefix_mono (dem : ℕ → ℕ) (a : ℕ) : Monotone (demandPrefix dem a) := by
  intro b c hbc
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨hai, hib.trans_le hbc⟩
  · intro i _ _
    exact Nat.zero_le _

theorem demandPrefix_succ (dem : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    demandPrefix dem a (b + 1) = demandPrefix dem a b + dem b :=
  Finset.sum_Ico_succ_top hab dem

private theorem sum_prefix_deliveries (dem : ℕ → ℕ) (a b c : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, min (dem i) (c - demandPrefix dem a i)) =
      min c (demandPrefix dem a b) := by
  induction b, hab using Nat.le_induction with
  | base => simp [demandPrefix]
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, ih, demandPrefix_succ dem hb]
    omega

theorem overlap_le_demand (j i : ℕ) : overlapAmount n Q M dem j i ≤ dem i := by
  unfold overlapAmount
  split
  · exact min_le_left ..
  · exact Nat.zero_le _

theorem overlap_supported {j i : ℕ} (h : 0 < overlapAmount n Q M dem j i) :
    i ∈ primaryRoute n (j + 1) := by
  by_contra hi
  simp [overlapAmount, hi] at h

theorem used_le_excess (j : ℕ) : usedExcess n Q M dem j ≤ excess n Q dem j := by
  unfold usedExcess
  split
  · exact min_le_left ..
  · exact Nat.zero_le _

theorem used_le_group (j : ℕ) : usedExcess n Q M dem j ≤ groupDemand n dem (j + 1) := by
  unfold usedExcess
  split
  · exact min_le_right ..
  · exact Nat.zero_le _

theorem sum_overlap (j : ℕ) :
    ∑ i ∈ primaryRoute n (j + 1), overlapAmount n Q M dem j i = usedExcess n Q M dem j := by
  have hmul : j * n ≤ (j + 1) * n := Nat.mul_le_mul_right n (by omega)
  have hgroup : groupDemand n dem (j + 1) = demandPrefix dem (j * n) ((j + 1) * n) := by
    simp [groupDemand, primaryRoute, demandPrefix]
  calc
    ∑ i ∈ primaryRoute n (j + 1), overlapAmount n Q M dem j i =
      ∑ i ∈ Finset.Ico (j * n) ((j + 1) * n),
        min (dem i) (usedExcess n Q M dem j - demandPrefix dem (j * n) i) := by
          simp only [primaryRoute, Nat.add_sub_cancel]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ∈ primaryRoute n (j + 1) := by simpa [primaryRoute] using hi
          simp [overlapAmount, hi', demandPrefix]
    _ = min (usedExcess n Q M dem j) (groupDemand n dem (j + 1)) := by
      rw [hgroup, sum_prefix_deliveries dem _ _ _ hmul]
    _ = usedExcess n Q M dem j := min_eq_left (used_le_group j)

theorem workload_add_used_le (hQ : 0 < Q) {j : ℕ} (hj : 1 ≤ j) :
    workload n Q dem j + usedExcess n Q M dem j ≤ Q * trips n Q dem j := by
  have hw : workload n Q dem j ≤ Q * trips n Q dem j :=
    (ceilDiv_le_iff_le_mul hQ).mp (le_rfl : trips n Q dem j ≤ trips n Q dem j)
  have he : excess n Q dem j = Q * trips n Q dem j - workload n Q dem j := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rfl
  have hu : usedExcess n Q M dem j ≤ excess n Q dem j := used_le_excess j
  omega

theorem workload_gt_of_lt_trips (hQ : 0 < Q) {j r : ℕ} (hr : r < trips n Q dem j) :
    Q * r < workload n Q dem j := by
  by_contra! h
  exact (not_le_of_gt hr) ((ceilDiv_le_iff_le_mul hQ).mpr h)

theorem unit_mem {j i : ℕ} (h : i ∈ unitLabels n Q M dem j) :
    i < n * M ∧ 0 < served n Q M dem j i := by
  obtain ⟨k, hk, hki⟩ := List.mem_flatMap.mp h
  obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hki
  exact ⟨List.mem_range.mp hk, Nat.pos_of_ne_zero hn⟩

theorem unit_supported {j i : ℕ} (h : i ∈ unitLabels n Q M dem j) :
    i ∈ primaryRoute n j ∨ i ∈ primaryRoute n (j + 1) := by
  by_cases hi : i ∈ primaryRoute n j
  · exact Or.inl hi
  · exact Or.inr (overlap_supported (by simpa [served, hi] using (unit_mem h).2))

theorem unit_pairwise (j : ℕ) : (unitLabels n Q M dem j).Pairwise (· ≤ ·) := by
  unfold unitLabels
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro i _
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · apply List.pairwise_lt_range.imp
    intro a b hab i hi k hk
    obtain rfl := List.eq_of_mem_replicate hi
    obtain rfl := List.eq_of_mem_replicate hk
    exact hab.le

theorem unit_cross_le {j k a b : ℕ} (hjk : j < k)
    (ha : a ∈ unitLabels n Q M dem j) (hb : b ∈ unitLabels n Q M dem k) : a ≤ b := by
  have hprev : j ≤ k - 1 := by omega
  have hprev' : j + 1 ≤ k := by omega
  rcases unit_supported ha with haj | haj
  · rcases unit_supported hb with hbk | hbk
    · exact ((primary_iff.mp haj).2.trans_le
        ((Nat.mul_le_mul_right n hprev).trans (primary_iff.mp hbk).1)).le
    · have hstart : k * n ≤ b := by simpa using (primary_iff.mp hbk).1
      exact ((primary_iff.mp haj).2.trans_le
        ((Nat.mul_le_mul_right n hjk.le).trans hstart)).le
  · rcases unit_supported hb with hbk | hbk
    · by_cases he : j + 1 = k
      · subst k
        have hnot : a ∉ primaryRoute n j := by
          intro h
          have hstart : j * n ≤ a := by simpa using (primary_iff.mp haj).1
          exact (not_lt_of_ge hstart) (primary_iff.mp h).2
        have hleft : demandPrefix dem (j * n) a < usedExcess n Q M dem j := by
          have hs := (unit_mem ha).2
          rw [served, if_neg hnot, overlapAmount, if_pos haj] at hs
          change 0 < min (dem a) (usedExcess n Q M dem j - demandPrefix dem (j * n) a) at hs
          omega
        have hright : usedExcess n Q M dem j < demandPrefix dem (j * n) b + dem b := by
          have hs := (unit_mem hb).2
          rw [served, if_pos hbk, Nat.add_sub_cancel, overlapAmount, if_pos hbk] at hs
          change 0 < dem b - min (dem b) (usedExcess n Q M dem j - demandPrefix dem (j * n) b) at hs
          omega
        by_contra! hba
        have hstart : j * n ≤ b := by simpa using (primary_iff.mp hbk).1
        have hmono := demandPrefix_mono dem (j * n) (show b + 1 ≤ a by omega)
        rw [demandPrefix_succ dem hstart] at hmono
        omega
      · have hsep : j + 1 ≤ k - 1 := by omega
        exact ((primary_iff.mp haj).2.trans_le
          ((Nat.mul_le_mul_right n hsep).trans (primary_iff.mp hbk).1)).le
    · have hstart : k * n ≤ b := by simpa using (primary_iff.mp hbk).1
      exact ((primary_iff.mp haj).2.trans_le
        ((Nat.mul_le_mul_right n hprev').trans hstart)).le

private theorem filter_unit_length (j : ℕ) (p : ℕ → Bool) :
    ((unitLabels n Q M dem j).filter p).length =
      ∑ i ∈ Finset.range (n * M), if p i then served n Q M dem j i else 0 := by
  unfold unitLabels
  rw [List.filter_flatMap, List.length_flatMap, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  congr 1
  apply List.map_congr_left
  intro i _
  cases hp : p i <;> simp [hp]

theorem primary_filter_length {j : ℕ} (hj : 1 ≤ j) (hjM : j ≤ M) :
    ((unitLabels n Q M dem j).filter fun i => decide (i < j * n)).length = workload n Q dem j := by
  rw [filter_unit_length]
  have hnext : j - 1 + 1 = j := by omega
  have hprev : j - 1 < M := by omega
  have hs : ∑ i ∈ primaryRoute n j, overlapAmount n Q M dem (j - 1) i =
      min (excess n Q dem (j - 1)) (groupDemand n dem j) := by
    simpa only [usedExcess, if_pos hprev, hnext] using (sum_overlap (n := n) (Q := Q) (M := M) (dem := dem) (j - 1))
  have hsplit : ∑ i ∈ primaryRoute n j, (dem i - overlapAmount n Q M dem (j - 1) i) =
      groupDemand n dem j - ∑ i ∈ primaryRoute n j, overlapAmount n Q M dem (j - 1) i := by
    have hsum : (∑ i ∈ primaryRoute n j, (dem i - overlapAmount n Q M dem (j - 1) i)) +
        (∑ i ∈ primaryRoute n j, overlapAmount n Q M dem (j - 1) i) = groupDemand n dem j := by
      rw [← Finset.sum_add_distrib, groupDemand]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (overlap_le_demand _ _)
    omega
  calc
    ∑ i ∈ Finset.range (n * M), (if decide (i < j * n) = true then served n Q M dem j i else 0) =
        ∑ i ∈ Finset.range (n * M), (if i ∈ primaryRoute n j then
          dem i - overlapAmount n Q M dem (j - 1) i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ primaryRoute n j
      · simp [hi, (primary_iff.mp hi).2, served]
      · by_cases hib : i < j * n
        · have hn : i ∉ primaryRoute n (j + 1) := by
            intro hn
            have hlo : j * n ≤ i := by simpa using (primary_iff.mp hn).1
            omega
          simp [hib, hi, served, overlapAmount, hn]
        · simp [hib, hi]
    _ = ∑ i ∈ primaryRoute n j, (dem i - overlapAmount n Q M dem (j - 1) i) := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => primary_subset_range hjM h
    _ = workload n Q dem j := by
      rw [hsplit, hs, workload]
      omega

theorem secondary_filter_length (j : ℕ) :
    ((unitLabels n Q M dem j).filter fun i => decide (j * n ≤ i)).length = usedExcess n Q M dem j := by
  rw [filter_unit_length]
  calc
    ∑ i ∈ Finset.range (n * M), (if decide (j * n ≤ i) = true then served n Q M dem j i else 0) =
        ∑ i ∈ Finset.range (n * M), overlapAmount n Q M dem j i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : j * n ≤ i
      · have hnot : i ∉ primaryRoute n j := fun H => (not_lt_of_ge hi) (primary_iff.mp H).2
        simp [hi, hnot, served]
      · have hnot : i ∉ primaryRoute n (j + 1) := by
          intro H
          apply hi
          simpa using (primary_iff.mp H).1
        simp [hi, overlapAmount, hnot]
    _ = usedExcess n Q M dem j := by
      by_cases h : j < M
      · rw [← sum_overlap j]
        apply (Finset.sum_subset (primary_subset_range (by omega : j + 1 ≤ M)) _).symm
        intro i _ hi
        simp [overlapAmount, hi]
      · simp [overlapAmount, usedExcess, h]

private theorem split_sorted (L : List ℕ) (k : ℕ) (hL : L.Pairwise (· ≤ ·)) :
    L = (L.filter fun i => decide (i < k)) ++ (L.filter fun i => decide (k ≤ i)) := by
  induction L with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hL
    by_cases ha : a < k
    · have han : ¬ k ≤ a := by omega
      simpa [List.filter_cons, ha, han] using congrArg (a :: ·) (ih htail)
    · have hal : k ≤ a := by omega
      have hnil : (tail.filter fun i => decide (i < k)) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by simpa using (not_lt_of_ge (hal.trans (horder i hi)))
      simpa [List.filter_cons, hal, ha, hnil] using congrArg (a :: ·) (ih htail)

theorem unit_length {j : ℕ} (hj : 1 ≤ j) (hjM : j ≤ M) : (unitLabels n Q M dem j).length =
    workload n Q dem j + usedExcess n Q M dem j := by
  simpa only [List.length_append, primary_filter_length hj hjM, secondary_filter_length j] using
    congrArg List.length (split_sorted (unitLabels n Q M dem j) (j * n) (unit_pairwise j))

theorem take_workload_primary {j i : ℕ} (hj : 1 ≤ j) (hjM : j ≤ M)
    (hi : i ∈ (unitLabels n Q M dem j).take (workload n Q dem j)) : i ∈ primaryRoute n j := by
  have hsplit := split_sorted (unitLabels n Q M dem j) (j * n) (unit_pairwise j)
  have hlen : ((unitLabels n Q M dem j).filter fun i => decide (i < j * n)).length =
      workload n Q dem j := primary_filter_length hj hjM
  have he := congrArg (fun L : List ℕ => L.take (workload n Q dem j)) hsplit
  simp only [List.take_append, hlen, Nat.sub_self, List.take_zero, List.append_nil] at he
  rw [List.take_of_length_le hlen.le] at he
  rw [he] at hi
  have hib : i < j * n := of_decide_eq_true (List.mem_filter.mp hi).2
  rcases unit_supported (List.mem_filter.mp hi).1 with h | h
  · exact h
  · have hlo : j * n ≤ i := by simpa using (primary_iff.mp h).1
    omega

end LemmaThree
end OverlapRouting

namespace OverlapRouting
namespace LemmaThree

variable {β : Type*} {Q : ℕ}

private def collectChunks (Q : ℕ) : List β → List β → List (List β)
  | [], acc => [acc]
  | a :: l, acc => if acc.length = Q then acc :: collectChunks Q l [a]
      else collectChunks Q l (acc ++ [a])

private theorem toChunks_go (Q : ℕ) (l : List β) (a : Array β) (b : Array (List β)) :
    List.toChunks.go Q l a b = b.toList ++ collectChunks Q l a.toList := by
  induction l generalizing a b with
  | nil => simp [List.toChunks.go, collectChunks]
  | cons x l ih =>
    simp only [List.toChunks.go, collectChunks, beq_iff_eq, Array.length_toList]
    split <;> simp_all [Array.toList_push, List.append_assoc]

private theorem toChunks_cons (hQ : 0 < Q) (a : β) (l : List β) :
    (a :: l).toChunks Q = collectChunks Q l [a] := by
  cases Q with
  | zero => omega
  | succ q =>
    change List.toChunks.go (q + 1) l #[a] #[] = _
    rw [toChunks_go]
    rfl

/-- Each trip carries a positive load and every trip followed by another carries a full load. -/
def FullBeforeLast (Q : ℕ) : List (List β) → Prop
  | [] => True
  | t :: tail => 0 < t.length ∧ t.length ≤ Q ∧ (tail ≠ [] → t.length = Q) ∧ FullBeforeLast Q tail

private theorem collectChunks_flatten (Q : ℕ) (l acc : List β) :
    (collectChunks Q l acc).flatten = acc ++ l := by
  induction l generalizing acc with
  | nil => simp [collectChunks]
  | cons x l ih =>
    unfold collectChunks
    split <;> simp [ih, List.append_assoc]

private theorem collectChunks_full (hQ : 0 < Q) (l acc : List β)
    (hpos : 0 < acc.length) (hcap : acc.length ≤ Q) :
    FullBeforeLast Q (collectChunks Q l acc) := by
  induction l generalizing acc with
  | nil => simpa [collectChunks, FullBeforeLast] using And.intro hpos hcap
  | cons x l ih =>
    unfold collectChunks
    split
    · next hfull =>
      exact ⟨hpos, hcap, fun _ => hfull, ih [x] (by simp) hQ⟩
    · next hlt =>
      apply ih <;> simp only [List.length_append, List.length_singleton] <;> omega

theorem toChunks_flatten (hQ : 0 < Q) (l : List β) : (l.toChunks Q).flatten = l := by
  cases l with
  | nil => simp [List.toChunks]
  | cons a l => rw [toChunks_cons hQ, collectChunks_flatten]; rfl

theorem toChunks_full (hQ : 0 < Q) (l : List β) : FullBeforeLast Q (l.toChunks Q) := by
  cases l with
  | nil => simp [List.toChunks, FullBeforeLast]
  | cons a l =>
    rw [toChunks_cons hQ]
    exact collectChunks_full hQ _ _ (by simp) hQ

theorem full_before_last_lt {L : List (List β)} (hL : FullBeforeLast Q L) (hn : L ≠ []) :
    Q * (L.length - 1) < L.flatten.length := by
  induction L with
  | nil => contradiction
  | cons t tail ih =>
    obtain ⟨hpos, _, hfull, htail⟩ := hL
    by_cases h : tail = []
    · subst tail
      simpa using hpos
    · have hlen : tail.length - 1 + 1 = tail.length := by
        have hpos := List.length_pos_iff.mpr h
        omega
      simp only [List.length_cons, Nat.add_sub_cancel, List.flatten_cons, List.length_append, hfull h]
      conv_lhs => rw [← hlen, Nat.mul_add, Nat.mul_one]
      have hlt := ih htail h
      omega

theorem toChunks_length_le (hQ : 0 < Q) (l : List β) {r : ℕ} (hr : l.length ≤ Q * r) :
    (l.toChunks Q).length ≤ r := by
  by_contra! h
  have hn : l.toChunks Q ≠ [] := by
    intro he
    simp [he] at h
  have hlt := full_before_last_lt (toChunks_full hQ l) hn
  rw [toChunks_flatten hQ] at hlt
  have hmul := Nat.mul_le_mul_left Q (show r ≤ (l.toChunks Q).length - 1 by omega)
  omega

end LemmaThree
end OverlapRouting

namespace OverlapRouting
namespace LemmaThree

private noncomputable def pathFrom (p : Point) : List Point → ℝ
  | [] => 0
  | a :: l => dist p a + pathFrom a l

private theorem walkLength_cons_pathFrom (p : Point) (l : List Point) :
    walkLength (p :: l) = pathFrom p l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp only [walkLength, pathFrom, ih]

private theorem walkLength_le_pathFrom (p : Point) (l : List Point) : walkLength l ≤ pathFrom p l := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [walkLength_cons_pathFrom, pathFrom]
    exact le_add_of_nonneg_left dist_nonneg

private theorem walkLength_append_le (a b : List Point) :
    walkLength a + walkLength b ≤ walkLength (a ++ b) := by
  induction a with
  | nil => simp [walkLength]
  | cons p l ih =>
    cases l with
    | nil => simpa [walkLength_cons_pathFrom, walkLength] using walkLength_le_pathFrom p b
    | cons q t =>
      simp only [List.cons_append, walkLength] at ⊢
      change _ ≤ dist p q + walkLength ((q :: t) ++ b)
      linarith only [ih]

theorem sum_walkLength_le_flatten (pt : ℕ → Point) (L : List (List ℕ)) :
    (L.map fun t => walkLength (t.map pt)).sum ≤ walkLength (L.flatten.map pt) := by
  induction L with
  | nil => simp [walkLength]
  | cons t tail ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append]
    exact (add_le_add_right ih _).trans (walkLength_append_le _ _)

/-- Distance along the open tour up to the specified label. -/
noncomputable def tourPrefix (pt : ℕ → Point) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, dist (pt i) (pt (i + 1))

theorem tourPrefix_nonneg (pt : ℕ → Point) (k : ℕ) : 0 ≤ tourPrefix pt k :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

theorem tourPrefix_mono (pt : ℕ → Point) : Monotone (tourPrefix pt) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => dist_nonneg)

theorem dist_le_tourPrefix_sub (pt : ℕ → Point) {a b : ℕ} (hab : a ≤ b) :
    dist (pt a) (pt b) ≤ tourPrefix pt b - tourPrefix pt a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have hs : tourPrefix pt (b + 1) = tourPrefix pt b + dist (pt b) (pt (b + 1)) :=
      Finset.sum_range_succ _ _
    linarith only [dist_triangle (pt a) (pt b) (pt (b + 1)), ih, hs]

private theorem pathFrom_le_prefix (pt : ℕ → Point) (L : List ℕ) {k p : ℕ}
    (hp : p ≤ k) (hL : (p :: L).Pairwise (· ≤ ·)) (hbound : ∀ i ∈ L, i ≤ k) :
    pathFrom (pt p) (L.map pt) ≤ tourPrefix pt k - tourPrefix pt p := by
  induction L generalizing p with
  | nil => simpa [pathFrom] using sub_nonneg.mpr (tourPrefix_mono pt hp)
  | cons a tail ih =>
    obtain ⟨hpa, htail⟩ := List.pairwise_cons.mp hL
    have hd := dist_le_tourPrefix_sub pt (hpa a (by simp))
    have hr := ih (hbound a (by simp)) htail (fun i hi => hbound i (by simp [hi]))
    simp only [List.map_cons, pathFrom]
    linarith only [hd, hr]

theorem walkLength_le_tourPrefix (pt : ℕ → Point) (L : List ℕ) {k : ℕ}
    (hL : L.Pairwise (· ≤ ·)) (hbound : ∀ i ∈ L, i ≤ k) :
    walkLength (L.map pt) ≤ tourPrefix pt k := by
  cases L with
  | nil => simpa [walkLength] using tourPrefix_nonneg pt k
  | cons a tail =>
    rw [List.map_cons, walkLength_cons_pathFrom]
    have h := pathFrom_le_prefix pt tail (hbound a (by simp)) hL (fun i hi => hbound i (by simp [hi]))
    linarith only [h, tourPrefix_nonneg pt a]

noncomputable def radialLength (c : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: l => c a + c (l.getLastD a)

private theorem pathFrom_return (x₀ : Point) (pt : ℕ → Point) (a : ℕ) (l : List ℕ) :
    pathFrom (pt a) (l.map pt ++ [x₀]) =
      pathFrom (pt a) (l.map pt) + dist x₀ (pt (l.getLastD a)) := by
  induction l generalizing a with
  | nil => simp [pathFrom, dist_comm]
  | cons b tail ih =>
    simp only [List.map_cons, List.cons_append, pathFrom, ih, add_assoc]
    cases tail <;> simp [List.getLastD]

theorem trip_eq_inner_add_radial (x₀ : Point) (pt : ℕ → Point) (l : List ℕ) :
    walkLength (x₀ :: l.map pt ++ [x₀]) =
      walkLength (l.map pt) + radialLength (fun i => dist x₀ (pt i)) l := by
  cases l with
  | nil => simp [walkLength, radialLength]
  | cons a l =>
    simp only [List.map_cons, List.cons_append, walkLength_cons_pathFrom, pathFrom, pathFrom_return, radialLength]
    ring

noncomputable def depotBound (n : ℕ) (x₀ : Point) (pt : ℕ → Point) (j : ℕ) : ℝ :=
  groupDepotDist n x₀ pt j / n + primaryPathLength n pt j

theorem depotBound_nonneg (n : ℕ) (x₀ : Point) (pt : ℕ → Point) (j : ℕ) :
    0 ≤ depotBound n x₀ pt j :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => dist_nonneg)

theorem primary_dist_le_depotBound {n j i : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (x₀ : Point) (pt : ℕ → Point) (hi : i ∈ primaryRoute n j) :
    dist x₀ (pt i) ≤ depotBound n x₀ pt j := by
  have hblocks : j * n = (j - 1) * n + n := by
    conv_lhs => rw [← (show j - 1 + 1 = j by omega), Nat.add_mul, Nat.one_mul]
  have hdiff : tourPrefix pt (j * n - 1) - tourPrefix pt ((j - 1) * n) = primaryPathLength n pt j := by
    have he := Finset.sum_range_add_sum_Ico (fun k => dist (pt k) (pt (k + 1)))
      (show (j - 1) * n ≤ j * n - 1 by omega)
    change tourPrefix pt ((j - 1) * n) + primaryPathLength n pt j = tourPrefix pt (j * n - 1) at he
    linarith only [he]
  have hwithin (a b : ℕ) (ha : a ∈ primaryRoute n j) (hb : b ∈ primaryRoute n j) (hab : a ≤ b) :
      dist (pt a) (pt b) ≤ primaryPathLength n pt j := by
    obtain ⟨hal, _⟩ := primary_iff.mp ha
    obtain ⟨_, hbu⟩ := primary_iff.mp hb
    have hdown := tourPrefix_mono pt hal
    have hup := tourPrefix_mono pt (show b ≤ j * n - 1 by omega)
    linarith only [dist_le_tourPrefix_sub pt hab, hdown, hup, hdiff]
  have hrad (k : ℕ) (hk : k ∈ primaryRoute n j) :
      dist x₀ (pt i) ≤ dist x₀ (pt k) + primaryPathLength n pt j := by
    have hd : dist (pt k) (pt i) ≤ primaryPathLength n pt j := by
      rcases le_total k i with h | h
      · exact hwithin k i hk hi h
      · rw [dist_comm (pt k) (pt i)]
        exact hwithin i k hi hk h
    linarith only [dist_triangle x₀ (pt k) (pt i), hd]
  have hsum := Finset.sum_le_sum (s := primaryRoute n j) (fun k hk => hrad k hk)
  have hc : (primaryRoute n j).card = n := by
    rw [primaryRoute, Nat.card_Ico]
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hc, nsmul_eq_mul, nsmul_eq_mul] at hsum
  change (n : ℝ) * dist x₀ (pt i) ≤ groupDepotDist n x₀ pt j + (n : ℝ) * primaryPathLength n pt j at hsum
  unfold depotBound
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (sub_le_iff_le_add).mp
  apply (le_div_iff₀ hn').mpr
  rw [sub_mul]
  nlinarith only [hsum]

noncomputable def extraPath (n M : ℕ) (pt : ℕ → Point) (j : ℕ) : ℝ :=
  tourPrefix pt (min (j + 1) M * n - 1) - tourPrefix pt (j * n - 1)

theorem extraPath_nonneg {n M j : ℕ} (hjM : j ≤ M) (pt : ℕ → Point) :
    0 ≤ extraPath n M pt j := by
  apply sub_nonneg.mpr (tourPrefix_mono pt (Nat.sub_le_sub_right _ 1))
  exact Nat.mul_le_mul_right n (le_min (by omega) hjM)

theorem served_dist_le {n Q M j i : ℕ} {dem : ℕ → ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hjM : j ≤ M)
    (x₀ : Point) (pt : ℕ → Point) (hi : i ∈ unitLabels n Q M dem j) :
    dist x₀ (pt i) ≤ depotBound n x₀ pt j + extraPath n M pt j := by
  rcases unit_supported hi with hp | hp
  · exact (primary_dist_le_depotBound hn hj x₀ pt hp).trans
      (le_add_of_nonneg_right (extraPath_nonneg hjM pt))
  · obtain ⟨hlo, hhi⟩ := primary_iff.mp hp
    have hlo : j * n ≤ i := by simpa using hlo
    have hjlt : j < M := by
      by_contra! h
      have hmul := Nat.mul_le_mul_right n h
      have hib := (unit_mem hi).1
      rw [Nat.mul_comm n M] at hib
      omega
    have hlast : j * n - 1 ∈ primaryRoute n j := by
      have hblocks : j * n = (j - 1) * n + n := by
        conv_lhs => rw [← (show j - 1 + 1 = j by omega), Nat.add_mul, Nat.one_mul]
      exact primary_iff.mpr ⟨by omega, by omega⟩
    have hd := primary_dist_le_depotBound hn hj x₀ pt hlast
    have hs := dist_le_tourPrefix_sub pt (show j * n - 1 ≤ i by omega)
    have hu := tourPrefix_mono pt (show i ≤ (j + 1) * n - 1 by omega)
    have ht := dist_triangle x₀ (pt (j * n - 1)) (pt i)
    rw [extraPath, min_eq_left (by omega : j + 1 ≤ M)]
    linarith only [hd, hs, hu, ht]

theorem tourPrefix_le_closed {N : ℕ} (y : Fin N → Point) :
    tourPrefix (extendPoints y) (N - 1) ≤ closedTourLength y := by
  cases N with
  | zero => simp [tourPrefix, closedTourLength]
  | succ k =>
    rw [closedTourLength, Fin.sum_univ_castSucc]
    have he : (∑ i : Fin k, dist (y i.castSucc) (y (finRotate (k + 1) i.castSucc))) =
        tourPrefix (extendPoints y) k := by
      rw [tourPrefix, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      have hrot : finRotate (k + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      have hi := i.isLt
      simp only [hrot, extendPoints, dif_pos (by omega : (i : ℕ) < k + 1),
        dif_pos (by omega : (i : ℕ) + 1 < k + 1)]
      rfl
    rw [he, Nat.succ_sub_one]
    exact le_add_of_nonneg_right dist_nonneg

end LemmaThree
end OverlapRouting

namespace OverlapRouting
namespace LemmaThree

/-- Bound all depot legs, including the possible final return from the next primary group. -/
private theorem sum_radialLength_le (Q : ℕ) (c : ℕ → ℝ) (B E : ℝ) (hE : 0 ≤ E)
    (L : List (List ℕ)) (w : ℕ) (hL : FullBeforeLast Q L)
    (hcut : L ≠ [] → Q * (L.length - 1) < w)
    (hprimary : ∀ i ∈ L.flatten.take w, c i ≤ B)
    (hbound : ∀ i ∈ L.flatten, c i ≤ B + E) :
    (L.map (radialLength c)).sum ≤ 2 * (L.length : ℝ) * B + E := by
  induction L generalizing w with
  | nil => simpa using hE
  | cons t tail ih =>
    obtain ⟨ht, _, hfull, htail⟩ := hL
    have hcut' : Q * tail.length < w := by simpa using hcut (List.cons_ne_nil _ _)
    by_cases hnil : tail = []
    · subst tail
      have hw : 0 < w := by simpa using hcut'
      cases t with
      | nil => simp at ht
      | cons a rest =>
        have ha : c a ≤ B := hprimary a (by
          cases w with
          | zero => omega
          | succ k => simp)
        have hb : c (rest.getLastD a) ≤ B + E :=
          hbound _ (by simpa only [List.flatten_cons, List.flatten_nil, List.append_nil]
            using (List.getLastD_mem_cons : rest.getLastD a ∈ a :: rest))
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.cast_one, mul_one, radialLength]
        linarith only [ha, hb]
    · have hl : 1 ≤ tail.length := List.length_pos_iff.mpr hnil
      have hf : t.length = Q := hfull hnil
      have hQw : Q ≤ w := by
        have hk := Nat.mul_le_mul_left Q hl
        simp only [Nat.mul_one] at hk
        omega
      have htake : ((t :: tail).flatten.take w) = t ++ tail.flatten.take (w - Q) := by
        rw [List.flatten_cons, List.take_append, List.take_of_length_le (by omega : t.length ≤ w), hf]
      have hfirst (i : ℕ) (hi : i ∈ t) : c i ≤ B := hprimary i (by rw [htake]; exact List.mem_append_left _ hi)
      have hinner (i : ℕ) (hi : i ∈ tail.flatten.take (w - Q)) : c i ≤ B :=
        hprimary i (by rw [htake]; exact List.mem_append_right _ hi)
      have hall (i : ℕ) (hi : i ∈ tail.flatten) : c i ≤ B + E := hbound i (by simp [hi])
      have hlt : Q * (tail.length - 1) < w - Q := by
        have he : Q * (tail.length - 1) + Q = Q * tail.length := by
          rw [← Nat.mul_succ]
          change Q * (tail.length - 1 + 1) = _
          rw [Nat.sub_add_cancel hl]
        omega
      have hr := ih (w - Q) htail (fun _ => hlt) hinner hall
      have hradial : radialLength c t ≤ 2 * B := by
        cases t with
        | nil => simp at ht
        | cons a rest =>
          have ha := hfirst a (by simp)
          have hb := hfirst (rest.getLastD a) List.getLastD_mem_cons
          simp only [radialLength]
          linarith only [ha, hb]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [hr, hradial]

private noncomputable def driving (n Q M : ℕ) (pt : ℕ → Point) (dem : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((vehicleTrips n Q M dem j).map fun t => walkLength (t.map pt)).sum

private noncomputable def depotLegs (n Q M : ℕ) (x₀ : Point) (pt : ℕ → Point)
    (dem : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((vehicleTrips n Q M dem j).map (radialLength fun i => dist x₀ (pt i))).sum

private theorem vehicleCost_split (n Q M : ℕ) (x₀ : Point) (pt : ℕ → Point) (dem : ℕ → ℕ) (j : ℕ) :
    vehicleCost n Q M x₀ pt dem j = driving n Q M pt dem j + depotLegs n Q M x₀ pt dem j := by
  unfold vehicleCost driving depotLegs
  generalize vehicleTrips n Q M dem j = L
  induction L with
  | nil => simp
  | cons t tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [trip_eq_inner_add_radial x₀ pt t, ih]
    abel

private theorem depotLegs_le {n Q M j : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hj : 1 ≤ j) (hjM : j ≤ M)
    (x₀ : Point) (pt : ℕ → Point) (dem : ℕ → ℕ) :
    depotLegs n Q M x₀ pt dem j ≤
      2 * (trips n Q dem j : ℝ) * depotBound n x₀ pt j + extraPath n M pt j := by
  let L := vehicleTrips n Q M dem j
  let U := unitLabels n Q M dem j
  have hflat : L.flatten = U := toChunks_flatten hQ U
  have hL : FullBeforeLast Q L := toChunks_full hQ U
  have hnum : L.length ≤ trips n Q dem j := by
    apply toChunks_length_le hQ U
    exact (unit_length hj hjM).trans_le (workload_add_used_le hQ hj)
  have hcut (h : L ≠ []) : Q * (L.length - 1) < workload n Q dem j := by
    have hp := List.length_pos_iff.mpr h
    exact workload_gt_of_lt_trips hQ (by omega : L.length - 1 < trips n Q dem j)
  have hprim (i : ℕ) (hi : i ∈ L.flatten.take (workload n Q dem j)) :
      dist x₀ (pt i) ≤ depotBound n x₀ pt j :=
    primary_dist_le_depotBound hn hj x₀ pt (take_workload_primary hj hjM (by simpa only [hflat] using hi))
  have hall (i : ℕ) (hi : i ∈ L.flatten) :
      dist x₀ (pt i) ≤ depotBound n x₀ pt j + extraPath n M pt j :=
    served_dist_le hn hj hjM x₀ pt (by simpa only [hflat] using hi)
  have he := sum_radialLength_le Q (fun i => dist x₀ (pt i)) (depotBound n x₀ pt j) (extraPath n M pt j)
    (extraPath_nonneg hjM pt) L (workload n Q dem j) hL hcut hprim hall
  have hreal : (L.length : ℝ) ≤ (trips n Q dem j : ℝ) := by exact_mod_cast hnum
  have hm := mul_le_mul_of_nonneg_right hreal (depotBound_nonneg n x₀ pt j)
  change (L.map (radialLength fun i => dist x₀ (pt i))).sum ≤ _
  linarith only [he, hm]

private theorem sum_vehicles_eq (M : ℕ) (f : ℕ → ℝ) :
    ((List.range' 1 M).map f).sum = ∑ j ∈ Finset.Icc 1 M, f j := by
  rw [← List.sum_toFinset f List.nodup_range']
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_range', one_mul, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hj
    exact ⟨j - 1, by omega, by omega⟩

private theorem driving_sum_le {n Q : ℕ} (hQ : 1 ≤ Q) (M : ℕ) (pt : ℕ → Point) (dem : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 M, driving n Q M pt dem j ≤ tourPrefix pt (n * M - 1) := by
  let U := fun j => unitLabels n Q M dem j
  let js := List.range' 1 M
  have hseq : (js.flatMap U).Pairwise (· ≤ ·) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun j _ => unit_pairwise j, ?_⟩
    exact (List.pairwise_lt_range' 1).imp (fun hjk _ ha _ hb => unit_cross_le hjk ha hb)
  have hbound (a : ℕ) (ha : a ∈ js.flatMap U) : a ≤ n * M - 1 := by
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ha
    have h := (unit_mem hj).1
    omega
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 M, walkLength ((U j).map pt) := by
      apply Finset.sum_le_sum
      intro j _
      have he := sum_walkLength_le_flatten pt (vehicleTrips n Q M dem j)
      simpa only [driving, U, vehicleTrips, toChunks_flatten hQ] using he
    _ = (js.map fun j => walkLength ((U j).map pt)).sum := (sum_vehicles_eq _ _).symm
    _ ≤ walkLength ((js.flatMap U).map pt) := by
      simpa only [List.map_map, Function.comp_def, List.flatMap_def] using
        sum_walkLength_le_flatten pt (js.map U)
    _ ≤ _ := walkLength_le_tourPrefix pt _ hseq hbound

private theorem extraPath_sum_le (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (pt : ℕ → Point) :
    ∑ j ∈ Finset.Icc 1 M, extraPath n M pt j ≤ tourPrefix pt (n * M - 1) := by
  let F := fun j => tourPrefix pt (j * n - 1)
  have hlast : extraPath n M pt M = 0 := by simp [extraPath]
  have hsplit : (∑ j ∈ Finset.Icc 1 M, extraPath n M pt j) = (∑ j ∈ Finset.Ico 1 M, extraPath n M pt j) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hM, hlast, add_zero]
  rw [hsplit]
  calc
    _ = ∑ j ∈ Finset.Ico 1 M, (F (j + 1) - F j) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold extraPath F
      rw [min_eq_left (Finset.mem_Ico.mp hj).2]
    _ = F M - F 1 := Finset.sum_Ico_sub F hM
    _ ≤ _ := by
      rw [Nat.mul_comm n M]
      exact sub_le_self _ (tourPrefix_nonneg _ _)

theorem costAO_le {n Q M : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    (x₀ : Point) (pt : ℕ → Point) (dem : ℕ → ℕ) :
    costAO n Q M x₀ pt dem ≤
      2 * (∑ j ∈ Finset.Icc 1 M, (trips n Q dem j : ℝ) * depotBound n x₀ pt j) +
        2 * tourPrefix pt (n * M - 1) := by
  have hlegs : (∑ j ∈ Finset.Icc 1 M, depotLegs n Q M x₀ pt dem j) ≤
      (∑ j ∈ Finset.Icc 1 M, (2 * (trips n Q dem j : ℝ) * depotBound n x₀ pt j + extraPath n M pt j)) := by
    apply Finset.sum_le_sum
    intro j hj
    exact depotLegs_le hn hQ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 x₀ pt dem
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hlegs
  unfold costAO
  simp only [vehicleCost_split, Finset.sum_add_distrib]
  linarith only [hlegs, driving_sum_le (n := n) hQ M pt dem, extraPath_sum_le n hM pt]

end LemmaThree
end OverlapRouting

namespace OverlapRouting
namespace LemmaThree

private theorem total_probability (D : DemandLaw) (N : ℕ) :
    ∑ d : Fin N → Fin (D.u + 1), D.prob d = 1 := by
  classical
  unfold DemandLaw.prob
  calc
    _ = ∏ _ : Fin N, ∑ k : Fin (D.u + 1), D.p k := by
      simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin (D.u + 1))) (fun _ : Fin N => D.p))
    _ = 1 := by simp [D.sum_eq_one]

private theorem prob_permute (D : DemandLaw) {N : ℕ} (ℓ : Equiv.Perm (Fin N))
    (d : Fin N → Fin (D.u + 1)) : D.prob (d ∘ ℓ) = D.prob d :=
  Equiv.prod_comp ℓ (D.p ∘ d)

theorem expect_permute (D : DemandLaw) {N : ℕ} (ℓ : Equiv.Perm (Fin N))
    (f : (Fin N → Fin (D.u + 1)) → ℝ) : D.expect N (fun d => f (d ∘ ℓ)) = D.expect N f := by
  let e := Equiv.arrowCongr ℓ.symm (Equiv.refl (Fin (D.u + 1)))
  have he (d : Fin N → Fin (D.u + 1)) : e d = d ∘ ℓ := by
    funext i
    simp [e, Equiv.arrowCongr_apply]
  unfold DemandLaw.expect
  calc
    _ = ∑ d, (fun b => D.prob b * f b) (e d) := by simp only [he, prob_permute]
    _ = _ := Equiv.sum_comp e (fun b => D.prob b * f b)

theorem expect_weighted_sum (D : DemandLaw) (N : ℕ) (s : Finset ℕ)
    (f : (Fin N → Fin (D.u + 1)) → ℕ → ℝ) (B : ℕ → ℝ) (C : ℝ) :
    D.expect N (fun d => 2 * (∑ j ∈ s, f d j * B j) + C) =
      2 * (∑ j ∈ s, D.expect N (fun d => f d j) * B j) + C := by
  have hfold (d : Fin N → Fin (D.u + 1)) :
      D.prob d * (2 * (∑ j ∈ s, f d j * B j) + C) =
        2 * (∑ j ∈ s, (D.prob d * f d j) * B j) + D.prob d * C := by
    rw [mul_add, ← mul_assoc, mul_comm (D.prob d) 2, mul_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  unfold DemandLaw.expect
  simp only [hfold, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, total_probability, one_mul, Finset.sum_comm]
  simp only [Finset.sum_mul]

end LemmaThree
end OverlapRouting

open OverlapRouting OverlapRouting.LemmaThree

theorem solution (N' Q : ℕ) (hN' : 1 ≤ N') (hQ : 1 ≤ Q) (D : DemandLaw) (x₀ : Point) (M : ℕ)
    (hM : 1 ≤ M) (x : Fin (N' * M) → Point) (α : ℝ) (ℓ : Equiv.Perm (Fin (N' * M)))
    (hℓ : IsAlphaOptimal α x ℓ) :
    ZAO N' Q D x₀ M x ℓ ≤
      2 * ∑ j ∈ Finset.Icc 1 M, expTrips N' Q D M j *
          ((M : ℝ) * groupDepotDist N' x₀ (extendPoints (x ∘ ℓ)) j / ((N' * M : ℕ) : ℝ) +
            primaryPathLength N' (extendPoints (x ∘ ℓ)) j)
        + 3 * α * tspOpt x := by
  classical
  let pt := extendPoints (x ∘ ℓ)
  let B := depotBound N' x₀ pt
  let f := fun (d : Fin (N' * M) → Fin (D.u + 1)) (j : ℕ) => (trips N' Q (extendDemand d) j : ℝ)
  let C := 3 * α * tspOpt x
  have htour : tourPrefix pt (N' * M - 1) ≤ α * tspOpt x := (tourPrefix_le_closed (x ∘ ℓ)).trans hℓ
  have hnonneg : 0 ≤ α * tspOpt x := (tourPrefix_nonneg pt _).trans htour
  have hc : 2 * tourPrefix pt (N' * M - 1) ≤ C := by
    unfold C
    linarith only [htour, hnonneg]
  have hday (d : Fin (N' * M) → Fin (D.u + 1)) :
      costAO N' Q M x₀ pt (extendDemand d) ≤ 2 * (∑ j ∈ Finset.Icc 1 M, f d j * B j) + C :=
    (costAO_le hN' hQ hM x₀ pt (extendDemand d)).trans (add_le_add_right hc _)
  have hB (j : ℕ) : B j =
      (M : ℝ) * groupDepotDist N' x₀ pt j / ((N' * M : ℕ) : ℝ) + primaryPathLength N' pt j := by
    have hn : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    unfold B depotBound
    push_cast
    field_simp
  unfold ZAO
  change D.expect (N' * M) (fun d => (fun b => costAO N' Q M x₀ pt (extendDemand b)) (d ∘ ℓ)) ≤ _
  rw [expect_permute D ℓ (fun b => costAO N' Q M x₀ pt (extendDemand b))]
  calc
    _ ≤ D.expect (N' * M) (fun d => 2 * (∑ j ∈ Finset.Icc 1 M, f d j * B j) + C) := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (hday d) (Finset.prod_nonneg (fun i _ => D.nonneg (d i)))
    _ = _ := by
      rw [expect_weighted_sum D (N' * M) (Finset.Icc 1 M) f B C]
      simp only [hB, f, C, expTrips, pt]
