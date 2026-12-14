-- Prove2me | solution 1 for SeedRecyclingDL.Codes.lemma_C_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:03:32.063493+00:00
-- url     : https://prove2.me/submissions/e91c0c9c-c691-4091-a0b0-eb3799f65c2e

import Definitions.hex_38.hex_e7.Def_SeedRecyclingDL_Codes_FieldExecution

set_option autoImplicit false

open SeedRecyclingDL.Codes

namespace P2M_81656086

theorem len_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter (fun x => decide (p x))).length = ((Finset.range n).filter p).card := by
  rfl

def stepFn : ℕ × ℕ × Bool → ℕ → ℕ × ℕ × Bool := fun st a => if st.2.2 then st else
      if a ≤ st.1 then (st.1 + 1, st.2.1 + 1, false)
      else (st.1, st.2.1 + 1, true)

theorem selectIndex_eq (B : List ℕ) (v : ℕ) :
    selectIndex B v = ((B.foldl stepFn (v - 1, 0, false)).1, (B.foldl stepFn (v - 1, 0, false)).2.1) :=
  rfl

theorem fold_stopped (l : List ℕ) (c k : ℕ) :
    l.foldl stepFn (c, k, true) = (c, k, true) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [stepFn] using ih

theorem fold_spec (l : List ℕ) (hl : l.Pairwise (· < ·)) (c k : ℕ) :
    (l.foldl stepFn (c, k, false)).1 ∉ l ∧
    (l.foldl stepFn (c, k, false)).1 =
      c + ((Finset.range (l.foldl stepFn (c, k, false)).1).filter (· ∈ l)).card ∧
    (l.foldl stepFn (c, k, false)).2.1 ≤ k + l.length := by
  induction l generalizing c k with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    have hal : a ∉ l := fun h => lt_irrefl a (ha a h)
    by_cases hac : a ≤ c
    · have e : stepFn (c, k, false) a = (c + 1, k + 1, false) := by simp [stepFn, hac]
      rw [List.foldl_cons, e]
      obtain ⟨h1, h2, h3⟩ := ih hl (c + 1) (k + 1)
      generalize List.foldl stepFn (c + 1, k + 1, false) l = s at h1 h2 h3 ⊢
      obtain ⟨m, k', b⟩ := s
      simp only at h1 h2 h3 ⊢
      have ham : a < m := by omega
      have hins : (Finset.range m).filter (· ∈ a :: l) =
          insert a ((Finset.range m).filter (· ∈ l)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hx' | hx'⟩
          · exact Or.inl hx'
          · exact Or.inr ⟨hx, hx'⟩
        · rintro (hx | ⟨hx, hx'⟩)
          · exact ⟨hx ▸ ham, Or.inl hx⟩
          · exact ⟨hx, Or.inr hx'⟩
      have hnot : a ∉ (Finset.range m).filter (· ∈ l) := by
        simp [hal]
      rw [hins, Finset.card_insert_of_notMem hnot]
      refine ⟨?_, by omega, by simp; omega⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, h1⟩
    · have e : stepFn (c, k, false) a = (c, k + 1, true) := by simp [stepFn, hac]
      rw [List.foldl_cons, e, fold_stopped]
      simp only
      push Not at hac
      have hcl : ∀ x ∈ a :: l, c < x := by
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · omega
        · have := ha x hx; omega
      have hempty : (Finset.range c).filter (· ∈ a :: l) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro x hx hxl
        have := hcl x hxl
        simp at hx
        omega
      refine ⟨fun hc => lt_irrefl c (hcl c hc), by rw [hempty]; simp, by simp⟩

theorem select_spec (Q : ℕ) (B : List ℕ) (hB : B.Pairwise (· < ·)) (v : ℕ) (hv1 : 1 ≤ v)
    (hvG : v ≤ ((List.range Q).filter fun a => a ∉ B).length) :
    ((List.range Q).filter fun a => a ∉ B)[v - 1]? = some (selectIndex B v).1 ∧
      (selectIndex B v).2 ≤ B.length := by
  rw [selectIndex_eq]
  obtain ⟨h1, h2, h3⟩ := fold_spec B hB (v - 1) 0
  generalize B.foldl stepFn (v - 1, 0, false) = s at h1 h2 h3 ⊢
  obtain ⟨m, k', b⟩ := s
  simp only at h1 h2 h3 ⊢
  refine ⟨?_, by omega⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range m) (fun x => x ∈ B)
  rw [Finset.card_range] at hcard
  have hlow : ((Finset.range m).filter (fun x => ¬ x ∈ B)).card = v - 1 := by omega
  have hG : ((List.range Q).filter fun a => a ∉ B).length =
      ((Finset.range Q).filter (fun x => ¬ x ∈ B)).card := len_filter_range Q _
  have hmQ : m < Q := by
    by_contra hcon
    push Not at hcon
    have : ((Finset.range Q).filter (fun x => ¬ x ∈ B)).card ≤
        ((Finset.range m).filter (fun x => ¬ x ∈ B)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr hcon))
    omega
  have hsplit : List.range Q = List.range m ++ (m :: List.range' (m + 1) (Q - m - 1)) := by
    have e1 : m :: List.range' (m + 1) (Q - m - 1) = List.range' (0 + 1 * m) (Q - m) := by
      rw [show Q - m = (Q - m - 1) + 1 by omega, List.range'_succ]
      simp
    rw [e1, List.range_eq_range', List.range_eq_range', List.range'_append]
    congr 1
    omega
  rw [hsplit, List.filter_append, List.filter_cons_of_pos (by simpa using h1)]
  have hl1 : ((List.range m).filter fun a => a ∉ B).length = v - 1 := by
    rw [len_filter_range]; exact hlow
  rw [List.getElem?_append_right (by omega), hl1]
  simp
theorem lbs_count (arr : Array ℕ) (target : ℕ) (fuel : ℕ) :
    ∀ lo hi, (lowerBoundSearch arr target fuel lo hi).2 ≤ fuel := by
  induction fuel with
  | zero => intro lo hi; simp [lowerBoundSearch]
  | succ f ih =>
    intro lo hi
    simp only [lowerBoundSearch]
    split_ifs with h1 h2
    · simp
    · have := ih ((lo + hi) / 2 + 1) hi
      omega
    · have := ih lo ((lo + hi) / 2)
      omega

theorem lbs_spec (arr : Array ℕ) (target : ℕ)
    (hsorted : ∀ i j, i ≤ j → j < arr.size → arr[i]?.getD 0 ≤ arr[j]?.getD 0) (fuel : ℕ) :
    ∀ lo hi, lo ≤ hi → hi ≤ arr.size → (∀ i, i < lo → arr[i]?.getD 0 < target) →
      (∀ i, hi ≤ i → i < arr.size → target ≤ arr[i]?.getD 0) → hi - lo < 2 ^ fuel →
      (lowerBoundSearch arr target fuel lo hi).1 ≤ arr.size ∧
      (∀ i, i < (lowerBoundSearch arr target fuel lo hi).1 → arr[i]?.getD 0 < target) ∧
      (∀ i, (lowerBoundSearch arr target fuel lo hi).1 ≤ i → i < arr.size →
        target ≤ arr[i]?.getD 0) := by
  induction fuel with
  | zero =>
    intro lo hi hlohi hhi hlo hhi' hlt
    simp only [pow_zero] at hlt
    have : lo = hi := by omega
    subst this
    simp only [lowerBoundSearch]
    exact ⟨hhi, hlo, hhi'⟩
  | succ f ih =>
    intro lo hi hlohi hhi hlo hhi' hlt
    rw [pow_succ] at hlt
    simp only [lowerBoundSearch]
    split_ifs with h1 h2
    · have : lo = hi := by omega
      subst this
      exact ⟨hhi, hlo, hhi'⟩
    · -- arr[mid] < target: go right
      apply ih ((lo + hi) / 2 + 1) hi (by omega) hhi
      · intro i hi'
        by_cases hil : i < lo
        · exact hlo i hil
        · exact lt_of_le_of_lt (hsorted i ((lo + hi) / 2) (by omega) (by omega)) h2
      · exact hhi'
      · omega
    · apply ih lo ((lo + hi) / 2) (by omega) (by omega) hlo
      · intro i hi1 hi2
        push Not at h2
        exact le_trans h2 (hsorted ((lo + hi) / 2) i hi1 hi2)
      · omega


theorem rank_spec (Q : ℕ) (B : List ℕ) (hB : B.Pairwise (· < ·)) (a : ℕ) (ha : a < Q) :
    ((rankIndex B a).1 = none ↔ a ∈ B) ∧
    (a ∉ B → (rankIndex B a).1 =
      some ((((List.range Q).filter fun a => a ∉ B).filter (· < a)).length + 1)) ∧
    (rankIndex B a).2 ≤ B.length.log2 + 3 := by
  have hr : rankIndex B a =
      (if B[(lowerBoundSearch B.toArray a (B.length.log2 + 2) 0 B.length).1]? = some a then none
        else some (a + 1 - (lowerBoundSearch B.toArray a (B.length.log2 + 2) 0 B.length).1),
        (lowerBoundSearch B.toArray a (B.length.log2 + 2) 0 B.length).2 + 1) := rfl
  have hcount := lbs_count B.toArray a (B.length.log2 + 2) 0 B.length
  have hsorted : ∀ i j, i ≤ j → j < B.toArray.size →
      B.toArray[i]?.getD 0 ≤ B.toArray[j]?.getD 0 := by
    intro i j hij hj
    simp only [List.size_toArray] at hj
    simp only [List.getElem?_toArray]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h; exact le_refl _
    · exact le_of_lt (List.pairwise_iff_getElem.mp hB i j (by omega) hj h)
  have hfuel : B.length - 0 < 2 ^ (B.length.log2 + 2) := by
    have := @Nat.lt_log2_self B.length
    rw [pow_succ] at *
    omega
  obtain ⟨hs1, hs2, hs3⟩ := lbs_spec B.toArray a hsorted (B.length.log2 + 2) 0 B.length
    (Nat.zero_le _) (by simp) (by intro i hi; omega) (by intro i h1 h2; simp at h2; omega) hfuel
  rw [hr]
  generalize lowerBoundSearch B.toArray a (B.length.log2 + 2) 0 B.length = found
    at hcount hs1 hs2 hs3 ⊢
  obtain ⟨lb, cnt⟩ := found
  simp only at hcount hs1 hs2 hs3 ⊢
  simp only [List.size_toArray, List.getElem?_toArray] at hs1 hs2 hs3
  have key : B[lb]? = some a ↔ a ∈ B := by
    constructor
    · exact List.mem_of_getElem?
    · intro haB
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem haB
      have hli : lb ≤ i := by
        by_contra hcon
        push Not at hcon
        have := hs2 i hcon
        rw [List.getElem?_eq_getElem hi] at this
        simp at this
        omega
      have hlbn : lb < B.length := by omega
      have h3 := hs3 lb le_rfl hlbn
      rw [List.getElem?_eq_getElem hlbn] at h3 ⊢
      simp only [Option.getD_some] at h3
      have : B[lb] ≤ B[i] := by
        rcases Nat.eq_or_lt_of_le hli with h | h
        · subst h; exact le_refl _
        · exact le_of_lt (List.pairwise_iff_getElem.mp hB lb i hlbn hi h)
      congr 1
      omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases hlb : B[lb]? = some a
    · simp [hlb, key.mp hlb]
    · simp only [hlb, if_false, reduceCtorEq, false_iff]
      exact fun h => hlb (key.mpr h)
  · intro haB
    have hlb : ¬ B[lb]? = some a := fun h => haB (key.mp h)
    simp only [hlb, if_false, Option.some.injEq]
    have hfilt : (((List.range Q).filter fun x => x ∉ B).filter (· < a)).length =
        ((Finset.range a).filter (fun x => ¬ x ∈ B)).card := by
      rw [List.filter_filter]
      have : ((List.range Q).filter (fun x => decide (x < a) && decide (x ∉ B))) =
          (List.range Q).filter (fun x => decide (x < a ∧ x ∉ B)) := by
        apply List.filter_congr
        intro x _
        simp [Bool.decide_and]
      rw [this, len_filter_range]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
    have hcardB : ((Finset.range a).filter (· ∈ B)).card = lb := by
      have : (Finset.range a).filter (· ∈ B) =
          (Finset.range lb).image (fun i => B[i]?.getD 0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hxa, hxB⟩
          obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxB
          refine ⟨i, ?_, by rw [List.getElem?_eq_getElem hi]; simp [hix]⟩
          by_contra hcon
          push Not at hcon
          have := hs3 i hcon hi
          rw [List.getElem?_eq_getElem hi] at this
          simp at this
          omega
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hs2 i hi, by rw [List.getElem?_eq_getElem (by omega)]; simp⟩
      rw [this, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      simp only at hij
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hij
      simp only [Option.getD_some] at hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := List.pairwise_iff_getElem.mp hB i j (by omega) (by omega) h
        omega
      · have := List.pairwise_iff_getElem.mp hB j i (by omega) (by omega) h
        omega
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range a) (fun x => x ∈ B)
    rw [Finset.card_range] at hcard
    rw [hfilt]
    omega
  · omega

theorem log2_bound (n : ℕ) :
    (n.log2 : ℝ) ≤ log₂ ((n : ℝ) + 2) ∧ 1 ≤ log₂ ((n : ℝ) + 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (2 : ℝ) ^ n.log2 ≤ (n : ℝ) + 2 := by
    have : 2 ^ n.log2 ≤ n + 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp h)
        rw [← Nat.log2_eq_log_two] at this
        omega
    exact_mod_cast this
  unfold log₂
  constructor
  · rw [le_div_iff₀ hl2, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  · rw [le_div_iff₀ hl2, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])

end P2M_81656086

open P2M_81656086 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (B : List ℕ),
      B.Pairwise (· < ·) → (∀ a ∈ B, a < Q) →
      let G := (List.range Q).filter fun a => a ∉ B
      (∀ v : ℕ, 1 ≤ v → v ≤ G.length →
        G[v - 1]? = some (selectIndex B v).1 ∧
        ((selectIndex B v).2 : ℝ) ≤ C * (B.length + 1 : ℕ)) ∧
      (∀ a : ℕ, a < Q →
        ((rankIndex B a).1 = none ↔ a ∈ B) ∧
        (a ∉ B → (rankIndex B a).1 = some ((G.filter (· < a)).length + 1)) ∧
        ((rankIndex B a).2 : ℝ) ≤ C * log₂ (B.length + 2)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro Q B hB _hBQ G
  refine ⟨?_, ?_⟩
  · intro v hv1 hvG
    obtain ⟨h1, h2⟩ := select_spec Q B hB v hv1 hvG
    refine ⟨h1, ?_⟩
    have : ((selectIndex B v).2 : ℝ) ≤ B.length := by exact_mod_cast h2
    push_cast
    linarith
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := rank_spec Q B hB a ha
    refine ⟨h1, h2, ?_⟩
    have hlog := log2_bound B.length
    have : ((rankIndex B a).2 : ℝ) ≤ (B.length.log2 : ℝ) + 3 := by exact_mod_cast h3
    linarith [hlog.1, hlog.2]

