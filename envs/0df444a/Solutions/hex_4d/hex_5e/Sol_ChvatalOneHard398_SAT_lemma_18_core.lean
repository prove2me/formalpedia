-- Prove2me | solution 1 for ChvatalOneHard398.SAT.lemma_18_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:24:37.704873+00:00
-- url     : https://prove2.me/submissions/d30f2054-75f1-425b-bebb-c77d920511a6

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding
import Theorems.hex_b7.hex_62.Thm_ChvatalOneHard398_SAT_lemma_17
namespace ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT
def litCode (l : Literal) : ℕ := 2 * l.var + if l.pos then 1 else 0
def litDec (k : ℕ) : Literal := ⟨k / 2, decide (k % 2 = 1)⟩
theorem litDec_code (l : Literal) : litDec (litCode l) = l := by
  obtain ⟨v, p⟩ := l
  cases p <;> simp [litDec, litCode] <;> omega
theorem litCode_inj : Function.Injective litCode := by
  intro a b h
  rw [← litDec_code a, ← litDec_code b, h]
theorem orderedLiterals_eq (T : Clause) :
    orderedLiterals T = ((T.image litCode).sort (· ≤ ·)).map litDec := rfl
theorem mem_orderedLiterals (T : Clause) (l : Literal) : l ∈ orderedLiterals T ↔ l ∈ T := by
  rw [orderedLiterals_eq, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_sort, Finset.mem_image] at hk
    obtain ⟨l', hl', rfl⟩ := hk
    rwa [litDec_code]
  · intro hl
    exact ⟨litCode l, by rw [Finset.mem_sort]; exact Finset.mem_image_of_mem _ hl, litDec_code l⟩
theorem nodup_orderedLiterals (T : Clause) : (orderedLiterals T).Nodup := by
  rw [orderedLiterals_eq]
  apply List.Nodup.map_on _ (Finset.sort_nodup _ _)
  intro a ha b hb hab
  rw [Finset.mem_sort, Finset.mem_image] at ha hb
  obtain ⟨la, -, rfl⟩ := ha
  obtain ⟨lb, -, rfl⟩ := hb
  rw [litDec_code, litDec_code] at hab
  rw [hab]
theorem toFinset_orderedLiterals (T : Clause) : (orderedLiterals T).toFinset = T := by
  ext l; simp [mem_orderedLiterals]
theorem length_orderedLiterals (T : Clause) : (orderedLiterals T).length = T.card := by
  rw [← List.toFinset_card_of_nodup (nodup_orderedLiterals T), toFinset_orderedLiterals]
theorem sum_orderedLiterals {β : Type} [AddCommMonoid β] (T : Clause) (f : Literal → β) :
    ∑ l ∈ T, f l = ((orderedLiterals T).map f).sum := by
  conv_lhs => rw [← toFinset_orderedLiterals T]
  exact List.sum_toFinset f (nodup_orderedLiterals T)
theorem getElem!_mem_orderedLiterals (T : Clause) (i : ℕ) (hi : i < T.card) :
    (orderedLiterals T)[i]! ∈ T := by
  rw [← mem_orderedLiterals]
  have : i < (orderedLiterals T).length := by rw [length_orderedLiterals]; exact hi
  rw [getElem!_pos (orderedLiterals T) i this]
  exact List.getElem_mem this
theorem getElem!_inj_orderedLiterals (T : Clause) (i j : ℕ) (hi : i < T.card) (hj : j < T.card)
    (h : (orderedLiterals T)[i]! = (orderedLiterals T)[j]!) : i = j := by
  have hi' : i < (orderedLiterals T).length := by rw [length_orderedLiterals]; exact hi
  have hj' : j < (orderedLiterals T).length := by rw [length_orderedLiterals]; exact hj
  rw [getElem!_pos _ i hi', getElem!_pos _ j hj'] at h
  exact (List.Nodup.getElem_inj_iff (nodup_orderedLiterals T)).1 h
theorem exists_index_orderedLiterals (T : Clause) (l : Literal) (hl : l ∈ T) :
    ∃ i < T.card, (orderedLiterals T)[i]! = l := by
  rw [← mem_orderedLiterals, List.mem_iff_getElem] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  refine ⟨i, by rw [← length_orderedLiterals]; exact hi, getElem!_pos _ i hi⟩
def midRow (N : ℕ) (ls : List Literal) (j : ℕ) : Clause :=
  ([⟨N + j, false⟩, ls[j + 2]!, ⟨N + j + 1, true⟩] : List Literal).toFinset
def firstRow (N : ℕ) (ls : List Literal) : Clause :=
  ([ls[0]!, ls[1]!, ⟨N, true⟩] : List Literal).toFinset
def lastRow (N : ℕ) (ls : List Literal) : Clause :=
  ([⟨N + (ls.length - 4), false⟩, ls[ls.length - 2]!, ls[ls.length - 1]!] : List Literal).toFinset
theorem foldl_append_map {α β : Type} (f : α → β) (l : List α) (acc : List β) :
    l.foldl (fun r a => r ++ [f a]) acc = acc ++ l.map f := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih]
theorem splitRow_eq (N : ℕ) (T : Clause) : splitRow N T =
    if T.card ≤ 3 then (N, [T]) else
      (N + (T.card - 3), firstRow N (orderedLiterals T) ::
          ((List.range (T.card - 4)).map (midRow N (orderedLiterals T)) ++
            [lastRow N (orderedLiterals T)])) := by
  have h1 : splitRow N T =
    if (orderedLiterals T).length ≤ 3 then (N, [T]) else
      (N + (orderedLiterals T).length - 3,
        ([(orderedLiterals T)[0]!, (orderedLiterals T)[1]!, ⟨N, true⟩] : List Literal).toFinset ::
          ((List.range ((orderedLiterals T).length - 4)).map (midRow N (orderedLiterals T)) ++
          [([⟨N + ((orderedLiterals T).length - 4), false⟩, (orderedLiterals T)[(orderedLiterals T).length - 2]!,
            (orderedLiterals T)[(orderedLiterals T).length - 1]!] : List Literal).toFinset])) := by
    unfold splitRow
    simp only [Id.run, List.forIn_pure_yield_eq_foldl]
    split_ifs with h
    · rfl
    · simp only [foldl_append_map (fun a => ([⟨N + a, false⟩, (orderedLiterals T)[a + 2]!, ⟨N + a + 1, true⟩] : List Literal).toFinset)]
      rfl
  rw [h1]
  simp only [length_orderedLiterals]
  split_ifs with h
  · rfl
  · have : N + T.card - 3 = N + (T.card - 3) := by omega
    rw [this]
    simp only [firstRow, lastRow, length_orderedLiterals]
def splitList : ℕ → List Clause → ℕ × List Clause
  | N, [] => (N, [])
  | N, r :: rs => ((splitList (splitRow N r).1 rs).1, (splitRow N r).2 ++ (splitList (splitRow N r).1 rs).2)
theorem foldl_split (rs : List Clause) (N : ℕ) (acc : List Clause) :
    rs.foldl (fun (s : ℕ × List Clause) row =>
      let r := splitRow s.1 row
      (r.1, s.2 ++ r.2)) (N, acc) = ((splitList N rs).1, acc ++ (splitList N rs).2) := by
  induction rs generalizing N acc with
  | nil => simp [splitList]
  | cons r rs ih =>
    simp only [List.foldl_cons, splitList]
    rw [ih]
    simp
theorem splitExact_N (T : Formula) : (splitExact T).N = (splitList T.N T.clauses).1 := by
  simp only [splitExact, foldl_split]
theorem splitExact_clauses (T : Formula) :
    (splitExact T).clauses = (splitList T.N T.clauses).2 := by
  simp only [splitExact, foldl_split, List.nil_append]
def rowDefs (T : Clause) : List (List Literal) :=
  if T.card ≤ 3 then [] else (List.range (T.card - 3)).map (fun j => (orderedLiterals T).take (j + 2))
def defsList (rs : List Clause) : List (List Literal) := rs.flatMap rowDefs
theorem rowDefs_length (T : Clause) : (rowDefs T).length = if T.card ≤ 3 then 0 else T.card - 3 := by
  unfold rowDefs; split_ifs <;> simp
theorem splitRow_fst (N : ℕ) (T : Clause) : (splitRow N T).1 = N + (rowDefs T).length := by
  rw [splitRow_eq, rowDefs_length]; split_ifs <;> simp
theorem splitList_fst (N : ℕ) (rs : List Clause) :
    (splitList N rs).1 = N + (defsList rs).length := by
  induction rs generalizing N with
  | nil => simp [splitList, defsList]
  | cons r rs ih =>
    simp only [splitList, ih, splitRow_fst, defsList, List.flatMap_cons, List.length_append]
    simp only [defsList] at ih
    omega
theorem defsList_length_le (rs : List Clause) :
    (defsList rs).length ≤ (rs.map Finset.card).sum := by
  induction rs with
  | nil => simp [defsList]
  | cons r rs ih =>
    simp only [defsList, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    have := rowDefs_length r
    split_ifs at this <;> omega
theorem mem_defsList (rs : List Clause) (d : List Literal) (hd : d ∈ defsList rs) :
    ∃ r ∈ rs, ∃ m ≤ r.card, d = (orderedLiterals r).take m := by
  simp only [defsList, List.mem_flatMap] at hd
  obtain ⟨r, hr, hd⟩ := hd
  unfold rowDefs at hd
  split_ifs at hd with h
  · simp at hd
  · simp only [List.mem_map, List.mem_range] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    exact ⟨r, hr, j + 2, by omega, rfl⟩
end ChvatalOneHard398.SAT.L18
namespace ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT
def litV (V : ℕ → ℝ) (l : Literal) : ℝ := if l.pos then V l.var else 1 - V l.var
def rowSum (V : ℕ → ℝ) (C : Clause) : ℝ := ∑ l ∈ C, litV V l
theorem sum_map_getElem! {β : Type} [AddCommMonoid β] (f : Literal → β) (ls : List Literal) :
    (ls.map f).sum = ∑ i ∈ Finset.range ls.length, f ls[i]! := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]
    simp
theorem sum_take_map {β : Type} [AddCommMonoid β] (f : Literal → β) (ls : List Literal) (m : ℕ)
    (hm : m ≤ ls.length) : ((ls.take m).map f).sum = ∑ i ∈ Finset.range m, f ls[i]! := by
  induction ls generalizing m with
  | nil => simp at hm; subst hm; simp
  | cons a l ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, ih m (by simpa using hm),
        Finset.sum_range_succ', add_comm]
      simp
theorem sum_three (V : ℕ → ℝ) (a b c : Literal) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rowSum V ([a, b, c] : List Literal).toFinset = litV V a + litV V b + litV V c := by
  unfold rowSum
  rw [List.sum_toFinset _ (by simp [hab, hac, hbc])]
  simp; ring
theorem rowSum_eq_range (V : ℕ → ℝ) (T : Clause) :
    rowSum V T = ∑ i ∈ Finset.range T.card, litV V (orderedLiterals T)[i]! := by
  unfold rowSum
  rw [sum_orderedLiterals, sum_map_getElem!, length_orderedLiterals]
theorem lit_ne_of_var {l l' : Literal} (h : l.var ≠ l'.var) : l ≠ l' := by
  rintro rfl; exact h rfl
theorem chain_iff (a z : ℕ → ℝ) (k : ℕ) (hk : 4 ≤ k) :
    (a 0 + a 1 + z 0 = 1 ∧ (∀ j < k - 4, (1 - z j) + a (j + 2) + z (j + 1) = 1) ∧
      (1 - z (k - 4)) + a (k - 2) + a (k - 1) = 1) ↔
    (∑ i ∈ Finset.range k, a i = 1 ∧ ∀ j < k - 3, z j = 1 - ∑ i ∈ Finset.range (j + 2), a i) := by
  constructor
  · rintro ⟨h0, hj, hl⟩
    have key : ∀ j < k - 3, z j = 1 - ∑ i ∈ Finset.range (j + 2), a i := by
      intro j hj'
      induction j with
      | zero => simp [Finset.sum_range_succ]; linarith
      | succ j ih =>
        have := hj j (by omega)
        rw [show j + 1 + 2 = (j + 2) + 1 by ring, Finset.sum_range_succ]
        have := ih (by omega)
        linarith
    refine ⟨?_, key⟩
    have h1 := key (k - 4) (by omega)
    have e : k = (k - 4 + 2) + 1 + 1 := by omega
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ]
    have e2 : k - 4 + 2 = k - 2 := by omega
    have e3 : k - 4 + 2 + 1 = k - 1 := by omega
    rw [e2] at h1 ⊢; rw [e3]
    linarith
  · rintro ⟨hs, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · have := hz 0 (by omega); simp [Finset.sum_range_succ] at this; linarith
    · intro j hj
      have h1 := hz j (by omega)
      have h2 := hz (j + 1) (by omega)
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Finset.sum_range_succ] at h2
      linarith
    · have h1 := hz (k - 4) (by omega)
      have e : k = (k - 4 + 2) + 1 + 1 := by omega
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ] at hs
      have e2 : k - 4 + 2 = k - 2 := by omega
      have e3 : k - 4 + 2 + 1 = k - 1 := by omega
      rw [e2] at h1 hs; rw [e3] at hs
      linarith
theorem splitRow_sem (V : ℕ → ℝ) (T : Clause) (N : ℕ) (hv : ∀ l ∈ T, l.var < N) :
    (∀ C ∈ (splitRow N T).2, rowSum V C = 1) ↔
      (rowSum V T = 1 ∧ ∀ i (hi : i < (rowDefs T).length),
        V (N + i) = 1 - (((rowDefs T)[i]'hi).map (litV V)).sum) := by
  rw [splitRow_eq]
  split_ifs with hk
  · simp [rowDefs, hk]
  · push Not at hk
    set ls := orderedLiterals T with hls
    set k := T.card with hkk
    have hvar : ∀ i < k, (ls[i]!).var < N := fun i hi => hv _ (getElem!_mem_orderedLiterals T i hi)
    have hinj : ∀ i < k, ∀ j < k, i ≠ j → ls[i]! ≠ ls[j]! :=
      fun i hi j hj hij h => hij (getElem!_inj_orderedLiterals T i j hi hj h)
    have e1 : rowSum V (firstRow N ls) = litV V ls[0]! + litV V ls[1]! + V N := by
      unfold firstRow
      rw [sum_three]
      · simp [litV]
      · exact hinj 0 (by omega) 1 (by omega) (by omega)
      · exact lit_ne_of_var (Nat.ne_of_lt (hvar 0 (by omega)))
      · exact lit_ne_of_var (Nat.ne_of_lt (hvar 1 (by omega)))
    have e2 : ∀ j < k - 4, rowSum V (midRow N ls j) =
        (1 - V (N + j)) + litV V ls[j + 2]! + V (N + j + 1) := by
      intro j hj
      unfold midRow
      rw [sum_three]
      · simp [litV]
      · exact lit_ne_of_var (by have := hvar (j + 2) (by omega); show N + j ≠ _; omega)
      · intro h; simp at h
      · exact lit_ne_of_var (by have := hvar (j + 2) (by omega); show _ ≠ N + j + 1; omega)
    have hlen : ls.length = k := length_orderedLiterals T
    have e3 : rowSum V (lastRow N ls) =
        (1 - V (N + (k - 4))) + litV V ls[k - 2]! + litV V ls[k - 1]! := by
      unfold lastRow
      rw [hlen, sum_three]
      · simp [litV]
      · exact lit_ne_of_var (by have := hvar (k - 2) (by omega); show N + (k - 4) ≠ _; omega)
      · exact lit_ne_of_var (by have := hvar (k - 1) (by omega); show N + (k - 4) ≠ _; omega)
      · exact hinj _ (by omega) _ (by omega) (by omega)
    have hall : (∀ C ∈ firstRow N ls :: ((List.range (k - 4)).map (midRow N ls) ++ [lastRow N ls]),
        rowSum V C = 1) ↔ (rowSum V (firstRow N ls) = 1 ∧
          (∀ j < k - 4, rowSum V (midRow N ls j) = 1) ∧ rowSum V (lastRow N ls) = 1) := by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false]
      constructor
      · intro h
        exact ⟨h _ (Or.inl rfl), fun j hj => h _ (Or.inr (Or.inl ⟨j, hj, rfl⟩)), h _ (Or.inr (Or.inr rfl))⟩
      · rintro ⟨h1, h2, h3⟩ C hC
        rcases hC with rfl | ⟨j, hj, rfl⟩ | rfl
        · exact h1
        · exact h2 j hj
        · exact h3
    rw [hall, e1, e3]
    have hmid : (∀ j < k - 4, rowSum V (midRow N ls j) = 1) ↔
        ∀ j < k - 4, (1 - V (N + j)) + litV V ls[j + 2]! + V (N + j + 1) = 1 := by
      constructor
      · intro h j hj; rw [← e2 j hj]; exact h j hj
      · intro h j hj; rw [e2 j hj]; exact h j hj
    rw [hmid]
    have := chain_iff (fun i => litV V ls[i]!) (fun j => V (N + j)) k hk
    simp only [Nat.add_zero, ← add_assoc] at this
    rw [this, rowSum_eq_range]
    have hdl : (rowDefs T).length = k - 3 := by rw [rowDefs_length]; simp [← hkk]; omega
    constructor
    · rintro ⟨hs, hz⟩
      refine ⟨hs, fun i hi => ?_⟩
      have hi' : i < k - 3 := by rw [← hdl]; exact hi
      have hd : (rowDefs T)[i]'hi = ls.take (i + 2) := by
        simp only [rowDefs, show ¬ T.card ≤ 3 by omega, if_false]
        simp [hls]
      rw [hd, sum_take_map _ _ _ (by omega), hz i hi']
    · rintro ⟨hs, hz⟩
      refine ⟨hs, fun i hi' => ?_⟩
      have hi : i < (rowDefs T).length := by rw [hdl]; exact hi'
      have hd : (rowDefs T)[i]'hi = ls.take (i + 2) := by
        simp only [rowDefs, show ¬ T.card ≤ 3 by omega, if_false]
        simp [hls]
      have := hz i hi
      rw [hd, sum_take_map _ _ _ (by omega)] at this
      exact this
theorem splitList_sem (V : ℕ → ℝ) (rs : List Clause) (N : ℕ) (hv : ∀ r ∈ rs, ∀ l ∈ r, l.var < N) :
    (∀ C ∈ (splitList N rs).2, rowSum V C = 1) ↔
      ((∀ r ∈ rs, rowSum V r = 1) ∧ ∀ i (hi : i < (defsList rs).length),
        V (N + i) = 1 - (((defsList rs)[i]'hi).map (litV V)).sum) := by
  induction rs generalizing N with
  | nil => simp [splitList, defsList]
  | cons r rs ih =>
    have hr := splitRow_sem V r N (hv r (by simp))
    have hrs := ih (splitRow N r).1 (by
      intro r' hr' l hl
      rw [splitRow_fst]
      have := hv r' (by simp [hr']) l hl
      omega)
    simp only [splitList, List.mem_append, List.mem_cons]
    have hdl : defsList (r :: rs) = rowDefs r ++ defsList rs := by simp [defsList]
    constructor
    · intro h
      have h1 := hr.1 (fun C hC => h C (Or.inl hC))
      have h2 := hrs.1 (fun C hC => h C (Or.inr hC))
      refine ⟨fun r' hr' => ?_, fun i hi => ?_⟩
      · rcases hr' with rfl | hr'
        · exact h1.1
        · exact h2.1 r' hr'
      · simp only [hdl, List.length_append] at hi
        by_cases hi1 : i < (rowDefs r).length
        · have := h1.2 i hi1
          simp only [hdl]
          rw [List.getElem_append_left hi1]
          exact this
        · have hi2 : i - (rowDefs r).length < (defsList rs).length := by omega
          have := h2.2 _ hi2
          simp only [hdl]
          rw [List.getElem_append_right (by omega)]
          rw [splitRow_fst] at this
          rw [show N + i = N + (rowDefs r).length + (i - (rowDefs r).length) by omega]
          exact this
    · rintro ⟨h1, h2⟩ C hC
      rcases hC with hC | hC
      · refine hr.2 ⟨h1 r (Or.inl rfl), fun i hi => ?_⟩ C hC
        have := h2 i (by rw [hdl, List.length_append]; omega)
        simp only [hdl] at this
        rw [List.getElem_append_left hi] at this
        exact this
      · refine hrs.2 ⟨fun r' hr' => h1 r' (Or.inr hr'), fun i hi => ?_⟩ C hC
        have := h2 ((rowDefs r).length + i) (by rw [hdl, List.length_append]; omega)
        simp only [hdl] at this
        rw [List.getElem_append_right (by omega)] at this
        simp only [Nat.add_sub_cancel_left] at this
        rw [splitRow_fst, add_assoc]
        exact this
end ChvatalOneHard398.SAT.L18
namespace ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT CombOpt.ChvatalRank Matrix
theorem splitRow_wf (T : Clause) (N : ℕ) (hne : T.Nonempty) (hv : ∀ l ∈ T, l.var < N) :
    ∀ C ∈ (splitRow N T).2, C.Nonempty ∧ C.card ≤ 3 ∧ ∀ l ∈ C, l.var < (splitRow N T).1 := by
  rw [splitRow_eq]
  split_ifs with hk
  · simp only [List.mem_singleton]
    rintro C rfl
    exact ⟨hne, hk, hv⟩
  · push Not at hk
    set ls := orderedLiterals T
    set k := T.card with hkk
    have hvar : ∀ i < k, (ls[i]!).var < N := fun i hi => hv _ (getElem!_mem_orderedLiterals T i hi)
    have h3 : ∀ a b c : Literal, ([a, b, c] : List Literal).toFinset.Nonempty ∧
        ([a, b, c] : List Literal).toFinset.card ≤ 3 := fun a b c =>
      ⟨⟨a, by simp⟩, (List.toFinset_card_le _).trans (by simp)⟩
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false]
    rintro C (rfl | ⟨j, hj, rfl⟩ | rfl)
    · refine ⟨(h3 _ _ _).1, (h3 _ _ _).2, ?_⟩
      intro l hl
      simp only [firstRow, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · have := hvar 0 (by omega); omega
      · have := hvar 1 (by omega); omega
      · show N < N + (k - 3); omega
    · refine ⟨(h3 _ _ _).1, (h3 _ _ _).2, ?_⟩
      intro l hl
      simp only [midRow, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · show N + j < N + (k - 3); omega
      · have := hvar (j + 2) (by omega); omega
      · show N + j + 1 < N + (k - 3); omega
    · refine ⟨(h3 _ _ _).1, (h3 _ _ _).2, ?_⟩
      intro l hl
      have hlen : ls.length = k := length_orderedLiterals T
      simp only [lastRow, hlen, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · show N + (k - 4) < N + (k - 3); omega
      · have := hvar (k - 2) (by omega); omega
      · have := hvar (k - 1) (by omega); omega
theorem splitList_wf (rs : List Clause) (N : ℕ) (hv : ∀ r ∈ rs, r.Nonempty ∧ ∀ l ∈ r, l.var < N) :
    ∀ C ∈ (splitList N rs).2, C.Nonempty ∧ C.card ≤ 3 ∧ ∀ l ∈ C, l.var < (splitList N rs).1 := by
  induction rs generalizing N with
  | nil => simp [splitList]
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hrs := ih (splitRow N r).1 (by
      intro r' hr'
      refine ⟨(hv r' (by simp [hr'])).1, fun l hl => ?_⟩
      rw [splitRow_fst]
      have := (hv r' (by simp [hr'])).2 l hl
      omega)
    simp only [splitList, List.mem_append]
    rintro C (hC | hC)
    · obtain ⟨h1, h2, h3⟩ := splitRow_wf r N hr.1 hr.2 C hC
      refine ⟨h1, h2, fun l hl => ?_⟩
      have := h3 l hl
      rw [splitList_fst]
      omega
    · exact hrs C hC
theorem negLit_inj {l l' : Literal} (h : negLit l = negLit l') : l = l' := by
  obtain ⟨v, p⟩ := l; obtain ⟨v', p'⟩ := l'
  simp only [negLit, JohnsonApprox.Shared.Literal.neg, JohnsonApprox.Shared.Literal.mk.injEq,
    Bool.not_inj_iff] at h
  rw [h.1, h.2]
theorem mem_rowClauses (C D : Clause) (hD : D ∈ rowClauses C) :
    D = C ∨ ∃ l ∈ C, ∃ l' ∈ C, l ≠ l' ∧ D = ([negLit l, negLit l'] : List Literal).toFinset := by
  simp only [rowClauses, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq] at hD
  rcases hD with rfl | ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
  · exact Or.inl rfl
  · right
    rw [length_orderedLiterals] at hi hj
    refine ⟨_, getElem!_mem_orderedLiterals C i hi, _, getElem!_mem_orderedLiterals C j hj, ?_, rfl⟩
    intro h
    have := getElem!_inj_orderedLiterals C i j hi hj h
    omega
theorem pair_mem_rowClauses (C : Clause) (l l' : Literal) (hl : l ∈ C) (hl' : l' ∈ C) (hne : l ≠ l') :
    ([negLit l, negLit l'] : List Literal).toFinset ∈ rowClauses C ∨
      ([negLit l', negLit l] : List Literal).toFinset ∈ rowClauses C := by
  obtain ⟨i, hi, rfl⟩ := exists_index_orderedLiterals C l hl
  obtain ⟨j, hj, rfl⟩ := exists_index_orderedLiterals C l' hl'
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  simp only [rowClauses, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq, length_orderedLiterals]
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · left; right; exact ⟨i, hi, j, ⟨hj, h⟩, rfl⟩
  · right; right; exact ⟨j, hj, i, ⟨hi, h⟩, rfl⟩
theorem self_mem_rowClauses (C : Clause) : C ∈ rowClauses C := by
  simp [rowClauses]
theorem literalValue_negLit {M : ℕ} (y : Fin M → ℝ) (l : Literal) (hl : l.var < M) :
    literalValue y (negLit l) = 1 - literalValue y l := by
  obtain ⟨v, p⟩ := l
  cases p <;> simp [literalValue, negLit, JohnsonApprox.Shared.Literal.neg, hl]
theorem literalValue_box {M : ℕ} (y : Fin M → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (l : Literal) :
    0 ≤ literalValue y l ∧ literalValue y l ≤ 1 := by
  unfold literalValue
  split_ifs with h1 h2
  · exact hy _
  · constructor <;> linarith [(hy ⟨l.var, h1⟩).1, (hy ⟨l.var, h1⟩).2]
  · simp
theorem pair_sum {M : ℕ} (y : Fin M → ℝ) (l l' : Literal) (hl : l.var < M) (hl' : l'.var < M)
    (hne : l ≠ l') : ∑ m ∈ ([negLit l, negLit l'] : List Literal).toFinset, literalValue y m =
      (1 - literalValue y l) + (1 - literalValue y l') := by
  rw [List.sum_toFinset _ (by simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true]; exact fun h => hne (negLit_inj h))]
  simp [literalValue_negLit y l hl, literalValue_negLit y l' hl']
theorem two_le_sum {M : ℕ} (y : Fin M → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (C : Clause)
    (l l' : Literal) (hl : l ∈ C) (hl' : l' ∈ C) (hne : l ≠ l') :
    literalValue y l + literalValue y l' ≤ ∑ m ∈ C, literalValue y m := by
  have hsub : ({l, l'} : Finset Literal) ⊆ C := by
    intro m hm; simp at hm; rcases hm with rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun m => literalValue y m) (fun m _ _ => (literalValue_box y hy m).1)
  rwa [Finset.sum_pair hne] at this
theorem rowClauses_pairwise {M : ℕ} (y : Fin M → ℝ) (C : Clause) (hv : ∀ l ∈ C, l.var < M)
    (hD : ∀ D ∈ rowClauses C, 1 ≤ ∑ m ∈ D, literalValue y m)
    (l l' : Literal) (hl : l ∈ C) (hl' : l' ∈ C) (hne : l ≠ l') :
    literalValue y l + literalValue y l' ≤ 1 := by
  rcases pair_mem_rowClauses C l l' hl hl' hne with h | h
  · have := hD _ h
    rw [pair_sum y l l' (hv l hl) (hv l' hl') hne] at this
    linarith
  · have := hD _ h
    rw [pair_sum y l' l (hv l' hl') (hv l hl) (Ne.symm hne)] at this
    linarith
theorem rowClauses_le {M : ℕ} (y : Fin M → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (C : Clause)
    (hv : ∀ l ∈ C, l.var < M) (hc : C.card ≤ 3)
    (hD : ∀ D ∈ rowClauses C, 1 ≤ ∑ m ∈ D, literalValue y m) :
    2 * ∑ m ∈ C, literalValue y m ≤ 3 := by
  have hp := rowClauses_pairwise y C hv hD
  have hb := literalValue_box y hy
  interval_cases h : C.card
  · rw [Finset.card_eq_zero] at h; subst h; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    simp; linarith [hb a]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hab]
    have := hp a b (by simp) (by simp) hab
    linarith
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    have := hp a b (by simp) (by simp) hab
    have := hp a c (by simp) (by simp) hac
    have := hp b c (by simp) (by simp) hbc
    linarith
theorem rowClauses_of_eq {M : ℕ} (y : Fin M → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (C : Clause)
    (hv : ∀ l ∈ C, l.var < M) (hC : ∑ m ∈ C, literalValue y m = 1) :
    ∀ D ∈ rowClauses C, 1 ≤ ∑ m ∈ D, literalValue y m := by
  intro D hD
  rcases mem_rowClauses C D hD with rfl | ⟨l, hl, l', hl', hne, rfl⟩
  · rw [hC]
  · rw [pair_sum y l l' (hv l hl) (hv l' hl') hne]
    have := two_le_sum y hy C l l' hl hl' hne
    linarith
theorem literalValue_01 {M : ℕ} (y : Fin M → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hI : IsIntegralVector y) (l : Literal) : literalValue y l = 0 ∨ literalValue y l = 1 := by
  have h01 : ∀ i, y i = 0 ∨ y i = 1 := by
    intro i
    obtain ⟨k, hk⟩ := hI i
    have h1 := (hy i).1; have h2 := (hy i).2
    rw [hk] at h1 h2
    have : (0 : ℤ) ≤ k := by exact_mod_cast h1
    have : k ≤ (1 : ℤ) := by exact_mod_cast h2
    interval_cases k <;> simp [hk]
  unfold literalValue
  split_ifs with h1 h2
  · exact h01 _
  · rcases h01 ⟨l.var, h1⟩ with h | h <;> rw [h] <;> norm_num
  · left; rfl
theorem rowClauses_integral {M : ℕ} (y : Fin M → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hI : IsIntegralVector y) (C : Clause) (hv : ∀ l ∈ C, l.var < M)
    (hD : ∀ D ∈ rowClauses C, 1 ≤ ∑ m ∈ D, literalValue y m) :
    ∑ m ∈ C, literalValue y m = 1 := by
  have h01 := literalValue_01 y hy hI
  have hsum : ∑ m ∈ C, literalValue y m = ((C.filter fun m => literalValue y m = 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases h01 m with h | h <;> simp [h]
  have hle : (C.filter fun m => literalValue y m = 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hne
    have := rowClauses_pairwise y C hv hD a b ha.1 hb.1 hne
    rw [ha.2, hb.2] at this
    norm_num at this
  have hge := hD C (self_mem_rowClauses C)
  rw [hsum] at hge ⊢
  have : ((C.filter fun m => literalValue y m = 1).card : ℝ) ≤ 1 := by exact_mod_cast hle
  linarith
theorem lit_affine {M : ℕ} (l : Literal) :
    ∃ c : Fin M → ℤ, ∃ κ : ℤ, ∀ y : Fin M → ℝ, literalValue y l = ∑ j, (c j : ℝ) * y j + κ := by
  by_cases h : l.var < M
  · by_cases hp : l.pos
    · refine ⟨Pi.single ⟨l.var, h⟩ 1, 0, fun y => ?_⟩
      have := single_dotProduct (v := y) (1 : ℝ) ⟨l.var, h⟩
      simp only [dotProduct] at this
      simp only [literalValue, h, hp, dif_pos, if_true, Int.cast_zero, add_zero]
      rw [← one_mul (y _), ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨l.var, h⟩
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    · refine ⟨Pi.single ⟨l.var, h⟩ (-1), 1, fun y => ?_⟩
      have := single_dotProduct (v := y) (-1 : ℝ) (⟨l.var, h⟩ : Fin M)
      simp only [dotProduct] at this
      simp only [literalValue, h, hp, dif_pos, if_false, Int.cast_one, Bool.false_eq_true]
      have e : ∑ j, (((Pi.single (⟨l.var, h⟩ : Fin M) (-1 : ℤ) : Fin M → ℤ) j : ℤ) : ℝ) * y j =
          ∑ j, (Pi.single (⟨l.var, h⟩ : Fin M) (-1 : ℝ) : Fin M → ℝ) j * y j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = ⟨l.var, h⟩
        · subst hj; simp
        · simp [Pi.single_apply, hj]
      rw [e, this]; ring
  · refine ⟨0, 0, fun y => ?_⟩
    simp [literalValue, h]
theorem clause_affine {M : ℕ} (C : Clause) :
    ∃ c : Fin M → ℤ, ∃ κ : ℤ, ∀ y : Fin M → ℝ,
      ∑ l ∈ C, literalValue y l = ∑ j, (c j : ℝ) * y j + κ := by
  induction C using Finset.induction_on with
  | empty => exact ⟨0, 0, fun y => by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, κ, hc⟩ := ih
    obtain ⟨c', κ', hc'⟩ := lit_affine (M := M) a
    refine ⟨c' + c, κ' + κ, fun y => ?_⟩
    rw [Finset.sum_insert ha, hc, hc']
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    ring
theorem list_affine {M : ℕ} (d : List Literal) :
    ∃ c : Fin M → ℤ, ∃ κ : ℤ, ∀ y : Fin M → ℝ,
      1 - (d.map (literalValue y)).sum = ∑ j, (c j : ℝ) * y j + κ := by
  induction d with
  | nil => exact ⟨0, 1, fun y => by simp⟩
  | cons a d ih =>
    obtain ⟨c, κ, hc⟩ := ih
    obtain ⟨c', κ', hc'⟩ := lit_affine (M := M) a
    refine ⟨c - c', κ - κ', fun y => ?_⟩
    have := hc y
    simp only [List.map_cons, List.sum_cons, hc', Pi.sub_apply, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib] at this ⊢
    linarith
theorem clauses_affine {M : ℕ} (Cs : List Clause) :
    ∃ c : Fin M → ℤ, ∃ κ : ℤ, ∀ y : Fin M → ℝ,
      (Cs.map fun C => ∑ l ∈ C, literalValue y l - 1).sum = ∑ j, (c j : ℝ) * y j + κ := by
  induction Cs with
  | nil => exact ⟨0, 0, fun y => by simp⟩
  | cons C Cs ih =>
    obtain ⟨c, κ, hc⟩ := ih
    obtain ⟨c', κ', hc'⟩ := clause_affine (M := M) C
    refine ⟨c' + c, κ' - 1 + κ, fun y => ?_⟩
    simp only [List.map_cons, List.sum_cons, hc, hc', Pi.add_apply, Int.cast_add, Int.cast_sub,
      Int.cast_one, add_mul, Finset.sum_add_distrib]
    ring
end ChvatalOneHard398.SAT.L18
namespace ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT CombOpt.ChvatalRank Matrix
theorem dot_integral {M : ℕ} {c x : Fin M → ℝ} (hc : IsIntegralVector c) (hx : IsIntegralVector x) :
    ∃ z : ℤ, c ⬝ᵥ x = z := by
  choose cz hcz using hc
  choose xz hxz using hx
  refine ⟨∑ i, cz i * xz i, ?_⟩
  simp [dotProduct, hcz, hxz]
theorem chvatalClosure_convex {M : ℕ} {R : Set (Fin M → ℝ)} (hR : Convex ℝ R) :
    Convex ℝ (chvatalClosure R) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hR hx.1 hy.1 ha hb hab, fun c t hct => ?_⟩
  have h1 := hx.2 c t hct
  have h2 := hy.2 c t hct
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  have : t = a * t + b * t := by rw [← add_mul, hab, one_mul]
  linarith
theorem integerHull_subset_closure {M : ℕ} {R : Set (Fin M → ℝ)} (hR : Convex ℝ R) :
    integerHull R ⊆ chvatalClosure R := by
  apply convexHull_min _ (chvatalClosure_convex hR)
  rintro x ⟨hxR, hxI⟩
  refine ⟨hxR, ?_⟩
  rintro c t ⟨hc, d, hv, rfl⟩
  obtain ⟨z, hz⟩ := dot_integral hc hxI
  rw [hz]
  exact_mod_cast Int.le_floor.2 (by rw [← hz]; exact hv x hxR)
theorem closure_face {M : ℕ} (R : Set (Fin M → ℝ)) (hR : IsCompact R) (W : Fin M → ℝ)
    (hW : IsIntegralVector W) (L : ℤ) (hL : ∀ y ∈ R, (L : ℝ) ≤ W ⬝ᵥ y) :
    chvatalClosure R ∩ {y | W ⬝ᵥ y = L} ⊆ chvatalClosure (R ∩ {y | W ⬝ᵥ y = L}) := by
  rintro x ⟨⟨hxR, hcut⟩, hxW⟩
  refine ⟨⟨hxR, hxW⟩, ?_⟩
  rintro c t ⟨hc, d, hv, rfl⟩
  set d2 : ℝ := (d + ⌊d⌋ + 1) / 2 with hd2
  have hf1 := Int.floor_le d
  have hf2 := Int.lt_floor_add_one d
  have hdd : d < d2 := by rw [hd2]; linarith
  have hfl : ⌊d2⌋ = ⌊d⌋ := by
    rw [Int.floor_eq_iff]; constructor <;> rw [hd2] <;> linarith
  have hcont : Continuous fun y : Fin M → ℝ => c ⬝ᵥ y := by fun_prop
  have hcontW : Continuous fun y : Fin M → ℝ => W ⬝ᵥ y := by fun_prop
  set K := R ∩ {y | d2 ≤ c ⬝ᵥ y} with hKdef
  have hKc : IsCompact K := hR.inter_right (isClosed_le continuous_const hcont)
  rcases K.eq_empty_or_nonempty with hK | hK
  · have hval : IsValid R c d2 := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have : y ∈ K := ⟨hy, hlt.le⟩
      rw [hK] at this; exact this
    have := hcut c (⌊d2⌋ : ℤ) ⟨hc, d2, hval, rfl⟩
    rw [hfl] at this; exact this
  · obtain ⟨y0, hy0K, hy0⟩ := hKc.exists_isMinOn hK hcontW.continuousOn
    obtain ⟨y1, hy1K, hy1⟩ := hKc.exists_isMaxOn hK hcont.continuousOn
    set δ := W ⬝ᵥ y0 - L with hδ
    have hδpos : 0 < δ := by
      rcases (hL y0 hy0K.1).lt_or_eq with h | h
      · rw [hδ]; linarith
      · exfalso
        have := hv y0 ⟨hy0K.1, h.symm⟩
        have h3 : d2 ≤ c ⬝ᵥ y0 := hy0K.2
        linarith
    set Mx := c ⬝ᵥ y1 - d2 with hMx
    set lam : ℕ := ⌈Mx / δ⌉₊ with hlam
    have hlam1 : Mx ≤ (lam : ℝ) * δ := by
      have := Nat.le_ceil (Mx / δ)
      rw [div_le_iff₀ hδpos] at this
      exact this
    have hlam0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
    have hc' : IsIntegralVector (c - (lam : ℝ) • W) := by
      intro i
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b, hb⟩ := hW i
      exact ⟨a - lam * b, by simp [ha, hb]⟩
    have hval : IsValid R (c - (lam : ℝ) • W) (d2 - (lam : ℝ) * L) := by
      intro y hy
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have hWy := hL y hy
      by_cases hyK : d2 ≤ c ⬝ᵥ y
      · have h1 : c ⬝ᵥ y ≤ c ⬝ᵥ y1 := hy1 ⟨hy, hyK⟩
        have h2 : W ⬝ᵥ y0 ≤ W ⬝ᵥ y := hy0 ⟨hy, hyK⟩
        have : (lam : ℝ) * δ ≤ (lam : ℝ) * (W ⬝ᵥ y - L) :=
          mul_le_mul_of_nonneg_left (by rw [hδ]; linarith) hlam0
        nlinarith
      · push Not at hyK
        have : 0 ≤ (lam : ℝ) * (W ⬝ᵥ y - L) := mul_nonneg hlam0 (by linarith)
        nlinarith
    have := hcut _ _ ⟨hc', _, hval, rfl⟩
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hxW] at this
    have hfl2 : ⌊d2 - (lam : ℝ) * L⌋ = ⌊d2⌋ - (lam : ℤ) * L := by
      rw [← Int.floor_sub_intCast]; push_cast; ring_nf
    rw [hfl2, hfl] at this
    push_cast at this
    linarith
def castMap {m m' : ℕ} (h : m = m') (y : Fin m → ℝ) : Fin m' → ℝ := fun v => y (Fin.cast h.symm v)
theorem castMap_rfl {m : ℕ} : castMap (rfl : m = m) = id := by
  funext y v; simp [castMap]
theorem closure_castMap {m m' : ℕ} (h : m = m') (P : Set (Fin m → ℝ)) :
    chvatalClosure (castMap h '' P) = castMap h '' chvatalClosure P := by
  subst h; simp [castMap_rfl]
theorem hull_castMap {m m' : ℕ} (h : m = m') (P : Set (Fin m → ℝ)) :
    integerHull (castMap h '' P) = castMap h '' integerHull P := by
  subst h; simp [castMap_rfl]
theorem polyhedron_convex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (RobustToDynamics.polyhedron A b) := by
  intro x hx y hy a c ha hc hac
  simp only [RobustToDynamics.polyhedron, Set.mem_setOf_eq, Pi.le_def] at *
  intro i
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left (hx i) ha
  have := mul_le_mul_of_nonneg_left (hy i) hc
  have : b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
  linarith
theorem polyhedron_closed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (RobustToDynamics.polyhedron A b) :=
  isClosed_le (Continuous.matrix_mulVec continuous_const continuous_id) continuous_const
theorem rational_convex {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolyhedron P) : Convex ℝ P := by
  obtain ⟨m, A, b, rfl⟩ := hP; exact polyhedron_convex _ _
theorem rational_closed {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolyhedron P) : IsClosed P := by
  obtain ⟨m, A, b, rfl⟩ := hP; exact polyhedron_closed _ _
theorem rational_inter_halfspace {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolyhedron P)
    (w : Fin n → ℚ) (l : ℚ) :
    IsRationalPolyhedron (P ∩ {y | ∑ j, (w j : ℝ) * y j ≤ l}) := by
  obtain ⟨m, A, b, rfl⟩ := hP
  refine ⟨m + 1, Fin.cons w A, Fin.cons l b, ?_⟩
  ext y
  simp only [RobustToDynamics.polyhedron, Set.mem_inter_iff, Set.mem_setOf_eq, Pi.le_def,
    Fin.forall_fin_succ, mulVec, dotProduct, Matrix.map_apply, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
theorem rational_preimage {n m : ℕ} (ψ : (Fin n → ℝ) → (Fin m → ℝ))
    (hψ : ∀ v, ∃ g : Fin n → ℚ, ∃ e : ℚ, ∀ x, ψ x v = ∑ j, (g j : ℝ) * x j + e)
    {P : Set (Fin m → ℝ)} (hP : IsRationalPolyhedron P) : IsRationalPolyhedron {x | ψ x ∈ P} := by
  choose G e hG using hψ
  obtain ⟨k, A, b, rfl⟩ := hP
  refine ⟨k, Matrix.of fun i j => ∑ v, A i v * G v j, fun i => b i - ∑ v, A i v * e v, ?_⟩
  ext x
  simp only [RobustToDynamics.polyhedron, Set.mem_setOf_eq, Pi.le_def, mulVec, dotProduct,
    Matrix.map_apply]
  refine forall_congr' fun i => ?_
  have : ∑ v, (A i v : ℝ) * ψ x v =
      ∑ j, ((∑ v, A i v * G v j : ℚ) : ℝ) * x j + ((∑ v, A i v * e v : ℚ) : ℝ) := by
    simp only [hG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    push_cast
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
  rw [this]
  simp only [Matrix.of_apply]
  push_cast
  constructor <;> intro h <;> linarith
theorem compact_of_box {n : ℕ} {R : Set (Fin n → ℝ)} (hR : IsClosed R)
    (hbox : ∀ y ∈ R, ∀ i, 0 ≤ y i ∧ y i ≤ 1) : IsCompact R := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)) hR ?_
  intro y hy
  exact ⟨fun i => (hbox y hy i).1, fun i => (hbox y hy i).2⟩
end ChvatalOneHard398.SAT.L18
namespace ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT CombOpt.ChvatalRank Matrix
noncomputable def ext {M : ℕ} (y : Fin M → ℝ) (v : ℕ) : ℝ := if h : v < M then y ⟨v, h⟩ else 0
theorem literalValue_ext {M : ℕ} (y : Fin M → ℝ) (l : Literal) (hl : l.var < M) :
    literalValue y l = litV (ext y) l := by
  simp [literalValue, litV, ext, hl]
theorem list_nonneg_eq_zero (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) (hs : l.sum = 0) : ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons] at h hs ⊢
    have h2 : 0 ≤ l.sum := List.sum_nonneg h.2
    refine ⟨by linarith [h.1], ih h.2 (by linarith [h.1])⟩
section
variable (T : Formula)
theorem U_N : (splitExact T).N = T.N + (defsList T.clauses).length := by
  rw [splitExact_N, splitList_fst]
theorem le_UN : T.N ≤ (splitExact T).N := by rw [U_N]; omega
noncomputable def restr (y : Fin (splitExact T).N → ℝ) : Fin T.N → ℝ :=
  fun i => y ⟨i, lt_of_lt_of_le i.2 (le_UN T)⟩
noncomputable def newVal (x : Fin T.N → ℝ) (i : ℕ) : ℝ :=
  1 - (((defsList T.clauses)[i]!).map (literalValue x)).sum
noncomputable def psi (x : Fin T.N → ℝ) : Fin (splitExact T).N → ℝ :=
  fun v => if h : v.val < T.N then x ⟨v, h⟩ else newVal T x (v.val - T.N)
theorem restr_psi (x : Fin T.N → ℝ) : restr T (psi T x) = x := by
  funext i; simp [restr, psi, i.2]
theorem psi_injective : Function.Injective (psi T) := fun a b h => by
  rw [← restr_psi T a, h, restr_psi]
variable {T}
theorem defs_var (hT : T.WellFormed) : ∀ d ∈ defsList T.clauses, ∀ l ∈ d, l.var < T.N := by
  intro d hd l hl
  obtain ⟨r, hr, m, -, rfl⟩ := mem_defsList _ d hd
  have := List.mem_of_mem_take hl
  rw [mem_orderedLiterals] at this
  exact (hT r hr).2 l this
theorem litV_ext_restr (y : Fin (splitExact T).N → ℝ) (l : Literal) (hl : l.var < T.N) :
    litV (ext y) l = literalValue (restr T y) l := by
  simp [litV, ext, literalValue, restr, hl, lt_of_lt_of_le hl (le_UN T)]
theorem U_wf (hT : T.WellFormed) : ∀ C ∈ (splitExact T).clauses,
    C.Nonempty ∧ C.card ≤ 3 ∧ ∀ l ∈ C, l.var < (splitExact T).N := by
  rw [splitExact_clauses, splitExact_N]
  exact splitList_wf _ _ (fun r hr => hT r hr)
theorem eqs_iff (hT : T.WellFormed) (y : Fin (splitExact T).N → ℝ) :
    (∀ C ∈ (splitExact T).clauses, ∑ l ∈ C, literalValue y l = 1) ↔
      ((∀ r ∈ T.clauses, ∑ l ∈ r, literalValue (restr T y) l = 1) ∧ y = psi T (restr T y)) := by
  have hwf := U_wf hT
  have step1 : (∀ C ∈ (splitExact T).clauses, ∑ l ∈ C, literalValue y l = 1) ↔
      ∀ C ∈ (splitList T.N T.clauses).2, rowSum (ext y) C = 1 := by
    rw [← splitExact_clauses]
    refine forall₂_congr fun C hC => ?_
    rw [rowSum, Finset.sum_congr rfl fun l hl => literalValue_ext y l ((hwf C hC).2.2 l hl)]
  rw [step1, splitList_sem (ext y) T.clauses T.N (fun r hr => (hT r hr).2)]
  have hrows : (∀ r ∈ T.clauses, rowSum (ext y) r = 1) ↔
      ∀ r ∈ T.clauses, ∑ l ∈ r, literalValue (restr T y) l = 1 := by
    refine forall₂_congr fun r hr => ?_
    rw [rowSum, Finset.sum_congr rfl fun l hl => litV_ext_restr y l ((hT r hr).2 l hl)]
  rw [hrows]
  refine and_congr_right fun _ => ?_
  have hD := U_N T
  have hdefs : ∀ i (hi : i < (defsList T.clauses).length),
      ((defsList T.clauses)[i]'hi).map (litV (ext y)) =
        ((defsList T.clauses)[i]!).map (literalValue (restr T y)) := by
    intro i hi
    rw [getElem!_pos _ i hi]
    refine List.map_congr_left fun l hl => litV_ext_restr y l ?_
    exact defs_var hT _ (List.getElem_mem hi) l hl
  constructor
  · intro h
    funext v
    unfold psi
    split_ifs with hv
    · rfl
    · have hi : v.val - T.N < (defsList T.clauses).length := by have := v.2; omega
      have := h _ hi
      rw [hdefs _ hi] at this
      unfold newVal
      rw [← this]
      simp only [ext, show T.N + (v.val - T.N) = v.val by omega, v.2, dif_pos]
  · intro h i hi
    have hv : T.N + i < (splitExact T).N := by omega
    have := congrFun h ⟨T.N + i, hv⟩
    simp only [psi, show ¬ T.N + i < T.N by omega, dif_neg, not_false_eq_true,
      Nat.add_sub_cancel_left, newVal] at this
    rw [hdefs _ hi, ext, dif_pos hv]
    exact this
theorem psi_box (hT : T.WellFormed) (x : Fin T.N → ℝ) (hx : x ∈ exactOne T) :
    ∀ v, 0 ≤ psi T x v ∧ psi T x v ≤ 1 := by
  intro v
  unfold psi
  split_ifs with hv
  · exact hx.1 _
  · have hi : v.val - T.N < (defsList T.clauses).length := by have := v.2; have := U_N T; omega
    unfold newVal
    rw [getElem!_pos (defsList T.clauses) (v.val - T.N) hi]
    obtain ⟨r, hr, m, hm, hd⟩ := mem_defsList _ _ (List.getElem_mem hi)
    rw [hd, sum_take_map _ _ _ (by rw [length_orderedLiterals]; exact hm)]
    have htot := hx.2 r hr
    rw [sum_orderedLiterals, sum_map_getElem!, length_orderedLiterals] at htot
    have hnn : ∀ i ∈ Finset.range r.card, 0 ≤ literalValue x (orderedLiterals r)[i]! :=
      fun i _ => (literalValue_box x hx.1 _).1
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hm)
      (fun i hi _ => hnn i hi)
    have h2 := Finset.sum_nonneg (fun i (hi : i ∈ Finset.range m) =>
      (literalValue_box x hx.1 ((orderedLiterals r)[i]!)).1)
    constructor <;> linarith
theorem exactOne_U (hT : T.WellFormed) : exactOne (splitExact T) = psi T '' exactOne T := by
  ext y
  constructor
  · rintro ⟨hbox, heq⟩
    obtain ⟨hrows, hy⟩ := (eqs_iff hT y).1 heq
    refine ⟨restr T y, ⟨fun i => hbox _, hrows⟩, hy.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨psi_box hT x hx, (eqs_iff hT _).2 ⟨?_, ?_⟩⟩
    · rw [restr_psi]; exact hx.2
    · rw [restr_psi]
theorem psi_int (hT : T.WellFormed) : ∀ v, ∃ g : Fin T.N → ℤ, ∃ e : ℤ, ∀ x,
    psi T x v = ∑ j, (g j : ℝ) * x j + e := by
  intro v
  by_cases hv : v.val < T.N
  · refine ⟨Pi.single ⟨v, hv⟩ 1, 0, fun x => ?_⟩
    simp only [psi, hv, dif_pos, Int.cast_zero, add_zero]
    rw [Finset.sum_eq_single (⟨v, hv⟩ : Fin T.N)]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  · obtain ⟨c, κ, h⟩ := list_affine (M := T.N) ((defsList T.clauses)[v.val - T.N]!)
    refine ⟨c, κ, fun x => ?_⟩
    simp only [psi, hv, dif_neg, not_false_eq_true, newVal]
    exact h x
end
theorem mem_sat_iff (T : Formula) (y : Fin (exactToSAT T).N → ℝ) :
    y ∈ satPolytope (exactToSAT T) ↔ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      ∀ C ∈ (splitExact T).clauses, ∀ D ∈ rowClauses C, 1 ≤ ∑ l ∈ D, literalValue y l := by
  simp only [satPolytope, Set.mem_setOf_eq, exactToSAT, List.mem_flatMap]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun C hC D hD => h2 D ⟨C, hC, hD⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun D ⟨C, hC, hD⟩ => h2 C hC D hD⟩
end ChvatalOneHard398.SAT.L18
namespace ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT CombOpt.ChvatalRank Matrix
theorem part_wf (T : Formula) (hT : T.WellFormed) : (exactToSAT T).WellFormed := by
  intro D hD
  simp only [exactToSAT, List.mem_flatMap] at hD
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨hne, -, hv⟩ := U_wf hT C hC
  rcases mem_rowClauses C D hD with rfl | ⟨l, hl, l', hl', -, rfl⟩
  · exact ⟨hne, hv⟩
  · refine ⟨⟨negLit l, by simp⟩, fun m hm => ?_⟩
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hv l hl
    · exact hv l' hl'
theorem part_N (T : Formula) : (exactToSAT T).N ≤ T.N + literalCount T := by
  show (splitExact T).N ≤ _
  rw [U_N]
  have := defsList_length_le T.clauses
  unfold literalCount
  omega
theorem part_card (T : Formula) (hT : T.WellFormed) : ∀ C ∈ (exactToSAT T).clauses, C.card ≤ 3 := by
  intro D hD
  simp only [exactToSAT, List.mem_flatMap] at hD
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨-, hc, -⟩ := U_wf hT C hC
  rcases mem_rowClauses C D hD with rfl | ⟨l, hl, l', hl', -, rfl⟩
  · exact hc
  · exact (List.toFinset_card_le _).trans (by simp)
theorem literalValue_ind {N : ℕ} (a : Fin N → Bool) (l : Literal) :
    literalValue (fun v => if a v then (1 : ℝ) else 0) l = if literalTruth a l then 1 else 0 := by
  unfold literalValue literalTruth
  split_ifs <;> simp_all
theorem ind_mem_iff (F : Formula) (a : Fin F.N → Bool) :
    (fun v => if a v then (1 : ℝ) else 0) ∈ satPolytope F ↔ Satisfies F a := by
  simp only [satPolytope, Set.mem_setOf_eq, literalValue_ind, Finset.sum_boole, Satisfies]
  constructor
  · rintro ⟨-, h⟩ T hT
    have := h T hT
    have hpos : 0 < (T.filter fun l => literalTruth a l = true).card := by
      have : (1 : ℝ) ≤ (T.filter fun l => literalTruth a l = true).card := by exact_mod_cast this
      have h2 : (0 : ℝ) < (T.filter fun l => literalTruth a l = true).card := by linarith
      exact_mod_cast h2
    obtain ⟨l, hl⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hl
    exact ⟨l, hl⟩
  · intro h
    refine ⟨fun i => by split_ifs <;> norm_num, fun T hT => ?_⟩
    obtain ⟨l, hl, hlt⟩ := h T hT
    have : 0 < (T.filter fun l => literalTruth a l = true).card :=
      Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨hl, hlt⟩⟩
    exact_mod_cast this
theorem box01 {M : ℕ} (y : Fin M → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hI : IsIntegralVector y) :
    ∀ i, y i = 0 ∨ y i = 1 := by
  intro i
  obtain ⟨k, hk⟩ := hI i
  have h1 := (hy i).1; have h2 := (hy i).2
  rw [hk] at h1 h2
  have : (0 : ℤ) ≤ k := by exact_mod_cast h1
  have : k ≤ (1 : ℤ) := by exact_mod_cast h2
  interval_cases k <;> simp [hk]
noncomputable def satEquiv (F : Formula) : integralPoints (satPolytope F) ≃ assignments F where
  toFun y := ⟨fun v => decide (y.1 v = 1), by
    rw [← ind_mem_iff]
    convert y.2.1 using 1
    funext v
    rcases box01 y.1 y.2.1.1 y.2.2 v with h | h <;> simp [h]⟩
  invFun a := ⟨fun v => if a.1 v then (1 : ℝ) else 0, (ind_mem_iff F a.1).2 a.2, fun i => by
    by_cases h : a.1 i
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩⟩
  left_inv y := by
    apply Subtype.ext
    funext v
    rcases box01 y.1 y.2.1.1 y.2.2 v with h | h <;> simp [h]
  right_inv a := by
    apply Subtype.ext
    funext v
    by_cases h : a.1 v <;> simp [h]
theorem sat_of_eq (T : Formula) (hT : T.WellFormed) (y : Fin (exactToSAT T).N → ℝ)
    (hy : y ∈ exactOne (splitExact T)) : y ∈ satPolytope (exactToSAT T) := by
  rw [mem_sat_iff]
  refine ⟨hy.1, fun C hC => rowClauses_of_eq y hy.1 C (U_wf hT C hC).2.2 (hy.2 C hC)⟩
theorem eq_of_sat_int (T : Formula) (hT : T.WellFormed) (y : Fin (exactToSAT T).N → ℝ)
    (hy : y ∈ satPolytope (exactToSAT T)) (hI : IsIntegralVector y) : y ∈ exactOne (splitExact T) := by
  rw [mem_sat_iff] at hy
  exact ⟨hy.1, fun C hC => rowClauses_integral y hy.1 hI C (U_wf hT C hC).2.2 (hy.2 C hC)⟩
theorem psi_integral (T : Formula) (hT : T.WellFormed) (x : Fin T.N → ℝ) (hx : IsIntegralVector x) :
    IsIntegralVector (psi T x) := by
  intro v
  obtain ⟨g, e, h⟩ := psi_int hT v
  choose xz hxz using hx
  exact ⟨∑ j, g j * xz j + e, by rw [h]; simp [hxz]⟩
noncomputable def exactEquiv (T : Formula) (hT : T.WellFormed) :
    integralPoints (exactOne T) ≃ integralPoints (satPolytope (exactToSAT T)) where
  toFun x := ⟨psi T x.1, sat_of_eq T hT _ (by rw [exactOne_U hT]; exact ⟨x.1, x.2.1, rfl⟩),
    psi_integral T hT x.1 x.2.2⟩
  invFun y := ⟨restr T y.1, by
      have h := eq_of_sat_int T hT y.1 y.2.1 y.2.2
      exact ⟨fun i => h.1 _, ((eqs_iff hT y.1).1 h.2).1⟩,
    fun i => y.2.2 _⟩
  left_inv x := Subtype.ext (restr_psi T x.1)
  right_inv y := by
    apply Subtype.ext
    have h := eq_of_sat_int T hT y.1 y.2.1 y.2.2
    exact (((eqs_iff hT y.1).1 h.2).2).symm
theorem part_equiv (T : Formula) (hT : T.WellFormed) :
    Nonempty (assignments (exactToSAT T) ≃ integralPoints (exactOne T)) :=
  ⟨((exactEquiv T hT).trans (satEquiv _)).symm⟩
end ChvatalOneHard398.SAT.L18
namespace ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT CombOpt.ChvatalRank Matrix
theorem psi_eq_lift (T : Formula) :
    ∃ (A : Matrix (Fin (defsList T.clauses).length) (Fin T.N) ℤ) (b : Fin (defsList T.clauses).length → ℤ),
      ∀ x, psi T x = castMap (U_N T).symm (affineLift A b x) := by
  choose A b hAb using fun i : Fin (defsList T.clauses).length =>
    list_affine (M := T.N) ((defsList T.clauses)[i.val]'i.2)
  refine ⟨A, b, fun x => ?_⟩
  funext v
  simp only [castMap, affineLift]
  by_cases hv : v.val < T.N
  · have : Fin.cast (U_N T).symm.symm v = Fin.castAdd (defsList T.clauses).length ⟨v, hv⟩ := Fin.ext rfl
    rw [this, Fin.append_left]
    simp [psi, hv]
  · have hi : v.val - T.N < (defsList T.clauses).length := by have := v.2; have := U_N T; omega
    have : Fin.cast (U_N T).symm.symm v = Fin.natAdd T.N ⟨v.val - T.N, hi⟩ := Fin.ext (by simp; omega)
    rw [this, Fin.append_right]
    simp only [psi, hv, dif_neg, not_false_eq_true, newVal]
    rw [getElem!_pos (defsList T.clauses) (v.val - T.N) hi]
    exact hAb ⟨v.val - T.N, hi⟩ x
theorem part_hered (T : Formula) (hT : T.WellFormed) :
    hereditaryRankOne (exactOne T) → hereditaryRankOne (satPolytope (exactToSAT T)) := by
  intro hher
  show ∀ R : Set (Fin (splitExact T).N → ℝ), IsRationalPolyhedron R →
    R ⊆ satPolytope (exactToSAT T) → rankOne R
  intro R hR hRsub
  have hRbox : ∀ y ∈ R, ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun y hy => (hRsub hy).1
  have hRcpt : IsCompact R := compact_of_box (rational_closed hR) hRbox
  have hge1 : ∀ y ∈ R, ∀ C ∈ (splitExact T).clauses, 1 ≤ ∑ l ∈ C, literalValue y l :=
    fun y hy C hC => ((mem_sat_iff T y).1 (hRsub hy)).2 C hC C (self_mem_rowClauses C)
  have h32 : ∀ y ∈ R, ∀ C ∈ (splitExact T).clauses, 2 * ∑ l ∈ C, literalValue y l ≤ 3 :=
    fun y hy C hC => rowClauses_le y (hRbox y hy) C (U_wf hT C hC).2.2 (U_wf hT C hC).2.1
      (((mem_sat_iff T y).1 (hRsub hy)).2 C hC)
  unfold rankOne
  apply Set.Subset.antisymm _ (integerHull_subset_closure (rational_convex hR))
  obtain ⟨W, L0, hWL⟩ := clauses_affine (M := (splitExact T).N) (splitExact T).clauses
  set W' : Fin (splitExact T).N → ℝ := fun j => (W j : ℝ) with hW'
  have hW'int : IsIntegralVector W' := fun j => ⟨W j, rfl⟩
  have hdotW : ∀ y, W' ⬝ᵥ y = ∑ j, (W j : ℝ) * y j := fun y => rfl
  have hnn : ∀ y ∈ R, ∀ a ∈ (splitExact T).clauses.map (fun C => ∑ l ∈ C, literalValue y l - 1),
      0 ≤ a := by
    intro y hy a ha
    simp only [List.mem_map] at ha
    obtain ⟨C, hC, rfl⟩ := ha
    linarith [hge1 y hy C hC]
  have hgnn : ∀ y ∈ R, ((-L0 : ℤ) : ℝ) ≤ W' ⬝ᵥ y := by
    intro y hy
    have := List.sum_nonneg (hnn y hy)
    rw [hWL, ← hdotW] at this
    push_cast; linarith
  set Face := R ∩ {y | W' ⬝ᵥ y = ((-L0 : ℤ) : ℝ)} with hFacedef
  have hFace : ∀ y, y ∈ Face ↔ y ∈ R ∧
      ∀ C ∈ (splitExact T).clauses, ∑ l ∈ C, literalValue y l = 1 := by
    intro y; constructor
    · rintro ⟨hy, hyW⟩
      refine ⟨hy, fun C hC => ?_⟩
      have hyW' : W' ⬝ᵥ y = ((-L0 : ℤ) : ℝ) := hyW
      have hs : ((splitExact T).clauses.map fun C => ∑ l ∈ C, literalValue y l - 1).sum = 0 := by
        rw [hWL, ← hdotW, hyW']; push_cast; ring
      have := list_nonneg_eq_zero _ (hnn y hy) hs _ (List.mem_map.2 ⟨C, hC, rfl⟩)
      linarith
    · rintro ⟨hy, hyS⟩
      refine ⟨hy, ?_⟩
      have hs : ((splitExact T).clauses.map fun C => ∑ l ∈ C, literalValue y l - 1).sum = 0 := by
        apply List.sum_eq_zero
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨C, hC, rfl⟩ := ha
        rw [hyS C hC]; ring
      show W' ⬝ᵥ y = _
      rw [hWL, ← hdotW] at hs; push_cast; linarith
  intro x hx
  have hxS : ∀ C ∈ (splitExact T).clauses, ∑ l ∈ C, literalValue x l = 1 := by
    intro C hC
    obtain ⟨c, κ, hc⟩ := clause_affine (M := (splitExact T).N) C
    have hval : IsValid R (fun j => (c j : ℝ)) ((3 / 2 : ℝ) - κ) := by
      intro y hy
      have := h32 y hy C hC
      rw [hc] at this
      show ∑ j, (c j : ℝ) * y j ≤ _
      linarith
    have hcut := hx.2 _ _ ⟨fun j => ⟨c j, rfl⟩, _, hval, rfl⟩
    have hfl : ⌊(3 / 2 : ℝ) - κ⌋ = 1 - κ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl] at hcut
    have h1 := hge1 x hx.1 C hC
    rw [hc] at h1 ⊢
    change ∑ j, (c j : ℝ) * x j ≤ _ at hcut
    push_cast at hcut
    linarith
  have hxF : x ∈ chvatalClosure Face :=
    closure_face R hRcpt W' hW'int (-L0) hgnn ⟨hx, ((hFace x).2 ⟨hx.1, hxS⟩).2⟩
  obtain ⟨A, b, hpsi⟩ := psi_eq_lift T
  set Rt := {x' : Fin T.N → ℝ | psi T x' ∈ Face} with hRtdef
  have hFaceSub : Face ⊆ psi T '' exactOne T := by
    intro y hy
    rw [← exactOne_U hT]
    obtain ⟨hyR, hyS⟩ := (hFace y).1 hy
    exact ⟨hRbox y hyR, hyS⟩
  have hFaceEq : Face = psi T '' Rt := by
    ext y; constructor
    · intro hy; obtain ⟨x', -, rfl⟩ := hFaceSub hy; exact ⟨x', hy, rfl⟩
    · rintro ⟨x', hx', rfl⟩; exact hx'
  have hRtsub : Rt ⊆ exactOne T := by
    intro x' hx'
    obtain ⟨x'', hx'', he⟩ := hFaceSub hx'
    rw [psi_injective T he] at hx''; exact hx''
  have hFaceRat : IsRationalPolyhedron Face := by
    have := rational_inter_halfspace hR (fun j => (W j : ℚ)) ((-L0 : ℤ) : ℚ)
    convert this using 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Rat.cast_intCast]
    constructor
    · rintro ⟨hy, hyW⟩
      refine ⟨hy, ?_⟩
      have hyW' : W' ⬝ᵥ y = ((-L0 : ℤ) : ℝ) := hyW
      rw [hdotW] at hyW'
      rw [hyW']
    · rintro ⟨hy, hyW⟩
      refine ⟨hy, ?_⟩
      show W' ⬝ᵥ y = _
      exact le_antisymm (by rw [hdotW]; exact hyW) (hgnn y hy)
  have hpsiAff : ∀ v, ∃ g : Fin T.N → ℚ, ∃ e : ℚ, ∀ x,
      psi T x v = ∑ j, (g j : ℝ) * x j + e := by
    intro v
    obtain ⟨g, e, h⟩ := psi_int hT v
    exact ⟨fun j => g j, e, fun x => by rw [h]; simp⟩
  have hRtRat : IsRationalPolyhedron Rt := rational_preimage (psi T) hpsiAff hFaceRat
  obtain ⟨-, hH, hC⟩ := lemma_17 Rt hRtRat A b
  have himg : psi T '' Rt = castMap (U_N T).symm '' (affineLift A b '' Rt) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hpsi x
  have hclF : chvatalClosure Face = integerHull Face := by
    rw [hFaceEq, himg, closure_castMap, hC, hher Rt hRtRat hRtsub, ← hH, ← hull_castMap]
  rw [hclF] at hxF
  refine convexHull_mono ?_ hxF
  rintro y ⟨⟨hyR, -⟩, hyI⟩
  exact ⟨hyR, hyI⟩
theorem lemma_18_core_proof (T : Formula) (hT : T.WellFormed) :
    (exactToSAT T).WellFormed ∧ (exactToSAT T).N ≤ T.N + literalCount T ∧
      (∀ C ∈ (exactToSAT T).clauses, C.card ≤ 3) ∧
      Nonempty (assignments (exactToSAT T) ≃ integralPoints (exactOne T)) ∧
      (hereditaryRankOne (exactOne T) → hereditaryRankOne (satPolytope (exactToSAT T))) :=
  ⟨part_wf T hT, part_N T, part_card T hT, part_equiv T hT, part_hered T hT⟩
end ChvatalOneHard398.SAT.L18
open ChvatalOneHard398.SAT CombOpt.ChvatalRank
theorem solution (T : Formula) (hT : T.WellFormed) :
    (exactToSAT T).WellFormed ∧ (exactToSAT T).N ≤ T.N + literalCount T ∧
      (∀ C ∈ (exactToSAT T).clauses, C.card ≤ 3) ∧
      Nonempty (assignments (exactToSAT T) ≃ integralPoints (exactOne T)) ∧
      (hereditaryRankOne (exactOne T) → hereditaryRankOne (satPolytope (exactToSAT T))) :=
  ChvatalOneHard398.SAT.L18.lemma_18_core_proof T hT
