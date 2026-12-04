-- Prove2me | solution 1 for DynStrings.corollary_4_8_unimodal_blocks
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T19:35:33.089351+00:00
-- url     : https://prove2.me/submissions/3392a6ae-c8b2-4dfd-b50a-16eafab544a6

import Theorems.hex_ca.hex_7b.Thm_DynStrings_lemma_4_7_creation_rounds_intrinsic

open DynStrings

variable {α : Type}

private theorem cuts_increasing (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    (cuts lt k w).Pairwise (· < ·) := by
  unfold cuts
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_cuts {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a : ℕ} :
    a ∈ cuts lt k w ↔ a ≤ w.length ∧ IsCut lt k w a := by
  classical
  simp [cuts]

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

variable [DecidableEq α]

private theorem group_sublist {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) : g.Sublist w := by
  have h := List.sublist_flatten_of_mem hg
  rwa [List.flatten_splitBy] at h

private theorem group_eq_head {w g : List (StrSym α)} {B A : StrSym α}
    (hg : B :: g ∈ w.splitBy (fun a b => decide (a = b))) (hA : A ∈ B :: g) : A = B := by
  have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
  rcases List.mem_cons.mp hA with h | h
  · exact h
  · exact ((List.pairwise_cons.mp hc.pairwise).1 A h).symm

private theorem frag_length {β : Type} (w : List β) {a b : ℕ} (hb : b ≤ w.length) :
    (frag w a b).length = b - a := by
  simp only [frag, List.length_take, List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right hb _)

private theorem frag_join {β : Type} (w : List β) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    frag w a b ++ frag w b c = frag w a c := by
  dsimp [frag]
  rw [show c - a = b - a + (c - b) by omega, List.take_add, List.drop_drop]
  rw [show a + (b - a) = b by omega]

omit [DecidableEq α] in
private theorem valL_eq_flatten (w : List (StrSym α)) :
    StrSym.valL w = (w.map StrSym.val).flatten := by
  induction w with
  | nil => rfl
  | cons A w ih => simp [StrSym.valL, ih]

omit [DecidableEq α] in
private theorem valL_append (u v : List (StrSym α)) :
    StrSym.valL (u ++ v) = StrSym.valL u ++ StrSym.valL v := by
  simp [valL_eq_flatten, List.flatten_append]

omit [DecidableEq α] in
private theorem valL_flatten (L : List (List (StrSym α))) :
    StrSym.valL L.flatten = (L.map StrSym.valL).flatten := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [valL_append, ih]

omit [DecidableEq α] in
private theorem valL_replicate (r : ℕ) (A : StrSym α) :
    StrSym.valL (List.replicate r A) = (List.replicate r A.val).flatten := by
  simp [valL_eq_flatten, List.map_replicate]

open Classical in
private noncomputable def runPiece (k : ℕ) : List (StrSym α) → List (StrSym α)
  | [] => []
  | A :: rest => if 2 ≤ (A :: rest).length ∧ Active k A
      then [.run A (A :: rest).length] else A :: rest

private theorem runRound_as_flatMap (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (w.splitBy (fun a b => decide (a = b))).flatMap (runPiece k) := by
  unfold runRound
  apply List.flatMap_congr
  intro g _
  cases g <;> simp only [runPiece]

omit [DecidableEq α] in
private theorem cuts_endpoints (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    ∃ L : List ℕ, cuts lt k w = 0 :: L ∧ (0 :: L).getLast (by simp) = w.length := by
  have hzero : 0 ∈ cuts lt k w := mem_cuts.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hend : w.length ∈ cuts lt k w := mem_cuts.mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hsorted := cuts_increasing lt k w
  cases heq : cuts lt k w with
  | nil => simp [heq] at hzero
  | cons c L =>
    rw [heq] at hzero hsorted hend
    have hc : c = 0 := by
      rcases List.mem_cons.mp hzero with h | h
      · exact h.symm
      · exact (Nat.not_lt_zero _ ((List.pairwise_cons.mp hsorted).1 0 h)).elim
    subst c
    refine ⟨L, rfl, le_antisymm ?_ ?_⟩
    · exact (mem_cuts.mp (by rw [heq]; exact List.getLast_mem _)).1
    · rw [List.getLast_eq_getElem]
      obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hend
      have hj : (0 :: L).length - 1 < (0 :: L).length := by simp
      rcases eq_or_lt_of_le (show i ≤ (0 :: L).length - 1 by omega) with he | hi'
      · subst i
        exact hval.ge
      · exact hval ▸ (List.pairwise_iff_getElem.mp hsorted i ((0 :: L).length - 1) hi hj hi').le

omit [DecidableEq α] in
private theorem block_valid {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    a < b ∧ b ≤ w.length := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := congrArg Prod.snd heq
  have hp : L.Pairwise (· < ·) := cuts_increasing lt k w
  exact ⟨(congrArg₂ (· < ·) ha hb).mp
    (List.pairwise_iff_getElem.mp hp j (j + 1) hj' hlen (Nat.lt_succ_self _)),
    (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1⟩

private def blockRoot (w : List (StrSym α)) (p : ℕ × ℕ) : StrSym α :=
  if 2 ≤ p.2 - p.1 then .tuple (frag w p.1 p.2)
  else (frag w p.1 p.2).headD (.tuple [])

omit [DecidableEq α] in
private theorem block_as_map (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) :
    blockRound lt k w = (blockIntervals lt k w).map (blockRoot w) := by
  calc
    _ = (blockIntervals lt k w).flatMap (fun p => [blockRoot w p]) := by
      unfold blockRound
      apply List.flatMap_congr
      rintro ⟨a, b⟩ hp
      have ⟨hab, hb⟩ := block_valid hp
      dsimp [blockRoot]
      split
      next _ => rfl
      next h =>
        have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        simp [hx]
    _ = _ := by
      rw [List.flatMap_def]
      change ((blockIntervals lt k w).map ((fun c => [c]) ∘ blockRoot w)).flatten = _
      rw [← List.map_map, ← List.flatMap_def, List.flatMap_singleton']

omit [DecidableEq α] in
private theorem blockRoot_expands (w : List (StrSym α)) {a b : ℕ} (hab : a < b)
    (hb : b ≤ w.length) :
    (blockRoot w (a, b)).val = StrSym.valL (frag w a b) := by
  dsimp [blockRoot]
  split
  next _ => rfl
  next h =>
    have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    simp [hx, StrSym.valL]

private theorem fragments_prefix {β : Type} (w : List β) {L : List ℕ}
    (hs : L.Pairwise (· < ·)) {j : ℕ} (hj : j < L.length) :
    (((L.zip L.tail).take j).map (fun p => frag w p.1 p.2)).flatten =
      frag w (L.headD 0) L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    cases j with
    | zero => simp [frag]
    | succ j =>
      cases L with
      | nil => simp at hj
      | cons b L =>
        have hj' : j < (b :: L).length := Nat.lt_of_succ_lt_succ hj
        have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
        have htail := (List.pairwise_cons.mp hs).2
        have hbc : b ≤ (b :: L)[j] := by
          cases j with
          | zero => simp
          | succ j =>
            have hh : (b :: L)[j + 1] ∈ L := by simp
            exact ((List.pairwise_cons.mp htail).1 _ hh).le
        simp only [List.tail_cons, List.zip_cons_cons, List.take_succ_cons, List.map_cons,
          List.flatten_cons, List.headD_cons, List.getElem_cons_succ]
        have hh := ih htail hj'
        simp only [List.tail_cons, List.headD_cons] at hh
        rw [hh]
        exact frag_join w hab.le hbc

omit [DecidableEq α] in
private theorem block_prefix (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) {j : ℕ} (hj : j < (cuts lt k w).length) :
    StrSym.valL ((blockRound lt k w).take j) =
      StrSym.valL (w.take (cuts lt k w)[j]) := by
  classical
  let L := cuts lt k w
  have hL : L.Pairwise (· < ·) := cuts_increasing lt k w
  have hfirst : L.headD 0 = 0 := by
    obtain ⟨rest, heq, _⟩ := cuts_endpoints lt k w
    simp [L, heq]
  have hflat := fragments_prefix w hL hj
  rw [hfirst] at hflat
  rw [block_as_map, ← List.map_take, valL_eq_flatten, List.map_map]
  change (((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w)).flatten = _
  have heq : ((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w) =
      ((L.zip L.tail).take j).map (fun p => StrSym.valL (frag w p.1 p.2)) := by
    apply List.map_congr_left
    rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := block_valid (List.mem_of_mem_take h)
    exact blockRoot_expands w hab hb
  rw [heq]
  change (((L.zip L.tail).take j).map (StrSym.valL ∘ fun p => frag w p.1 p.2)).flatten = _
  rw [← List.map_map, ← valL_flatten, hflat]
  simp [frag, L]

omit [DecidableEq α] in
private theorem mem_len_le_valL {w : List (StrSym α)} {A : StrSym α} (hA : A ∈ w) :
    A.len ≤ (StrSym.valL w).length := by
  rw [StrSym.len, valL_eq_flatten]
  exact (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨A, hA, rfl⟩)).length_le

private theorem level_len_pos (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : ∀ A ∈ level lt X k, 0 < A.len := by
  induction k with
  | zero =>
    intro A hA
    rw [level] at hA
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
    simp [StrSym.len, StrSym.val]
  | succ k ih =>
    intro A hA
    rw [level, DynStrings.round] at hA
    split at hA
    next _ =>
      obtain ⟨g, hg, hgA⟩ := List.mem_flatMap.mp hA
      have hs := group_sublist hg
      cases g with
      | nil => simp at hgA
      | cons B g =>
        dsimp only at hgA
        split at hgA
        next hc =>
          simp only [List.mem_singleton] at hgA
          subst A
          have hB := ih B (hs.subset (by simp))
          have hm : B.val ∈ List.replicate (B :: g).length B.val := by simp
          exact hB.trans_le (List.sublist_flatten_of_mem hm).length_le
        next _ => exact ih A (hs.subset hgA)
    next _ =>
      obtain ⟨⟨a, b⟩, hab, hp⟩ := List.mem_flatMap.mp hA
      dsimp only at hp
      split at hp
      next _ =>
        simp only [List.mem_singleton] at hp
        subst A
        obtain ⟨hab', hb⟩ := block_valid hab
        have hlen : 0 < (frag (level lt X k) a b).length := by
          rw [frag_length _ hb]
          omega
        let B := (frag (level lt X k) a b)[0]'hlen
        have hm : B ∈ frag (level lt X k) a b := List.getElem_mem hlen
        exact (ih B (mem_of_mem_frag hm)).trans_le (mem_len_le_valL hm)
      next _ => exact ih A (mem_of_mem_frag hp)

private theorem bnd_step (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k i : ℕ) (hi : i < (level lt X k).length) :
    bnd lt X k (i + 1) = bnd lt X k i + ((level lt X k)[i]).len := by
  unfold bnd
  rw [List.take_succ_eq_append_getElem hi, valL_append, List.length_append]
  simp [StrSym.valL, StrSym.len]

private theorem bnd_strict (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ (level lt X k).length) :
    bnd lt X k i < bnd lt X k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < (level lt X k).length := by omega
    have hstep := bnd_step lt X k j hj'
    have hpos := level_len_pos lt X k _ (List.getElem_mem hj')
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | h
    · omega
    · have hprev := ih h (by omega)
      omega

private theorem bnd_order (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) :
    bnd lt X k i ≤ bnd lt X k j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra! hh
    exact (not_lt_of_ge h) (bnd_strict lt X k hh hi)
  · intro h
    rcases eq_or_lt_of_le h with rfl | hh
    · rfl
    · exact (bnd_strict lt X k hh hj).le

private def RunLink (k : ℕ) (A B : StrSym α) : Prop := A = B ∧ Active k A

private def ChunksSeparated {β : Type} (R : β → β → Prop) (u v : List β) : Prop :=
  ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, ¬ R a b

open Classical in
private noncomputable def splitInactive (k : ℕ) : List (StrSym α) → List (List (StrSym α))
  | [] => []
  | A :: g => if Active k A then [A :: g] else (A :: g).map (fun B => [B])

private noncomputable def runParts (k : ℕ) (w : List (StrSym α)) : List (List (StrSym α)) :=
  (w.splitBy (fun A B => decide (A = B))).flatMap (splitInactive k)

private def runRoot (g : List (StrSym α)) : StrSym α :=
  if 2 ≤ g.length then StrSym.run (g.headD (.tuple [])) g.length else g.headD (.tuple [])

omit [DecidableEq α] in
private theorem splitInactive_flatten (k : ℕ) (g : List (StrSym α)) :
    (splitInactive k g).flatten = g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [splitInactive]
    split
    · simp
    · rw [← List.flatMap_def, List.flatMap_singleton']

omit [DecidableEq α] in
private theorem splitInactive_nonempty (k : ℕ) (g : List (StrSym α)) (hg : g ≠ []) :
    splitInactive k g ≠ [] := by
  intro h
  exact hg (by rw [← splitInactive_flatten k g, h]; rfl)

omit [DecidableEq α] in
private theorem splitInactive_head (k : ℕ) {g u : List (StrSym α)}
    (h : u ∈ (splitInactive k g).head?) : u.head? = g.head? := by
  cases g with
  | nil => simp [splitInactive] at h
  | cons A g =>
    simp only [splitInactive] at h
    split at h
    · simp at h
      subst u
      rfl
    · simp at h
      subst u
      rfl

omit [DecidableEq α] in
private theorem splitInactive_last (k : ℕ) {g u : List (StrSym α)}
    (h : u ∈ (splitInactive k g).getLast?) : u.getLast? = g.getLast? := by
  cases g with
  | nil => simp [splitInactive] at h
  | cons A g =>
    simp only [splitInactive] at h
    split at h
    · simp at h
      subst u
      rfl
    · rw [List.getLast?_map] at h
      obtain ⟨B, hB, rfl⟩ := Option.mem_map.mp h
      have he : (A :: g).getLast? = some B := hB
      simp [he]

open Classical in
private theorem runParts_is_split (k : ℕ) (w : List (StrSym α)) :
    runParts k w = w.splitBy (fun a b => decide (RunLink k a b)) := by
  let G := w.splitBy (fun A B : StrSym α => decide (A = B))
  let H := G.map (splitInactive k)
  let R := RunLink (α := α) k
  unfold runParts
  rw [List.flatMap_def]
  change H.flatten = _
  symm
  apply List.splitBy_eq_iff.mpr
  have hflat : H.flatten.flatten = w := by
    have h : H.flatten.flatten = G.flatten := by
      dsimp [H]
      induction G with
      | nil => rfl
      | cons g G ih => simp [List.flatten_append, splitInactive_flatten, ih]
    rw [h, List.flatten_splitBy]
  have hH (g : List (StrSym α)) (hg : g ∈ G) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hNil : [] ∉ H.flatten := by
    intro h
    obtain ⟨L, hL, hnil⟩ := List.mem_flatten.mp h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL
    cases g with
    | nil => exact (hH [] hg) rfl
    | cons A g =>
      by_cases ha : Active k A <;> simp [splitInactive, ha] at hnil
  refine ⟨hflat.symm, hNil, ?_, ?_⟩
  · intro g hg
    obtain ⟨L, hL, hg⟩ := List.mem_flatten.mp hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
    cases p with
    | nil => exact False.elim (hH [] hp rfl)
    | cons A p =>
      simp only [splitInactive] at hg
      split at hg
      next h =>
        simp only [List.mem_singleton] at hg
        subst g
        rw [List.isChain_iff_getElem]
        intro i hi
        have he₁ := group_eq_head hp (List.getElem_mem (show i < (A :: p).length by omega))
        have he₂ := group_eq_head hp (List.getElem_mem hi)
        simp [RunLink, he₁, he₂, h]
      next _ =>
        obtain ⟨B, _, rfl⟩ := List.mem_map.mp hg
        simp
  · have hne : [] ∉ H := by
      intro h
      obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      exact splitInactive_nonempty k g (hH g hg) he
    have hc : H.flatten.IsChain (ChunksSeparated R) := by
      apply (List.isChain_flatten hne).mpr
      constructor
      · intro L hL
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL
        cases g with
        | nil => exact False.elim (hH [] hg rfl)
        | cons A g =>
          simp only [splitInactive]
          split
          next _ => simp
          next hn =>
            rw [List.isChain_map, List.isChain_iff_getElem]
            intro i hi
            have he₁ := group_eq_head hg (List.getElem_mem (show i < (A :: g).length by omega))
            have he₂ := group_eq_head hg (List.getElem_mem hi)
            simp [ChunksSeparated, R, RunLink, he₁, he₂, hn]
      · apply (List.isChain_map _).mpr
        apply (List.isChain_getLast_head_splitBy (fun A B : StrSym α => decide (A = B)) w).imp
        intro g g' h u hu v hv A hA B hB hrel
        obtain ⟨ha, hb, hh⟩ := h
        have hA' : A ∈ g.getLast? := splitInactive_last k hu ▸ hA
        have hB' : B ∈ g'.head? := splitInactive_head k hv ▸ hB
        have hAe := List.getLast_of_mem_getLast? hA'
        have hBe := List.head_of_mem_head? hB'
        rw [hAe, hBe] at hh
        simp [hrel.1] at hh
    rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi
    have hi' : i < H.flatten.length := by omega
    have hu : H.flatten[i] ≠ [] := fun he => hNil (he ▸ List.getElem_mem hi')
    have hv : H.flatten[i + 1] ≠ [] := fun he => hNil (he ▸ List.getElem_mem hi)
    exact ⟨hu, hv, decide_eq_false (hc i hi _ (List.getLast_mem_getLast? hu) _
      (List.head_mem_head? hv))⟩

private theorem runRound_as_parts (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (runParts k w).map runRoot := by
  classical
  rw [runRound_as_flatMap, runParts, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  cases g with
  | nil => simp [runPiece, splitInactive]
  | cons A g =>
    simp only [runPiece, splitInactive]
    by_cases h : Active k A
    · simp only [h, and_true, if_true, List.map_cons, List.map_nil, runRoot, List.headD_cons]
      split
      next _ => rfl
      next hh =>
        have : g = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hh; omega)
        subst g
        rfl
    · simp [h, List.map_map, Function.comp_def, runRoot]

private def RunCut (k : ℕ) (w : List (StrSym α)) (i : ℕ) : Prop :=
  i = 0 ∨ i = w.length ∨ (0 < i ∧ i < w.length ∧
    ¬ ∃ A B, w[i - 1]? = some A ∧ w[i]? = some B ∧ RunLink k A B)

private def chunkPos {β : Type} (G : List (List β)) (j : ℕ) : ℕ :=
  (G.take j).flatten.length

private theorem split_cut_iff {β : Type} (r : β → β → Bool) (w : List β) {i : ℕ} :
    (i = 0 ∨ i = w.length ∨ (0 < i ∧ i < w.length ∧
      ¬ ∃ A B, w[i - 1]? = some A ∧ w[i]? = some B ∧ r A B = true)) ↔
    ∃ j ≤ (w.splitBy r).length, chunkPos (w.splitBy r) j = i := by
  let G := w.splitBy r
  have hG : G.flatten = w := List.flatten_splitBy r w
  change _ ↔ ∃ j ≤ G.length, chunkPos G j = i
  constructor
  · intro h
    rcases h with rfl | rfl | ⟨hi₀, hi, hlink⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨G.length, le_rfl, by simp only [chunkPos, List.take_length, hG]⟩
    · let u := w.take i
      let v := w.drop i
      have hu : u.length = i := List.length_take_of_le hi.le
      have hsplit : (u ++ v).splitBy r = u.splitBy r ++ v.splitBy r := by
        apply List.splitBy_append
        intro A hA B hB
        apply Bool.eq_false_iff.mpr
        intro hr
        have hAu : u.getLast? = some A := hA
        have hBv : v.head? = some B := hB
        have hleft : w[i - 1]? = some A := by
          rw [List.getLast?_eq_getElem?, hu] at hAu
          simpa [u, List.getElem?_take, show i - 1 < i by omega] using hAu
        have hright : w[i]? = some B := by
          rw [List.head?_eq_getElem?] at hBv
          simpa [v, List.getElem?_drop] using hBv
        exact hlink ⟨A, B, hleft, hright, hr⟩
      have hse : G = u.splitBy r ++ v.splitBy r := by
        dsimp [G]
        rw [← hsplit, List.take_append_drop]
      refine ⟨(u.splitBy r).length, by simp [hse], ?_⟩
      rw [chunkPos, hse, List.take_append_of_le_length le_rfl,
        List.take_length, List.flatten_splitBy, hu]
  · rintro ⟨j, hj, hji⟩
    let L := G.take j
    let R := G.drop j
    have hglue : L ++ R = G := List.take_append_drop j G
    have hw : L.flatten ++ R.flatten = w := by rw [← List.flatten_append, hglue, hG]
    have hn : L.flatten.length = i := hji
    by_cases h₀ : i = 0
    · exact Or.inl h₀
    by_cases he : i = w.length
    · exact Or.inr (Or.inl he)
    have hlen : i < w.length := by
      have h := congrArg List.length hw
      simp only [List.length_append, hn] at h
      omega
    refine Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h₀, hlen, ?_⟩)
    rintro ⟨A, B, hA, hB, hr⟩
    have hLf : L.flatten ≠ [] := by
      intro he
      simp [he] at hn
      exact h₀ hn.symm
    have hRf : R.flatten ≠ [] := by
      intro hz
      simp [hz] at hw
      exact he (hn.symm.trans (congrArg List.length hw))
    have hL : L ≠ [] := by intro hz; exact hLf (by simp [hz])
    have hR : R ≠ [] := by intro hz; exact hRf (by simp [hz])
    have hAl : A ∈ L.flatten.getLast? := by
      change L.flatten.getLast? = some A
      rw [List.getLast?_eq_getElem?, hn]
      rw [← hw, List.getElem?_append_left (by omega)] at hA
      exact hA
    have hBr : B ∈ R.flatten.head? := by
      change R.flatten.head? = some B
      rw [← hw, List.getElem?_append_right (by omega), hn, Nat.sub_self,
        ← List.head?_eq_getElem?] at hB
      exact hB
    have hchain := List.isChain_getLast_head_splitBy r w
    change G.IsChain _ at hchain
    rw [← hglue] at hchain
    obtain ⟨ha, hb, hfalse⟩ := (List.isChain_append.mp hchain).2.2 _
      (List.getLast_mem_getLast? hL) _ (List.head_mem_head? hR)
    have ha' := List.getLast_getLast_eq_getLast_flatten hL ha
    have hb' := List.head_head_eq_head_flatten hR hb
    rw [ha', hb', List.getLast_of_mem_getLast? hAl, List.head_of_mem_head? hBr] at hfalse
    exact Bool.noConfusion (hr.symm.trans hfalse)

private theorem chunk_take {β : Type} (G : List (List β)) (j : ℕ) :
    G.flatten.take (chunkPos G j) = (G.take j).flatten := by
  have he : (G.take j).flatten ++ (G.drop j).flatten = G.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  calc
    _ = ((G.take j).flatten ++ (G.drop j).flatten).take (chunkPos G j) := congrArg (List.take (chunkPos G j)) he.symm
    _ = _ := by simp only [chunkPos, List.take_left]

private theorem chunk_slice {β : Type} (G : List (List β)) {j : ℕ} (hj : j < G.length) :
    frag G.flatten (chunkPos G j) (chunkPos G (j + 1)) = G[j] := by
  have hlen : chunkPos G (j + 1) - chunkPos G j = G[j].length := by
    unfold chunkPos
    rw [List.take_succ_eq_append_getElem hj, List.flatten_append, List.length_append]
    simp
  unfold frag
  rw [hlen]
  have hdrop : G.flatten.drop (chunkPos G j) = (G.drop j).flatten := by
    have he : (G.take j).flatten ++ (G.drop j).flatten = G.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    calc
      _ = ((G.take j).flatten ++ (G.drop j).flatten).drop (chunkPos G j) := congrArg (List.drop (chunkPos G j)) he.symm
      _ = _ := List.drop_left
  rw [hdrop, List.drop_eq_getElem_cons hj]
  simp only [List.flatten_cons]
  rw [List.take_append_of_le_length le_rfl, List.take_length]

omit [DecidableEq α] in
private theorem runRoot_val {g : List (StrSym α)} (hg : List.IsChain Eq g) :
    (runRoot g).val = StrSym.valL g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [runRoot, List.headD_cons]
    split
    next _ =>
      have hrep : A :: g = List.replicate (A :: g).length A :=
        List.eq_replicate_of_mem (fun B hB => by
          rcases List.mem_cons.mp hB with rfl | hB
          · rfl
          · exact ((List.pairwise_cons.mp hg.pairwise).1 B hB).symm)
      have he := congrArg StrSym.valL hrep
      rw [valL_replicate] at he
      exact he.symm
    next h =>
      have he : g = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst g
      simp [StrSym.valL]

private def nextCut (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) (i : ℕ) : Prop :=
  if k % 2 = 1 then RunCut k w i else IsCut lt k w i

private def nextLabel (k : ℕ) (g : List (StrSym α)) : StrSym α :=
  if k % 2 = 1 then runRoot g
  else if 2 ≤ g.length then .tuple g else g.headD (.tuple [])

private structure RoundLayout (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) where
  pos : ℕ → ℕ
  valid : ∀ j ≤ (level lt S (k + 1)).length, pos j ≤ (level lt S k).length
  boundary : ∀ j ≤ (level lt S (k + 1)).length, bnd lt S (k + 1) j = bnd lt S k (pos j)
  cuts : ∀ i, nextCut lt (k + 1) (level lt S k) i ↔
    ∃ j ≤ (level lt S (k + 1)).length, pos j = i
  symbol : ∀ j < (level lt S (k + 1)).length,
    (level lt S (k + 1))[j]? =
      some (nextLabel (k + 1) (frag (level lt S k) (pos j) (pos (j + 1))))

private noncomputable def roundLayout (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) : RoundLayout lt S k := by
  classical
  let w := level lt S k
  by_cases hodd : (k + 1) % 2 = 1
  · let G := runParts (k + 1) w
    have hG := runParts_is_split (k + 1) w
    change G = _ at hG
    have hflat : G.flatten = w := by rw [hG, List.flatten_splitBy]
    have hnext : level lt S (k + 1) = G.map runRoot := by
      rw [level, DynStrings.round, if_pos hodd, runRound_as_parts]
    have hbound (j : ℕ) : chunkPos G j ≤ w.length := by
      have h' : (G.take j).flatten ++ (G.drop j).flatten = w := by
        rw [← List.flatten_append, List.take_append_drop, hflat]
      have hlen := congrArg List.length h'
      simp only [List.length_append] at hlen
      change (G.take j).flatten.length ≤ w.length
      omega
    refine ⟨chunkPos G, fun j _ => hbound j, ?_, ?_, ?_⟩
    · intro j _
      have htake : w.take (chunkPos G j) = (G.take j).flatten := hflat ▸ chunk_take G j
      unfold bnd
      rw [hnext, ← List.map_take, htake, valL_flatten, valL_eq_flatten, List.map_map]
      apply congrArg List.length
      apply congrArg List.flatten
      apply List.map_congr_left
      intro g hg
      have hg' : g ∈ G := List.mem_of_mem_take hg
      rw [hG] at hg'
      have hc := List.isChain_of_mem_splitBy hg'
      exact runRoot_val (hc.imp (fun {_ _} h => (of_decide_eq_true h).1))
    · intro i
      rw [nextCut, if_pos hodd, hnext, List.length_map, hG, ← split_cut_iff]
      simp [RunCut, w]
    · intro j hj
      rw [hnext, List.length_map] at hj
      have hs : frag w (chunkPos G j) (chunkPos G (j + 1)) = G[j] :=
        hflat ▸ chunk_slice G hj
      rw [hnext, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        nextLabel, if_pos hodd, hs]
  · let L := cuts lt (k + 1) w
    let B := blockIntervals lt (k + 1) w
    let f (i : ℕ) := L.getD i 0
    have hnext : level lt S (k + 1) = B.map (blockRoot w) := by
      rw [level, DynStrings.round, if_neg hodd, block_as_map]
    have hlen : (level lt S (k + 1)).length = L.length - 1 := by
      rw [hnext, List.length_map]
      change (L.zip L.tail).length = _
      rw [List.length_zip, List.length_tail, min_eq_right (Nat.sub_le _ _)]
    have hL : 0 < L.length := by
      obtain ⟨tail, heq, _⟩ := cuts_endpoints lt (k + 1) w
      change 0 < (cuts lt (k + 1) w).length
      simp [heq]
    have hidx (j : ℕ) (hj : j ≤ (level lt S (k + 1)).length) : j < L.length := by omega
    have hf {j : ℕ} (hj : j < L.length) : f j = L[j] := by
      simp [f, List.getD, List.getElem?_eq_getElem hj]
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hf (hidx j hj)]
      exact (mem_cuts.mp (List.getElem_mem (hidx j hj))).1
    · intro j hj
      rw [hf (hidx j hj)]
      unfold bnd
      rw [level, DynStrings.round, if_neg hodd, block_prefix lt (k + 1) w (hidx j hj)]
    · intro i
      rw [nextCut, if_neg hodd]
      constructor
      · intro h
        change IsCut lt (k + 1) w i at h
        have hi : i ≤ w.length := by
          rcases h with h₀ | hn | h'
          · omega
          · omega
          · exact h'.2.1.le
        obtain ⟨j, hj, he⟩ := List.getElem_of_mem (mem_cuts.mpr ⟨hi, h⟩)
        change j < L.length at hj
        exact ⟨j, by omega, (hf hj).trans he⟩
      · rintro ⟨j, hj, rfl⟩
        rw [hf (hidx j hj)]
        exact (mem_cuts.mp (List.getElem_mem (hidx j hj))).2
    · intro j hj
      have hjB : j < B.length := by simpa only [hnext, List.length_map] using hj
      have hjz : j < (L.zip L.tail).length := hjB
      have hj₁ := hidx (j + 1) (Nat.succ_le_of_lt hj)
      have hj₀ := hidx j hj.le
      have he := List.getElem_zip (l := L) (l' := L.tail) (i := j) (h := hjz)
      rw [List.getElem_tail, ← hf hj₀, ← hf hj₁] at he
      have hp : (f j, f (j + 1)) ∈ blockIntervals lt (k + 1) w :=
        he ▸ List.getElem_mem hjB
      have hb := (block_valid hp).2
      rw [hnext, List.getElem?_map, List.getElem?_eq_getElem hjB, Option.map_some]
      change some (blockRoot w B[j]) = some _
      have he' : B[j] = (f j, f (j + 1)) := he
      rw [he', nextLabel, if_neg hodd, frag_length w hb]
      rfl

omit [DecidableEq α] in
private theorem runCut_nonlink {k j : ℕ} {w : List (StrSym α)} {A B : StrSym α}
    (hj : 0 < j) (hjn : j < w.length) (hA : w[j - 1]? = some A)
    (hB : w[j]? = some B) (h : ¬ RunCut k w j) : RunLink k A B := by
  change ¬ (j = 0 ∨ j = w.length ∨ 0 < j ∧ j < w.length ∧ _) at h
  by_contra hr
  apply h
  refine Or.inr (Or.inr ⟨hj, hjn, ?_⟩)
  rintro ⟨A', B', hA', hB', hR⟩
  rw [hA] at hA'
  rw [hB] at hB'
  exact hr (Option.some.inj hA'.symm ▸ Option.some.inj hB'.symm ▸ hR)

omit [DecidableEq α] in
private theorem next_noncut_active {lt : ℕ → StrSym α → StrSym α → Prop}
    {k j : ℕ} {w : List (StrSym α)} {A B : StrSym α} (hj : 0 < j) (hjn : j < w.length)
    (hA : w[j - 1]? = some A) (hB : w[j]? = some B) (h : ¬ nextCut lt k w j) :
    Active k A ∧ Active k B := by
  unfold nextCut at h
  split at h
  next _ =>
    obtain ⟨hab, ha⟩ := runCut_nonlink hj hjn hA hB h
    exact ⟨ha, hab ▸ ha⟩
  next _ =>
    constructor
    · by_contra hn
      exact h (Or.inr (Or.inr ⟨hj, hjn, Or.inl ⟨A, hA, hn⟩⟩))
    · by_contra hn
      exact h (Or.inr (Or.inr ⟨hj, hjn, Or.inr (Or.inl ⟨B, hB, hn⟩)⟩))

private theorem no_boundary_between (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k i : ℕ) (hi : i < (level lt S k).length) {z : ℕ}
    (hl : bnd lt S k i < z) (hr : z < bnd lt S k (i + 1)) :
    z ∉ boundaries lt S k := by
  intro hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hij : i < j := by
    by_contra! h
    exact (not_lt_of_ge ((bnd_order lt S k hj' hi.le).2 h)) hl
  exact (not_lt_of_ge ((bnd_order lt S k hi hj').2 (Nat.succ_le_of_lt hij))) hr


private theorem RoundLayout.pos_strict {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i j : ℕ}
    (hij : i < j) (hj : j ≤ (level lt S (k + 1)).length) : L.pos i < L.pos j := by
  have hi := hij.le.trans hj
  have h := bnd_strict lt S (k + 1) hij hj
  rw [L.boundary i hi, L.boundary j hj] at h
  exact lt_of_not_ge fun he => (not_lt_of_ge ((bnd_order lt S k (L.valid j hj) (L.valid i hi)).2 he)) h

private theorem RoundLayout.no_inner_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i c : ℕ}
    (hi : i < (level lt S (k + 1)).length) (ha : L.pos i < c) (hb : c < L.pos (i + 1)) :
    ¬ nextCut lt (k + 1) (level lt S k) c := by
  intro hc
  obtain ⟨j, hj, rfl⟩ := (L.cuts c).1 hc
  have hij : i < j := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [h] at ha
      exact (lt_irrefl _) ha
    · exact (not_lt_of_gt (L.pos_strict h hi.le)) ha
  rcases (Nat.succ_le_of_lt hij).eq_or_lt with h | h
  · rw [← h] at hb
    exact (lt_irrefl _) hb
  · exact (not_lt_of_gt (L.pos_strict h hj)) hb

private theorem bnd_mem (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {i : ℕ} (hi : i ≤ (level lt S k).length) :
    bnd lt S k i ∈ boundaries lt S k :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩

private theorem boundary_back (lt : ℕ → StrSym α → StrSym α → Prop) (S : List α) :
    Antitone (boundaries lt S) := by
  apply antitone_nat_of_succ_le
  intro k z hz
  let L := roundLayout lt S k
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [L.boundary j hj']
  exact bnd_mem lt S k (L.valid j hj')

private theorem frag_single {β : Type} (w : List β) {i : ℕ}
    (hi : i < w.length) : frag w i (i + 1) = [w[i]] := by
  have htake : w.take (i + 1) = w.take i ++ [w[i]] := List.take_succ_eq_append_getElem hi
  rw [frag, ← List.drop_take, htake, List.drop_append_of_le_length (by simp [hi.le])]
  simp

omit [DecidableEq α] in
private theorem nextLabel_single (k : ℕ) (A : StrSym α) : nextLabel k [A] = A := by
  simp [nextLabel, runRoot]

private theorem chunk_neighbors {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i c : ℕ}
    (hi : i < (level lt S (k + 1)).length) (ha : L.pos i < c) (hb : c < L.pos (i + 1)) :
    ∃ (h₀ : c - 1 < (level lt S k).length) (h₁ : c < (level lt S k).length),
      Active (k + 1) ((level lt S k)[c - 1]) ∧ Active (k + 1) ((level lt S k)[c]) := by
  have hbound := L.valid (i + 1) (Nat.succ_le_of_lt hi)
  have hc : c < (level lt S k).length := hb.trans_le hbound
  have hc' : c - 1 < (level lt S k).length := by omega
  exact ⟨hc', hc, next_noncut_active (by omega) hc
    (List.getElem?_eq_some_iff.mpr ⟨hc', rfl⟩)
    (List.getElem?_eq_some_iff.mpr ⟨hc, rfl⟩) (L.no_inner_cut hi ha hb)⟩

private theorem chunk_active {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i : ℕ}
    (hi : i < (level lt S (k + 1)).length) (hs : L.pos i + 1 < L.pos (i + 1)) :
    ∀ A ∈ frag (level lt S k) (L.pos i) (L.pos (i + 1)), Active (k + 1) A := by
  intro A hA
  let w := level lt S k
  let a := L.pos i
  let b := L.pos (i + 1)
  have hb : b ≤ w.length := L.valid (i + 1) (Nat.succ_le_of_lt hi)
  obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hA
  have hj' : j < b - a := by rwa [frag_length _ hb] at hj
  have hab : a + j < w.length := by omega
  have he : w[a + j] = A := by simpa [w, a, frag] using hval
  by_cases h : j = 0
  · obtain ⟨_, _, hact, _⟩ := chunk_neighbors L hi (c := a + 1) (by omega) hs
    subst j
    simp only [Nat.add_zero] at he
    have hact' : Active (k + 1) (w[a]'(by simpa using hab)) := by simpa only [Nat.add_sub_cancel] using hact
    exact he ▸ hact'
  · obtain ⟨_, _, _, hact⟩ := chunk_neighbors L hi (c := a + j) (by omega) (by omega)
    exact he ▸ hact

omit [DecidableEq α] in
private theorem equal_active_run_cut_impossible {r i : ℕ} {w : List (StrSym α)} {A : StrSym α}
    (hi : i + 1 < w.length) (hA : w[i]? = some A) (hB : w[i + 1]? = some A)
    (ha : Active r A) (hc : RunCut r w (i + 1)) : False := by
  rcases hc with h | h | ⟨_, _, hn⟩
  · omega
  · omega
  · exact hn ⟨A, A, by simpa using hA, hB, rfl, ha⟩

omit [DecidableEq α] in
private theorem crMax_le {w : List (StrSym α)} {k : ℕ}
    (h : ∀ A ∈ w, A.cr ≤ k) : StrSym.crMax w ≤ k := by
  induction w with
  | nil => simp [StrSym.crMax]
  | cons A w ih =>
    exact max_le (h A (by simp)) (ih fun B hB => h B (by simp [hB]))

private theorem frag_head {β : Type} (w : List β) {a b : ℕ}
    (hab : a < b) (hb : b ≤ w.length) (default : β) :
    (frag w a b).headD default = w[a]'(hab.trans_le hb) := by
  have hlen : 0 < b - a := by omega
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, frag, List.getElem?_take,
    if_pos hlen, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (hab.trans_le hb)]
  rfl

omit [DecidableEq α] in
private theorem block_no_interior_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    b ≤ w.length ∧ ∀ c, a < c → c < b → ¬ IsCut lt k w c := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := (congrArg Prod.snd heq)
  have hbLen : b ≤ w.length := (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1
  refine ⟨hbLen, ?_⟩
  intro c hac hcb hc
  have hcL : c ∈ L := mem_cuts.mpr ⟨by omega, hc⟩
  obtain ⟨i, hi, heqc⟩ := List.getElem_of_mem hcL
  have hsorted := List.pairwise_iff_getElem.mp (show L.Pairwise (· < ·) from cuts_increasing lt k w)
  rcases lt_trichotomy i j with hij | hij | hij
  · have hca : c < a := calc
      c = L[i] := heqc.symm
      _ < L[j] := hsorted i j hi hj' hij
      _ = a := ha
    exact (not_lt_of_ge hac.le) hca
  · subst i
    exact (lt_irrefl _) (ha.symm.trans heqc ▸ hac)
  · rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with he | hlt
    · subst i
      exact (lt_irrefl _) (heqc.symm.trans hb ▸ hcb)
    · have hbc : b < c := calc
        b = L[j + 1] := hb.symm
        _ < L[i] := hsorted (j + 1) i hlen hi hlt
        _ = c := heqc
      exact (not_lt_of_ge hcb.le) hbc


private theorem symbol_cr_le (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) : ∀ A ∈ level lt S k, A.cr ≤ k := by
  induction k with
  | zero =>
    intro A hA
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA
    rfl
  | succ k ih =>
    intro A hA
    obtain ⟨i, hi, hAi⟩ := List.getElem_of_mem hA
    let L := roundLayout lt S k
    let w := level lt S k
    let a := L.pos i
    let b := L.pos (i + 1)
    let g := frag w a b
    have hab : a < b := L.pos_strict (Nat.lt_succ_self i) hi
    have hb : b ≤ w.length := L.valid (i + 1) hi
    have hlabel : A = nextLabel (k + 1) g :=
      Option.some.inj ((List.getElem?_eq_some_iff.mpr ⟨hi, hAi⟩).symm.trans (L.symbol i hi))
    by_cases hlarge : a + 1 < b
    · have hgl : 2 ≤ g.length := by change 2 ≤ (frag w a b).length; rw [frag_length w hb]; omega
      have hact : ∀ B ∈ g, Active (k + 1) B := chunk_active L hi hlarge
      have hcr (B : StrSym α) (hBg : B ∈ g) : B.cr ≤ k := ih B (mem_of_mem_frag hBg)
      by_cases ho : (k + 1) % 2 = 1
      · let B := w[a]'(hab.trans_le hb)
        have hBg : B ∈ g := by
          have hh : 0 < g.length := by omega
          have he : g[0] = B := by simp [g, frag, B]
          exact he ▸ List.getElem_mem hh
        have hhead : g.headD (.tuple []) = B := frag_head w hab hb _
        rw [hlabel, nextLabel, if_pos ho, runRoot, if_pos hgl, hhead, StrSym.cr]
        exact Nat.sInf_le ⟨Nat.odd_iff.mpr ho, Nat.lt_succ_of_le (hcr B hBg), hact B hBg⟩
      · rw [hlabel, nextLabel, if_neg ho, if_pos hgl, StrSym.cr]
        exact Nat.sInf_le ⟨Nat.even_iff.mpr (by omega), Nat.lt_succ_of_le (crMax_le hcr), hact⟩
    · have hsmall : b = a + 1 := by omega
      have ha : a < w.length := hab.trans_le hb
      have he : g = [w[a]] := by change frag w a b = _; rw [hsmall, frag_single w ha]
      exact ((hlabel.trans (he ▸ nextLabel_single (k + 1) w[a])) ▸
        ih w[a] (List.getElem_mem ha)).trans (Nat.le_succ _)

private theorem new_label_absent_before {lt : ℕ → StrSym α → StrSym α → Prop}
    (hlt : IsOrderFamily lt) {S : List α} {k x y z : ℕ} {A : StrSym α}
    (hA : A.IsNonterminal) (hph : IsPhrase lt S (k + 1) x y A)
    (hlo : x < z) (hhi : z < y) (hz : z ∈ boundaries lt S k) :
    A ∉ level lt S k := by
  intro hm
  have hcr := symbol_cr_le lt S k A hm
  obtain ⟨j, hj, hx, hy⟩ := (lemma_4_7_creation_rounds_intrinsic S lt hlt _ _ _ A hA hph).1
  rw [← hx] at hlo
  rw [← hy] at hhi
  exact no_boundary_between lt S A.cr j (List.getElem?_eq_some_iff.mp hj).1 hlo hhi
    (boundary_back lt S hcr hz)

private theorem run_chunk_letters {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) (ho : (k + 1) % 2 = 1) {i : ℕ}
    (hi : i < (level lt S (k + 1)).length) :
    ∃ B : StrSym α,
      (∀ t, L.pos i ≤ t → t < L.pos (i + 1) → (level lt S k)[t]? = some B) ∧
      (Active (k + 1) B ↔ Active (k + 2) B) ∧
      ((level lt S (k + 1))[i]? =
        some (if 2 ≤ L.pos (i + 1) - L.pos i then .run B (L.pos (i + 1) - L.pos i) else B)) ∧
      (L.pos i + 1 < L.pos (i + 1) → Active (k + 1) B) := by
  let w := level lt S k
  let a := L.pos i
  let b := L.pos (i + 1)
  have hpos : a < b := L.pos_strict (Nat.lt_succ_self i) hi
  have hb : b ≤ w.length := L.valid (i + 1) hi
  have ha : a < w.length := hpos.trans_le hb
  let B := w[a]
  have hget : ∀ t, a ≤ t → t < b → w[t]? = some B := by
    intro t hat
    induction t, hat using Nat.le_induction with
    | base =>
      intro _
      exact List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩
    | succ t ht ih =>
      intro h
      have htw : t + 1 < w.length := h.trans_le hb
      have htn : t < b := by omega
      have hn : ¬ RunCut (k + 1) w (t + 1) := by
        have hn' := L.no_inner_cut hi (c := t + 1) (by change a < t + 1; omega) h
        simpa only [nextCut, if_pos ho] using hn'
      have hprev : w[t + 1 - 1]? = some B := by simpa only [Nat.add_sub_cancel] using ih htn
      have hcur : w[t + 1]? = some w[t + 1] := List.getElem?_eq_some_iff.mpr ⟨htw, rfl⟩
      have he := (runCut_nonlink (by omega) htw hprev hcur hn).1
      exact he.symm ▸ hcur
  have hell : ell (k + 1) = ell (k + 2) := by
    unfold ell
    have he : (k + 1 + 1) / 2 = (k + 2 + 1) / 2 := by omega
    rw [he]
  have hs := L.symbol i hi
  change _ = some (nextLabel (k + 1) (frag w a b)) at hs
  rw [nextLabel, if_pos ho, runRoot, frag_length w hb, frag_head w hpos hb] at hs
  refine ⟨B, hget, ?_, hs, ?_⟩
  · simp only [Active, hell]
  · intro h
    obtain ⟨_, _, hA, _⟩ := chunk_neighbors L hi (c := a + 1) (Nat.lt_succ_self _) h
    simpa only [Nat.add_sub_cancel] using hA

private theorem changed_chunk_fresh {lt : ℕ → StrSym α → StrSym α → Prop} (hlt : IsOrderFamily lt)
    {S : List α} {k i : ℕ} (L : RoundLayout lt S k) {A : StrSym α}
    (hi : (level lt S (k + 1))[i]? = some A) (hA : A.IsNonterminal)
    (hsize : L.pos i + 1 < L.pos (i + 1)) :
    A ∉ level lt S k := by
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have hp := L.valid (i + 1) hil
  have hmain : IsPhrase lt S (k + 1) (bnd lt S k (L.pos i)) (bnd lt S k (L.pos (i + 1))) A :=
    ⟨i, hi, L.boundary i hil.le, L.boundary (i + 1) hil⟩
  have h₁ : bnd lt S k (L.pos i) < bnd lt S k (L.pos i + 1) :=
    bnd_strict lt S k (Nat.lt_succ_self _) (hsize.le.trans hp)
  have h₂ := bnd_strict lt S k hsize hp
  exact new_label_absent_before hlt hA hmain h₁ h₂ (bnd_mem lt S k (hsize.le.trans hp))

private theorem no_equal_active_neighbors_succ (S : List α)
    (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt) (k : ℕ) (ho : Odd (k + 1))
    (i : ℕ) (A : StrSym α) (hi : (level lt S (k + 1))[i]? = some A)
    (hj : (level lt S (k + 1))[i + 1]? = some A) (hA : Active (k + 2) A) : False := by
  let L := roundLayout lt S k
  let w := level lt S k
  let a := L.pos i
  let b := L.pos (i + 1)
  let c := L.pos (i + 1 + 1)
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have hmod := Nat.odd_iff.mp ho
  have hab : a < b := L.pos_strict (Nat.lt_succ_self i) hi'
  have hbc : b < c := L.pos_strict (Nat.lt_succ_self (i + 1)) hj'
  have hc : c ≤ w.length := L.valid (i + 1 + 1) hj'
  have hcut : RunCut (k + 1) w b := by
    have hs := (L.cuts b).2 ⟨i + 1, hj'.le, rfl⟩
    simpa only [nextCut, if_pos hmod] using hs
  obtain ⟨B, hBget, hBactive, hBlabel, hBlarge⟩ := run_chunk_letters L hmod hi'
  obtain ⟨C, hCget, _, hClabel, _⟩ := run_chunk_letters L hmod hj'
  have he₁ : A = if 2 ≤ b - a then .run B (b - a) else B :=
    Option.some.inj (hi.symm.trans hBlabel)
  have he₂ : A = if 2 ≤ c - b then .run C (c - b) else C :=
    Option.some.inj (hj.symm.trans hClabel)
  have hprev : w[b - 1]? = some B := hBget (b - 1) (by omega) (by omega)
  have hpost : w[b]? = some C := hCget b le_rfl hbc
  have hforbid (he : B = C) (hact : Active (k + 1) B) : False := by
    have hbpos : b - 1 + 1 = b := by omega
    apply equal_active_run_cut_impossible (i := b - 1) (A := B)
    · rw [hbpos]; exact hbc.trans_le hc
    · exact hprev
    · rw [hbpos, he]; exact hpost
    · exact hact
    · rwa [hbpos]
  by_cases hleft : 2 ≤ b - a <;> by_cases hright : 2 ≤ c - b
  · rw [if_pos hleft] at he₁
    rw [if_pos hright] at he₂
    exact hforbid (StrSym.run.inj (he₁.symm.trans he₂)).1 (hBlarge (by change a + 1 < b; omega))
  · rw [if_pos hleft] at he₁
    rw [if_neg hright] at he₂
    have hnew : A.IsNonterminal := by simp [he₁, StrSym.IsNonterminal]
    exact changed_chunk_fresh hlt L hi hnew (by change a + 1 < b; omega)
      (List.mem_of_getElem? (he₂.symm ▸ hpost))
  · rw [if_neg hleft] at he₁
    rw [if_pos hright] at he₂
    have hnew : A.IsNonterminal := by simp [he₂, StrSym.IsNonterminal]
    exact changed_chunk_fresh hlt L hj hnew (by change b + 1 < c; omega)
      (List.mem_of_getElem? (he₁.symm ▸ hprev))
  · rw [if_neg hleft] at he₁
    rw [if_neg hright] at he₂
    exact hforbid (he₁.symm.trans he₂) (hBactive.mpr (he₁ ▸ hA))

private theorem no_equal_active_neighbors (S : List α)
    (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt) {k : ℕ} (hk : Odd k)
    (j : ℕ) (A B : StrSym α) (hA : (level lt S k)[j]? = some A)
    (hB : (level lt S k)[j + 1]? = some B) : ¬ (A = B ∧ Active (k + 1) A) := by
  rintro ⟨rfl, ha⟩
  cases k with
  | zero => simp at hk
  | succ k => exact no_equal_active_neighbors_succ S lt hlt k hk j A hA hB ha

omit [DecidableEq α] in
private theorem block_neighbors_active {lt : ℕ → StrSym α → StrSym α → Prop} {r a b j : ℕ}
    {w : List (StrSym α)} (hp : (a, b) ∈ blockIntervals lt r w) (ha : a ≤ j) (hb : j + 1 < b)
    {A B : StrSym α} (hA : w[j]? = some A) (hB : w[j + 1]? = some B) :
    Active r A ∧ Active r B := by
  obtain ⟨hbw, hn⟩ := block_no_interior_cut hp
  have hcut := hn (j + 1) (by omega) hb
  have hi : 0 < j + 1 := Nat.succ_pos _
  have hj : j + 1 < w.length := hb.trans_le hbw
  constructor
  · by_contra h
    exact hcut (Or.inr (Or.inr ⟨hi, hj, Or.inl ⟨A, by simpa using hA, h⟩⟩))
  · by_contra h
    exact hcut (Or.inr (Or.inr ⟨hi, hj, Or.inr (Or.inl ⟨B, hB, h⟩)⟩))

-- The first decreasing edge is the peak. An increasing edge after it
-- would force a local minimum and hence a cut inside the block.
omit [DecidableEq α] in
private theorem block_peak {lt : ℕ → StrSym α → StrSym α → Prop} {r a b : ℕ}
    {w : List (StrSym α)} (hp : (a, b) ∈ blockIntervals lt r w)
    (hr : IsStrictTotalOrder (StrSym α) (lt r))
    (hneq : ∀ j (A B : StrSym α), a ≤ j → j + 1 < b →
      w[j]? = some A → w[j + 1]? = some B → A ≠ B) :
    ∃ t, a ≤ t ∧ t < b ∧
      (∀ j (A B : StrSym α), a ≤ j → j < t → w[j]? = some A →
        w[j + 1]? = some B → lt r A B) ∧
      (∀ j (A B : StrSym α), t ≤ j → j + 1 < b → w[j]? = some A →
        w[j + 1]? = some B → lt r B A) := by
  classical
  let horder := hr
  let Down (j : ℕ) := ∃ A B, w[j]? = some A ∧ w[j + 1]? = some B ∧ lt r B A
  obtain ⟨hab, hbw⟩ := block_valid hp
  have hn := (block_no_interior_cut hp).2
  have hcmp (j : ℕ) (A B : StrSym α) (hj : a ≤ j) (hjb : j + 1 < b)
      (hA : w[j]? = some A) (hB : w[j + 1]? = some B) : lt r A B ∨ lt r B A := by
    rcases trichotomous_of (lt r) A B with h | h | h
    · exact Or.inl h
    · exact (hneq j A B hj hjb hA hB h).elim
    · exact Or.inr h
  have hup (j : ℕ) (A B : StrSym α) (hj : a ≤ j) (hjb : j + 1 < b)
      (hA : w[j]? = some A) (hB : w[j + 1]? = some B) (hd : ¬ Down j) : lt r A B :=
    (hcmp j A B hj hjb hA hB).resolve_right fun h => hd ⟨A, B, hA, hB, h⟩
  have hstep (j : ℕ) (hj : a ≤ j) (hjb : j + 1 + 1 < b) (hdown : Down j) :
      Down (j + 1) := by
    obtain ⟨A, B, hA, hB, hBA⟩ := hdown
    have hidx := hjb.trans_le hbw
    let C := w[j + 1 + 1]
    have hC : w[j + 1 + 1]? = some C := List.getElem?_eq_some_iff.mpr ⟨hidx, rfl⟩
    refine ⟨B, C, hB, hC, (hcmp (j + 1) B C (by omega) hjb hB hC).resolve_left ?_⟩
    intro hBC
    apply hn (j + 1 + 1) (by omega) hjb
    exact Or.inr (Or.inr ⟨by omega, hidx, Or.inr (Or.inr ⟨by omega, A, B, C,
      by simpa using hA, by simpa using hB, hC, hBA, hBC⟩)⟩)
  by_cases h : ∃ j, a ≤ j ∧ j + 1 < b ∧ Down j
  · let t := Nat.find h
    have ht : a ≤ t ∧ t + 1 < b ∧ Down t := Nat.find_spec h
    refine ⟨t, ht.1, by omega, ?_, ?_⟩
    · intro j A B hja hj hA hB
      have hjb : j + 1 < b := by omega
      exact hup j A B hja hjb hA hB (fun hd => Nat.find_min h hj ⟨hja, hjb, hd⟩)
    · have hdown (j : ℕ) (hj : t ≤ j) (hjb : j + 1 < b) : Down j := by
        induction j, hj using Nat.le_induction with
        | base => exact ht.2.2
        | succ j hprev ih =>
          exact hstep j (ht.1.trans hprev) hjb (ih (by omega))
      intro j A B hj hjb hA hB
      obtain ⟨A', B', hA', hB', h⟩ := hdown j hj hjb
      rw [hA, Option.some.injEq] at hA'
      rw [hB, Option.some.injEq] at hB'
      exact hA' ▸ hB' ▸ h
  · refine ⟨b - 1, by omega, by omega, ?_, ?_⟩
    · intro j A B hja hj hA hB
      have hjb : j + 1 < b := by omega
      exact hup j A B hja hjb hA hB (fun hd => h ⟨j, hja, hjb, hd⟩)
    · intro j A B hj hjb hA hB
      omega

theorem solution {α : Type} [DecidableEq α] (S : List α)
    (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt) (k : ℕ) (hk : Odd k) :
    (∀ j (A B : StrSym α), (level lt S k)[j]? = some A → (level lt S k)[j + 1]? = some B →
      ¬ (A = B ∧ Active (k + 1) A)) ∧
    (∀ p ∈ blockIntervals lt (k + 1) (level lt S k),
      (∀ j (A B : StrSym α), p.1 ≤ j → j + 1 < p.2 → (level lt S k)[j]? = some A →
        (level lt S k)[j + 1]? = some B → A ≠ B) ∧
      ∃ t, p.1 ≤ t ∧ t < p.2 ∧
        (∀ j (A B : StrSym α), p.1 ≤ j → j < t → (level lt S k)[j]? = some A →
          (level lt S k)[j + 1]? = some B → lt (k + 1) A B) ∧
        (∀ j (A B : StrSym α), t ≤ j → j + 1 < p.2 → (level lt S k)[j]? = some A →
          (level lt S k)[j + 1]? = some B → lt (k + 1) B A)) := by
  have hfirst := no_equal_active_neighbors S lt hlt hk
  refine ⟨hfirst, ?_⟩
  rintro ⟨a, b⟩ hp
  have hneq (j : ℕ) (A B : StrSym α) (hja : a ≤ j) (hjb : j + 1 < b)
      (hA : (level lt S k)[j]? = some A) (hB : (level lt S k)[j + 1]? = some B) : A ≠ B :=
    fun he => hfirst j A B hA hB ⟨he, (block_neighbors_active hp hja hjb hA hB).1⟩
  have ho := Nat.odd_iff.mp hk
  have hr := hlt.strictTotal (k + 1) (Nat.even_iff.mpr (by omega)) (by omega)
  exact ⟨hneq, block_peak hp hr hneq⟩
