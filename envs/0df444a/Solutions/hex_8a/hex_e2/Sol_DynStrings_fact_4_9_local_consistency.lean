-- Prove2me | solution 1 for DynStrings.fact_4_9_local_consistency
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T18:52:52.271147+00:00
-- url     : https://prove2.me/submissions/d993dc2f-2d0d-4788-9d93-f1cc33badc68

import Definitions.hex_1b.hex_4c.Def_DynStrings_Parse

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

private theorem runPiece_preserves (k : ℕ) {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) :
    StrSym.valL (runPiece k g) = StrSym.valL g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [runPiece]
    split
    next _ =>
      have he : A :: g = List.replicate (A :: g).length A :=
        List.eq_replicate_of_mem (fun B hB => group_eq_head hg hB)
      have he' := congrArg StrSym.valL he
      rw [valL_replicate] at he'
      simpa [StrSym.valL, StrSym.val] using he'.symm
    next _ => rfl

private theorem runRound_as_flatMap (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (w.splitBy (fun a b => decide (a = b))).flatMap (runPiece k) := by
  unfold runRound
  apply List.flatMap_congr
  intro g _
  cases g <;> simp only [runPiece]

private theorem val_runRound (k : ℕ) (w : List (StrSym α)) :
    StrSym.valL (runRound k w) = StrSym.valL w := by
  let G := w.splitBy (fun a b : StrSym α => decide (a = b))
  have h : StrSym.valL (runRound k w) = StrSym.valL G.flatten := by
    rw [runRound_as_flatMap]
    change StrSym.valL (G.flatMap (runPiece k)) = _
    rw [List.flatMap_def, valL_flatten, List.map_map, valL_flatten]
    congr 1
    apply List.map_congr_left
    intro g hg
    exact runPiece_preserves k hg
  simpa only [G, List.flatten_splitBy] using h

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
private theorem val_blockRound (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) : StrSym.valL (blockRound lt k w) = StrSym.valL w := by
  obtain ⟨L, hL, hl⟩ := cuts_endpoints lt k w
  have hne : cuts lt k w ≠ [] := by simp [hL]
  have hlen : (blockRound lt k w).length = (cuts lt k w).length - 1 := by
    rw [block_as_map, blockIntervals, List.length_map, List.length_zip, hL]
    simp
  have hj : (blockRound lt k w).length < (cuts lt k w).length := by
    rw [hL] at hlen ⊢
    simp at hlen ⊢
    omega
  have hlast : (cuts lt k w).getLast hne = w.length := by simpa [hL] using hl
  have hidx : (cuts lt k w)[(blockRound lt k w).length] = w.length := calc
    _ = (cuts lt k w).getLast hne :=
      by simp only [List.getLast_eq_getElem, hlen]
    _ = _ := hlast
  have h := block_prefix lt k w hj
  simpa only [List.take_length, hidx] using h

private theorem val_level (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : StrSym.valL (level lt X k) = X := by
  induction k with
  | zero =>
    rw [level]
    induction X with
    | nil => rfl
    | cons a X ih => simp [StrSym.valL, StrSym.val, ih]
  | succ k ih =>
    rw [level, DynStrings.round]
    split
    · rw [val_runRound, ih]
    · rw [val_blockRound, ih]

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

private theorem bnd_inj (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) (h : bnd lt X k i = bnd lt X k j) : i = j :=
  le_antisymm ((bnd_order lt X k hi hj).1 h.le) ((bnd_order lt X k hj hi).1 h.ge)

private theorem bnd_full (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : bnd lt X k (level lt X k).length = X.length := by
  simp [bnd, val_level]

private theorem transfer_level_fragment (lt : ℕ → StrSym α → StrSym α → Prop)
    (X Y : List α) (k : ℕ) {a b : ℕ} (hab : a < b) (hb : b ≤ (level lt X k).length)
    (shift : ℕ → ℕ)
    (htransfer : ∀ i, a ≤ i → i < b → ∀ A : StrSym α,
      IsPhrase lt X k (bnd lt X k i) (bnd lt X k (i + 1)) A →
      IsPhrase lt Y k (shift (bnd lt X k i)) (shift (bnd lt X k (i + 1))) A) :
    ∃ j, j + (b - a) ≤ (level lt Y k).length ∧
      bnd lt Y k j = shift (bnd lt X k a) ∧
      bnd lt Y k (j + (b - a)) = shift (bnd lt X k b) ∧
      frag (level lt Y k) j (j + (b - a)) = frag (level lt X k) a b := by
  let u := level lt X k
  let v := level lt Y k
  let n := b - a
  have hmatch (i : ℕ) (hi : i < n) :
      ∃ j < v.length, v[j]? = u[a + i]? ∧ bnd lt Y k j = shift (bnd lt X k (a + i)) ∧
      bnd lt Y k (j + 1) = shift (bnd lt X k (a + i + 1)) := by
    have hui : a + i < u.length := by dsimp [u, n] at *; omega
    obtain ⟨j, hj, hp, hq⟩ := htransfer (a + i) (by omega) (by dsimp [n] at hi; omega) u[a + i]
      ⟨a + i, List.getElem?_eq_getElem hui, rfl, rfl⟩
    exact ⟨j, (List.getElem?_eq_some_iff.mp hj).1, hj.trans (List.getElem?_eq_getElem hui).symm, hp, hq⟩
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨j, hj, _, hstart, _⟩ := hmatch 0 hn
  simp only [Nat.add_zero] at hstart
  have hscan (i : ℕ) (hi : i ≤ n) :
      j + i ≤ v.length ∧ bnd lt Y k (j + i) = shift (bnd lt X k (a + i)) ∧
      (∀ t < i, v[j + t]? = u[a + t]?) := by
    induction i with
    | zero => simpa using And.intro hj.le hstart
    | succ i ih =>
      obtain ⟨hji, hjcut, hprev⟩ := ih (by omega)
      obtain ⟨j', hj', hval, hjcut', hnext⟩ := hmatch i (by omega)
      have he : j' = j + i := bnd_inj lt Y k hj'.le hji (hjcut'.trans hjcut.symm)
      subst j'
      refine ⟨by omega, by simpa [Nat.add_assoc] using hnext, ?_⟩
      intro t ht
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | h
      · exact hval
      · exact hprev t h
  obtain ⟨hjn, hcut, hword⟩ := hscan n le_rfl
  have haN : a + n = b := by dsimp [n]; omega
  refine ⟨j, hjn, hstart, by simpa only [haN] using hcut, ?_⟩
  have hvfrag : (frag v j (j + n)).length = n := by rw [frag_length v hjn]; omega
  have hufrag : (frag u a b).length = n := frag_length u hb
  apply List.ext_getElem (hvfrag.trans hufrag.symm)
  intro i hi hi'
  have hin : i < n := hvfrag ▸ hi
  have hv : j + i < v.length := by omega
  have hu : a + i < u.length := by dsimp [u, n] at *; omega
  have h := hword i hin
  rw [List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hu, Option.some.injEq] at h
  simpa only [frag, List.getElem_take, List.getElem_drop] using h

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

private theorem next_boundary_iff (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) (L : RoundLayout lt S k) {i : ℕ}
    (hi : i ≤ (level lt S k).length) :
    bnd lt S k i ∈ boundaries lt S (k + 1) ↔ nextCut lt (k + 1) (level lt S k) i := by
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (L.cuts i).2 ⟨j, hj',
      bnd_inj lt S k (L.valid j hj') hi ((L.boundary j hj').symm.trans hji)⟩
  · intro h
    obtain ⟨j, hj, hji⟩ := (L.cuts i).1 h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      (L.boundary j hj).trans (congrArg (bnd lt S k) hji)⟩

private structure LocalAgreement (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k s t lo hi : ℕ) : Prop where
  cut : ∀ x, lo ≤ x → x ≤ hi →
    (s + x ∈ boundaries lt S k ↔ t + x ∈ boundaries lt S k)
  phrase : ∀ x y A, lo ≤ x → x ≤ y → y ≤ hi →
    (IsPhrase lt S k (s + x) (s + y) A ↔ IsPhrase lt S k (t + x) (t + y) A)

private theorem LocalAgreement.swap {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k s t lo hi : ℕ} (h : LocalAgreement lt S k s t lo hi) :
    LocalAgreement lt S k t s lo hi :=
  ⟨fun x hx hy => (h.cut x hx hy).symm, fun x y A hx hxy hy => (h.phrase x y A hx hxy hy).symm⟩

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

private theorem phrase_ending_get (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k j p : ℕ) (hj : j ≤ (level lt S k).length) {A : StrSym α}
    (h : IsPhrase lt S k p (bnd lt S k j) A) :
    (level lt S k)[j - 1]? = some A := by
  obtain ⟨i, hi, _, he⟩ := h
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have hidx := bnd_inj lt S k (Nat.succ_le_of_lt hi') hj he
  rwa [show j - 1 = i by omega]

private theorem phrase_starting_get (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k j q : ℕ) (hj : j ≤ (level lt S k).length) {A : StrSym α}
    (h : IsPhrase lt S k (bnd lt S k j) q A) :
    (level lt S k)[j]? = some A := by
  obtain ⟨i, hi, he, _⟩ := h
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  rwa [← bnd_inj lt S k hi'.le hj he]

private theorem boundary_step_forward (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (S : List α) (k s t lo hi x : ℕ)
    (agreement : LocalAgreement lt S k s t lo hi)
    (hleft : lo + 2 * ⌊ell (k + 1)⌋₊ ≤ x) (hright : x + ⌊ell (k + 1)⌋₊ ≤ hi)
    (hs₀ : 0 < s + x) (hs : s + x < S.length)
    (ht₀ : 0 < t + x) (ht : t + x < S.length)
    (hS : s + x ∈ boundaries lt S (k + 1)) : t + x ∈ boundaries lt S (k + 1) := by
  let w := level lt S k
  let R := ⌊ell (k + 1)⌋₊
  let L := roundLayout lt S k
  obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hS
  have hu' := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  let j := L.pos u
  have hj : j ≤ w.length := L.valid u hu'
  have hSrc : bnd lt S k j = s + x := (L.boundary u hu').symm.trans huEq
  have hCut : nextCut lt (k + 1) w j := (L.cuts j).2 ⟨u, hu', rfl⟩
  have hOldS : s + x ∈ boundaries lt S k :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hSrc⟩
  obtain ⟨j', hj', hDst⟩ := Finset.mem_image.mp
    ((agreement.cut x (by omega) (by omega)).mp hOldS)
  have hjle : j' ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hj')
  have hj₀ : 0 < j := by
    by_contra! h
    have he : j = 0 := by omega
    simp [he, bnd, StrSym.valL] at hSrc
    omega
  have hjn : j < w.length := by
    by_contra! h
    have he : j = w.length := by omega
    rw [he, bnd_full] at hSrc
    omega
  have hj'₀ : 0 < j' := by
    by_contra! h
    have he : j' = 0 := by omega
    simp [he, bnd, StrSym.valL] at hDst
    omega
  have hj'n : j' < w.length := by
    by_contra! h
    have he : j' = w.length := by omega
    rw [he, bnd_full] at hDst
    omega
  by_contra hN
  have hnoCut : ¬ nextCut lt (k + 1) w j' := by
    intro h
    exact hN (hDst ▸ (next_boundary_iff lt S k L hjle).2 h)
  have hleftJ : j' - 1 < w.length := by omega
  let A := w[j' - 1]
  let B := w[j']
  have hA : w[j' - 1]? = some A := List.getElem?_eq_getElem hleftJ
  have hB : w[j']? = some B := List.getElem?_eq_getElem hj'n
  obtain ⟨hactA, hactB⟩ := next_noncut_active hj'₀ hj'n hA hB hnoCut
  have hAl : A.len ≤ R := Nat.le_floor hactA
  have hBl : B.len ≤ R := Nat.le_floor hactB
  have hALeq : bnd lt S k (j' - 1) = t + (x - A.len) := by
    have hstep := bnd_step lt S k (j' - 1) hleftJ
    change bnd lt S k (j' - 1 + 1) = bnd lt S k (j' - 1) + A.len at hstep
    rw [show j' - 1 + 1 = j' by omega, hDst] at hstep
    omega
  have hBReq : bnd lt S k (j' + 1) = t + (x + B.len) := by
    have hstep := bnd_step lt S k j' hj'n
    change bnd lt S k (j' + 1) = bnd lt S k j' + B.len at hstep
    omega
  have hAP : IsPhrase lt S k (t + (x - A.len)) (t + x) A :=
    ⟨j' - 1, hA, hALeq, by simpa only [show j' - 1 + 1 = j' by omega] using hDst⟩
  have hBP : IsPhrase lt S k (t + x) (t + (x + B.len)) B := ⟨j', hB, hDst, hBReq⟩
  have hAPS := (agreement.phrase (x - A.len) x A (by omega) (by omega) (by omega)).mpr hAP
  have hBPS := (agreement.phrase x (x + B.len) B (by omega) (by omega) (by omega)).mpr hBP
  have hAS : w[j - 1]? = some A := phrase_ending_get lt S k j _ hj (hSrc ▸ hAPS)
  have hBS : w[j]? = some B := phrase_starting_get lt S k j _ hj (hSrc ▸ hBPS)
  by_cases hodd : (k + 1) % 2 = 1
  · have hrLink := runCut_nonlink hj'₀ hj'n hA hB (by simpa [nextCut, hodd] using hnoCut)
    have hrCut : RunCut (k + 1) w j := by simpa [nextCut, hodd] using hCut
    rcases hrCut with h | h | ⟨_, _, hnot⟩
    · omega
    · omega
    · exact hnot ⟨A, B, hAS, hBS, hrLink⟩
  · have hblk : IsCut lt (k + 1) w j := by simpa [nextCut, hodd] using hCut
    have hneq : Even (k + 1) := Nat.even_iff.mpr (by omega)
    have hk₂ : 2 ≤ k + 1 := by omega
    rcases hblk with h | h | ⟨_, _, ⟨A', he, hp⟩ | ⟨B', he, hp⟩ | hmin⟩
    · omega
    · omega
    · exact hp (Option.some.inj (hAS.symm.trans he) ▸ hactA)
    · exact hp (Option.some.inj (hBS.symm.trans he) ▸ hactB)
    · obtain ⟨hj₂, D, A', B', hD, heA, heB, hAD, hAB⟩ := hmin
      rw [hAS] at heA
      rw [hBS] at heB
      have heA' := Option.some.inj heA
      have heB' := Option.some.inj heB
      subst A' B'
      have hactD : Active (k + 1) D := by
        by_contra h
        let inst : IsStrictTotalOrder (StrSym α) (lt (k + 1)) := hlt.strictTotal _ hneq hk₂
        exact asymm hAD (hlt.pausedFirst _ hneq hk₂ D A h hactA)
      have hDl : D.len ≤ R := Nat.le_floor hactD
      obtain ⟨uA, huA, heAl, heAr⟩ := hAPS
      have huA' := (List.getElem?_eq_some_iff.mp huA).1
      have heuA : uA + 1 = j := bnd_inj lt S k huA' hj (heAr.trans hSrc.symm)
      have heSub : bnd lt S k (j - 1) = s + (x - A.len) := by
        rwa [show j - 1 = uA by omega]
      have hDD : bnd lt S k (j - 2) = s + (x - A.len - D.len) := by
        have hdIdx : j - 2 < w.length := by omega
        have heD := (List.getElem?_eq_some_iff.mp hD).2
        have hstep := bnd_step lt S k (j - 2) hdIdx
        rw [show j - 2 + 1 = j - 1 by omega, heSub, heD] at hstep
        omega
      have hdP : IsPhrase lt S k (s + (x - A.len - D.len)) (s + (x - A.len)) D :=
        ⟨j - 2, hD, hDD, by simpa only [show j - 2 + 1 = j - 1 by omega] using heSub⟩
      have hdP' := (agreement.phrase (x - A.len - D.len) (x - A.len) D
        (by omega) (by omega) (by omega)).mp hdP
      obtain ⟨d, hd, _, hde⟩ := hdP'
      have hd' := (List.getElem?_eq_some_iff.mp hd).1
      have hdist : d + 1 = j' - 1 := bnd_inj lt S k hd' hleftJ.le (hde.trans hALeq.symm)
      have hdS : w[j' - 2]? = some D := by rwa [show j' - 2 = d by omega]
      apply hnoCut
      rw [nextCut, if_neg hodd]
      exact Or.inr (Or.inr ⟨hj'₀, hj'n, Or.inr (Or.inr
        ⟨by omega, D, A, B, hdS, hA, hB, hAD, hAB⟩)⟩)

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

private theorem phrase_step_forward (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k s t lo hi x y : ℕ) (agreement : LocalAgreement lt S k s t lo hi)
    (hx : lo ≤ x) (hxy : x ≤ y) (hy : y ≤ hi)
    (currentCuts : ∀ z, x ≤ z → z ≤ y →
      (s + z ∈ boundaries lt S (k + 1) ↔ t + z ∈ boundaries lt S (k + 1)))
    {A : StrSym α} (hA : IsPhrase lt S (k + 1) (s + x) (s + y) A) :
    IsPhrase lt S (k + 1) (t + x) (t + y) A := by
  let L := roundLayout lt S k
  let w := level lt S k
  let nw := level lt S (k + 1)
  obtain ⟨j, hj, hSrcX, hSrcY⟩ := hA
  have hj' : j < nw.length := (List.getElem?_eq_some_iff.mp hj).1
  have hSrc₀ : s + x ∈ boundaries lt S (k + 1) :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj'.le), hSrcX⟩
  have hSrc₁ : s + y ∈ boundaries lt S (k + 1) :=
    Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hj'), hSrcY⟩
  obtain ⟨i, hi, hDstX⟩ := Finset.mem_image.mp ((currentCuts x le_rfl hxy).mp hSrc₀)
  obtain ⟨i', hi', hDstY⟩ := Finset.mem_image.mp ((currentCuts y hxy le_rfl).mp hSrc₁)
  have hin : i ≤ nw.length := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hi'n : i' ≤ nw.length := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
  have hxy' : x < y := by
    have hh : bnd lt S (k + 1) j < bnd lt S (k + 1) (j + 1) :=
      bnd_strict lt S (k + 1) (Nat.lt_succ_self j) hj'
    rw [hSrcX, hSrcY] at hh
    omega
  have hii' : i < i' := by
    by_contra! h
    have hh := (bnd_order lt S (k + 1) hi'n hin).2 h
    omega
  have hnext : i' = i + 1 := by
    by_contra! h
    have hi₀ : i + 1 < i' := by omega
    have hiPlus : i + 1 ≤ (level lt S (k + 1)).length := hi₀.le.trans hi'n
    have hnew₀ : bnd lt S (k + 1) i < bnd lt S (k + 1) (i + 1) :=
      bnd_strict lt S (k + 1) (Nat.lt_succ_self i) hiPlus
    have hnew₁ := bnd_strict lt S (k + 1) hi₀ hi'n
    let z := bnd lt S (k + 1) (i + 1) - t
    have hz : t + z = bnd lt S (k + 1) (i + 1) := by dsimp [z]; omega
    have hzx : x < z := by omega
    have hzy : z < y := by omega
    have hD : t + z ∈ boundaries lt S (k + 1) :=
      Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hiPlus), hz.symm⟩
    exact no_boundary_between lt S (k + 1) j hj'
      (by omega : bnd lt S (k + 1) j < s + z)
      (by omega : s + z < bnd lt S (k + 1) (j + 1))
      ((currentCuts z hzx.le hzy.le).mpr hD)
  have hi₀ : i < nw.length := hii'.trans_le hi'n
  let a := L.pos j
  let b := L.pos (j + 1)
  have ha : a ≤ w.length := L.valid j hj'.le
  have hb : b ≤ w.length := L.valid (j + 1) hj'
  have haS : bnd lt S k a = s + x := (L.boundary j hj'.le).symm.trans hSrcX
  have hbS : bnd lt S k b = s + y := (L.boundary (j + 1) hj').symm.trans hSrcY
  have hab : a < b := by
    by_contra! h
    have hh := (bnd_order lt S k hb ha).2 h
    omega
  obtain ⟨c, hc, hcS, hdS, heFrag⟩ := transfer_level_fragment lt S S k hab hb (fun z => t + (z - s)) (by
    intro j₀ hj₀ hjb B hB
    have hj₁ : j₀ ≤ w.length := by omega
    have hj₂ : j₀ + 1 ≤ w.length := by omega
    have hlo := (bnd_order lt S k ha hj₁).2 hj₀
    have hhi := (bnd_order lt S k hj₂ hb).2 (Nat.succ_le_of_lt hjb)
    have hxy := (bnd_order lt S k hj₁ hj₂).2 (Nat.le_succ j₀)
    let p := bnd lt S k j₀ - s
    let q := bnd lt S k (j₀ + 1) - s
    have hp : s + p = bnd lt S k j₀ := by dsimp [p]; omega
    have hq : s + q = bnd lt S k (j₀ + 1) := by dsimp [q]; omega
    have h := agreement.phrase p q B (by omega) (by omega) (by omega)
    exact h.mp (by rwa [hp, hq]))
  have hcS' : bnd lt S k c = t + x := by rw [hcS, haS, Nat.add_sub_cancel_left]
  have hdS' : bnd lt S k (c + (b - a)) = t + y := by
    rw [hdS, hbS, Nat.add_sub_cancel_left]
  have hposc : L.pos i = c := bnd_inj lt S k (L.valid i hi₀.le) (by omega)
    ((L.boundary i hi₀.le).symm.trans (hDstX.trans hcS'.symm))
  have hposd : L.pos (i + 1) = c + (b - a) := bnd_inj lt S k (L.valid (i + 1) hi₀) hc
    ((L.boundary (i + 1) hi₀).symm.trans (hnext ▸ hDstY.trans hdS'.symm))
  have hsym := L.symbol i hi₀
  rw [hposc, hposd, heFrag] at hsym
  have hAeq : A = nextLabel (k + 1) (frag w a b) :=
    Option.some.inj (hj.symm.trans (L.symbol j hj'))
  exact ⟨i, hsym.trans (congrArg some hAeq.symm), hDstX, hnext ▸ hDstY⟩

private noncomputable def margin (k : ℕ) : ℕ :=
  ⌊(if k % 2 = 1 then 7 else 8) * ell k⌋₊

private theorem ell_mono : Monotone ell := by
  intro i j hij
  unfold ell
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem margin_pos (k : ℕ) : 0 < margin k := by
  have hell : (3 / 4 : ℝ) ≤ ell k := by
    have h : ell 0 = (3 / 4 : ℝ) := by norm_num [ell]
    rw [← h]
    exact ell_mono (Nat.zero_le _)
  unfold margin
  split <;> exact Nat.le_floor (by push_cast; linarith)

private theorem margin_step (k : ℕ) : margin k + ⌊ell (k + 1)⌋₊ ≤ margin (k + 1) := by
  have hpos (k : ℕ) : 0 ≤ ell k := by unfold ell; positivity
  unfold margin
  apply Nat.le_floor
  push_cast
  by_cases ho : (k + 1) % 2 = 1
  · have he : k % 2 ≠ 1 := by omega
    simp only [he, ho, if_false, if_true]
    have hE : ell (k + 1) = ell k * (4 / 3 : ℝ) := by
      unfold ell
      rw [show (((((k + 1) + 1) / 2 : ℕ) : ℤ) - 1) =
        ((((k + 1) / 2 : ℕ) : ℤ) - 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
    have h₁ := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (hpos k))
    have h₂ := Nat.floor_le (hpos (k + 1))
    rw [hE] at *
    linarith only [h₁, h₂]
  · have he : k % 2 = 1 := by omega
    simp only [he, ho, if_true, if_false]
    have hE : ell (k + 1) = ell k := by unfold ell; congr 1; omega
    have h₁ := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (hpos k))
    have h₂ := Nat.floor_le (hpos (k + 1))
    linarith only [h₁, h₂, hE]

private theorem bnd_zero_level (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) {i : ℕ} (hi : i ≤ S.length) : bnd lt S 0 i = i := by
  unfold bnd
  rw [level, ← List.map_take]
  change (StrSym.valL (level lt (S.take i) 0)).length = i
  rw [val_level, List.length_take_of_le hi]

private theorem boundary_zero_level (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) {i : ℕ} (hi : i ≤ S.length) : i ∈ boundaries lt S 0 :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by simpa [level] using Nat.lt_succ_of_le hi),
    bnd_zero_level lt S hi⟩

private theorem level_zero_phrase_transfer (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (s t n : ℕ) (_hs : s + n ≤ S.length) (ht : t + n ≤ S.length)
    (he : frag S s (s + n) = frag S t (t + n))
    {x y : ℕ} (_hxy : x ≤ y) (hyn : y ≤ n) {A : StrSym α}
    (h : IsPhrase lt S 0 (s + x) (s + y) A) : IsPhrase lt S 0 (t + x) (t + y) A := by
  obtain ⟨j, hj, hx, hy⟩ := h
  have hj' : j < S.length := by
    simpa only [level, List.length_map] using (List.getElem?_eq_some_iff.mp hj).1
  rw [bnd_zero_level lt S hj'.le] at hx
  rw [bnd_zero_level lt S hj'] at hy
  have hexy : y = x + 1 := by omega
  have hxn : x < n := by omega
  have hget := congrArg (fun w : List α => w[x]?) he
  simp only [frag, Nat.add_sub_cancel_left, List.getElem?_take, if_pos hxn,
    List.getElem?_drop] at hget
  refine ⟨t + x, ?_, bnd_zero_level lt S (by omega), ?_⟩
  · simp only [level, List.getElem?_map] at hj ⊢
    rwa [← hget, ← hx]
  · rw [bnd_zero_level lt S (by omega)]
    omega

-- Shrinking the margin expands the usable interval inside the same outer window.
private theorem window_match (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (S : List α) (k : ℕ) :
    ∀ s t n r : ℕ, s + n ≤ S.length → t + n ≤ S.length →
      frag S s (s + n) = frag S t (t + n) → margin k ≤ r →
      LocalAgreement lt S k s t (2 * r) (n - r) := by
  induction k with
  | zero =>
    intro s t n r hs ht he _
    refine ⟨?_, ?_⟩
    · intro x hx hy
      exact ⟨fun _ => boundary_zero_level lt S (by omega),
        fun _ => boundary_zero_level lt S (by omega)⟩
    · intro x y A hx hxy hy
      exact ⟨level_zero_phrase_transfer lt S s t n hs ht he hxy (by omega),
        level_zero_phrase_transfer lt S t s n ht hs he.symm hxy (by omega)⟩
  | succ k ih =>
    intro s t n r hs ht he hr
    let d := ⌊ell (k + 1)⌋₊
    let r' := r - d
    have h' : margin k + d ≤ r := (margin_step k).trans hr
    have hm : margin k ≤ r' := by dsimp [r']; omega
    have hsplit : r' + d = r := by dsimp [r']; omega
    have hrpos : 0 < r := (margin_pos _).trans_le hr
    have hprev := ih s t n r' hs ht he hm
    have hcuts (x : ℕ) (hlo : 2 * r ≤ x) (hhi : x ≤ n - r) :
        s + x ∈ boundaries lt S (k + 1) ↔ t + x ∈ boundaries lt S (k + 1) := by
      have hx₁ : 2 * r' + 2 * ⌊ell (k + 1)⌋₊ ≤ x := by change 2 * r' + 2 * d ≤ x; omega
      have hx₂ : x + ⌊ell (k + 1)⌋₊ ≤ n - r' := by change x + d ≤ n - r'; omega
      exact ⟨boundary_step_forward lt hlt S k s t _ _ x hprev hx₁ hx₂
          (by omega) (by omega) (by omega) (by omega),
        boundary_step_forward lt hlt S k t s _ _ x hprev.swap hx₁ hx₂
          (by omega) (by omega) (by omega) (by omega)⟩
    refine ⟨hcuts, ?_⟩
    intro x y A hx hxy hy
    have hx' : 2 * r' ≤ x := by omega
    have hy' : y ≤ n - r' := by omega
    have hsub (z : ℕ) (hz₁ : x ≤ z) (hz₂ : z ≤ y) :=
      hcuts z (hx.trans hz₁) (hz₂.trans hy)
    exact ⟨phrase_step_forward lt S k s t _ _ x y hprev hx' hxy hy' hsub,
      phrase_step_forward lt S k t s _ _ x y hprev.swap hx' hxy hy'
        (fun z hz₁ hz₂ => (hsub z hz₁ hz₂).symm)⟩

theorem solution {α : Type} [DecidableEq α] (S : List α)
    (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt) (k m a : ℕ)
    (ha : ⌊8 * ell k⌋₊ ≤ a) (i i' : ℕ) (hi : m + 2 * a ≤ i) (hin : i + a ≤ S.length)
    (hi' : m + 2 * a ≤ i') (hin' : i' + a ≤ S.length)
    (heq : frag S (i - m - 2 * a) (i + a) = frag S (i' - m - 2 * a) (i' + a)) :
    (i ∈ boundaries lt S k → i' ∈ boundaries lt S k) ∧
    ∀ A : StrSym α, IsPhrase lt S k (i - m) i A → IsPhrase lt S k (i' - m) i' A := by
  let s := i - m - 2 * a
  let t := i' - m - 2 * a
  let n := m + 3 * a
  have hs : s + n = i + a := by dsimp [s, n]; omega
  have ht : t + n = i' + a := by dsimp [t, n]; omega
  have hm : margin k ≤ a := by
    apply le_trans _ ha
    unfold margin
    split
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) (by unfold ell; positivity))
    · exact le_rfl
  have h := window_match lt hlt S k s t n a (hs ▸ hin) (ht ▸ hin') (by rwa [hs, ht]) hm
  have hxy : 2 * a ≤ m + 2 * a := by omega
  have hyn : m + 2 * a ≤ n - a := by dsimp [n]; omega
  have ei : s + (m + 2 * a) = i := by dsimp [s]; omega
  have ei' : t + (m + 2 * a) = i' := by dsimp [t]; omega
  have ex : s + 2 * a = i - m := by dsimp [s]; omega
  have ex' : t + 2 * a = i' - m := by dsimp [t]; omega
  exact ⟨by simpa only [ei, ei'] using (h.cut _ hxy hyn).mp,
    fun A => by simpa only [ex, ex', ei, ei'] using (h.phrase _ _ A le_rfl hxy hyn).mp⟩
