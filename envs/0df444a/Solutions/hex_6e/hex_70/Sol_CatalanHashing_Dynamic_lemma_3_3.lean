-- Prove2me | solution 1 for CatalanHashing.Dynamic.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T05:48:47.757159+00:00
-- url     : https://prove2.me/submissions/f4429e71-7a61-4c97-821c-8f33c6423018

import Definitions.hex_fe.hex_9b.Def_CatalanHashing_Dynamic_Static

open CatalanHashing.Dynamic
open scoped Classical

universe u

private theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

private theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
    cdist a (shift a j) = j := by
  change (((a.val + j) % m) + m - a.val) % m = j
  by_cases h : a.val + j < m
  · rw [Nat.mod_eq_of_lt h]
    have hsum : a.val + j + m - a.val = j + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (a.val + j) % m = a.val + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    rw [hmod]
    have hsum : a.val + j - m + m - a.val = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]

private theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · have hmod : (b.val + m - a.val) % m = b.val - a.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : b.val + m - a.val - m = b.val - a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b.val + m - a.val < m)]
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem shift_shift {m : ℕ} (t : Fin m) (i j : ℕ) :
    shift (shift t i) j = shift t (i + j) := by
  apply Fin.ext
  change (((t.val + i) % m) + j) % m = (t.val + (i + j)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Express a cyclic distance in the coordinates of a cut at `t`. -/
private theorem distance_from_cut {m : ℕ} (t a b : Fin m) :
    cdist a b =
      if cdist t a ≤ cdist t b then cdist t b - cdist t a
      else m + cdist t b - cdist t a := by
  let i := cdist t a
  let j := cdist t b
  have hi : i < m := distance_lt _ _
  have hj : j < m := distance_lt _ _
  change cdist a b = if i ≤ j then j - i else m + j - i
  by_cases h : i ≤ j
  · simp only [if_pos h]
    have he : shift a (j - i) = b := by
      calc
        shift a (j - i) = shift (shift t i) (j - i) := by rw [show shift t i = a from shift_distance _ _]
        _ = shift t j := by rw [shift_shift, show i + (j - i) = j by omega]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]
  · simp only [if_neg h]
    have he : shift a (m + j - i) = b := by
      calc
        shift a (m + j - i) = shift (shift t i) (m + j - i) := by
          rw [show shift t i = a from shift_distance _ _]
        _ = shift t (j + m) := by rw [shift_shift, show i + (m + j - i) = j + m by omega]
        _ = shift t j := by
          apply Fin.ext
          change (t.val + (j + m)) % m = (t.val + j) % m
          rw [← Nat.add_assoc, Nat.add_mod_right]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]

private theorem distance_self {m : ℕ} (t : Fin m) : cdist t t = 0 := by
  have ht := t.isLt
  simp [cdist, show t.val + m - t.val = m by omega]

private theorem distance_eq_zero {m : ℕ} {t d : Fin m} (h : cdist t d = 0) : d = t := by
  rw [← shift_distance t d, h]
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt t.isLt]

private theorem mem_scan {m : ℕ} (t d : Fin m) : d ∈ scanFrom t := by
  exact List.mem_map.mpr ⟨cdist t d, List.mem_range.mpr (distance_lt _ _), shift_distance _ _⟩

private theorem sorted_scan {m : ℕ} (t : Fin m) :
    (scanFrom t).Pairwise (fun a b => cdist t a < cdist t b) := by
  rw [scanFrom, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (S := fun i j => cdist t (shift t i) < cdist t (shift t j))
      _ List.pairwise_lt_range
  intro i j hi hj hij
  rwa [distance_shift _ _ (List.mem_range.mp hi), distance_shift _ _ (List.mem_range.mp hj)]

private noncomputable def freeCells {m : ℕ} {ι : Type u} (occ : Occupancy m ι) :
    Finset (Fin m) :=
  Finset.univ.filter (fun d => occ d = none)

private noncomputable def freeScan {m : ℕ} {ι : Type u}
    (occ : Occupancy m ι) (t : Fin m) : List (Fin m) :=
  (scanFrom t).filter (fun d => decide (occ d = none))

private theorem mem_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t d : Fin m) :
    d ∈ freeScan occ t ↔ occ d = none := by
  simp [freeScan, mem_scan]

private theorem sorted_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).Pairwise (fun a b => cdist t a < cdist t b) :=
  (sorted_scan t).filter _

private theorem nodup_of_sorted {m : ℕ} {t : Fin m} {cells : List (Fin m)}
    (h : cells.Pairwise (fun a b => cdist t a < cdist t b)) : cells.Nodup :=
  h.imp (fun hlt => fun he => (Nat.lt_irrefl _) (he ▸ hlt))

private theorem length_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).length = (freeCells occ).card := by
  have hset : (freeScan occ t).toFinset = freeCells occ := by
    ext d
    simp [mem_freeScan, freeCells]
  rw [← hset, List.toFinset_card_of_nodup (nodup_of_sorted (sorted_freeScan occ t))]

private theorem mem_take_of_distance_le {m : ℕ} {ι : Type u} {occ : Occupancy m ι}
    {t d e : Fin m} {n : ℕ} (he : e ∈ (freeScan occ t).take n)
    (hd : occ d = none) (hle : cdist t d ≤ cdist t e) :
    d ∈ (freeScan occ t).take n := by
  let cells := freeScan occ t
  by_contra h
  have hmem : d ∈ cells.take n ++ cells.drop n := by
    rw [List.take_append_drop]
    exact (mem_freeScan ..).mpr hd
  have hdrop : d ∈ cells.drop n := (List.mem_append.mp hmem).resolve_left h
  have hs : (cells.take n ++ cells.drop n).Pairwise (fun a b => cdist t a < cdist t b) := by
    rw [List.take_append_drop]
    exact sorted_freeScan occ t
  exact (not_lt_of_ge hle) ((List.pairwise_append.mp hs).2.2 e he d hdrop)

private def Avoids {m : ℕ} {ι : Type u} (len : ι → ℕ) (occ : Occupancy m ι)
    (inside outsider : ι) : Prop :=
  ∀ d, InInterval len occ inside d → ∀ j, occ d ≠ some (outsider, j)

/-- Prefix invariants for the bottom-up insertion order. -/
private structure PartialTable {m : ℕ} {ι : Type u} (len : ι → ℕ)
    (done : Finset ι) (occ : Occupancy m ι) : Prop where
  wordBound : ∀ d x j, occ d = some (x, j) → x ∈ done ∧ j < len x
  cellOf : ∀ x ∈ done, ∀ j, j < len x → ∃! d, occ d = some (x, j)
  wordOrder : ∀ x j j' a d e, occ a = some (x, 0) → occ d = some (x, j) →
    occ e = some (x, j') → j < j' → cdist a d < cdist a e
  fullInterval : ∀ x d, InInterval len occ x d → occ d ≠ none
  avoidsPair : ∀ x y, x ≠ y → Avoids len occ x y ∨ Avoids len occ y x
  capacity : (freeCells occ).card + (∑ x ∈ done, len x) = m

private theorem empty_partial {m : ℕ} {ι : Type u} (len : ι → ℕ) :
    PartialTable (m := m) len ∅ (fun _ => none) := by
  constructor
  · simp
  · simp
  · simp
  · simp [InInterval]
  · simp [Avoids]
  · simp [freeCells]

private theorem insert_partial {m : ℕ} {ι : Type u} {len : ι → ℕ}
    {done : Finset ι} {occ : Occupancy m ι} (h : PartialTable len done occ)
    (c : ι → Fin m) (x : ι) (hx : x ∉ done)
    (hroom : len x ≤ (freeCells occ).card) :
    PartialTable len (insert x done) (placeItem len c occ x) := by
  let cells := (freeScan occ (c x)).take (len x)
  let next := placeItem len c occ x
  have hnew (d : Fin m) : next d = if d ∈ cells then some (x, cells.idxOf d) else occ d := rfl
  have hlen : cells.length = len x := by
    dsimp [cells]
    rw [List.length_take, length_freeScan, min_eq_left hroom]
  have hs : cells.Pairwise (fun a b => cdist (c x) a < cdist (c x) b) :=
    (sorted_freeScan occ (c x)).take
  have hn := nodup_of_sorted hs
  have hfree (d : Fin m) (hd : d ∈ cells) : occ d = none :=
    (mem_freeScan ..).mp (List.mem_of_mem_take hd)
  have hold (d : Fin m) (hd : occ d ≠ none) : next d = occ d := by
    rw [hnew, if_neg (fun hm => hd (hfree d hm))]
  have hfresh (d : Fin m) (j : ℕ) :
      next d = some (x, j) ↔ d ∈ cells ∧ cells.idxOf d = j := by
    rw [hnew]
    split_ifs with hd
    · simp [hd]
    · exact ⟨fun he => (hx ((h.wordBound d x j he).1)).elim, fun he => (hd he.1).elim⟩
  have hother (d : Fin m) (y : ι) (j : ℕ) (hxy : y ≠ x) :
      next d = some (y, j) ↔ occ d = some (y, j) := by
    rw [hnew]
    split_ifs with hd
    · simp [hfree d hd, Ne.symm hxy]
    · rfl
  have hsame (y : ι) (d : Fin m) (hxy : y ≠ x) :
      InInterval len next y d ↔ InInterval len occ y d := by
    simp only [InInterval, hother _ _ _ hxy]
  have hprotect (y : ι) (hxy : y ≠ x) : Avoids len next y x := by
    intro d hd j he
    exact h.fullInterval y d ((hsame y d hxy).mp hd) (hfree d ((hfresh d j).mp he).1)
  have hrank (a b : Fin m) (i j : ℕ) (ha : next a = some (x, i)) (hb : next b = some (x, j))
      (hij : i ≤ j) : cdist (c x) a ≤ cdist (c x) b := by
    obtain ⟨ha, hai⟩ := (hfresh a i).mp ha
    obtain ⟨hb, hbj⟩ := (hfresh b j).mp hb
    have hia := List.idxOf_lt_length_of_mem ha
    have hjb := List.idxOf_lt_length_of_mem hb
    rcases eq_or_lt_of_le hij with hij | hij
    · have he : cells.idxOf a = cells.idxOf b := hai.trans (hij.trans hbj.symm)
      have hab : a = b := by
        calc
          a = cells[cells.idxOf a] := (List.getElem_idxOf hia).symm
          _ = cells[cells.idxOf b] := by congr
          _ = b := List.getElem_idxOf hjb
      simp [hab]
    · have hlt : cells.idxOf a < cells.idxOf b := by simpa [hai, hbj] using hij
      have hp := List.pairwise_iff_getElem.mp hs _ _ hia hjb hlt
      rw [List.getElem_idxOf hia, List.getElem_idxOf hjb] at hp
      exact hp.le
  change PartialTable len (insert x done) next
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d y j hd
    by_cases hy : y = x
    · subst y
      obtain ⟨hm, hidx⟩ := (hfresh d j).mp hd
      exact ⟨Finset.mem_insert_self _ _, hidx ▸ (hlen ▸ List.idxOf_lt_length_of_mem hm)⟩
    · obtain ⟨hy', hj⟩ := h.wordBound d y j ((hother d y j hy).mp hd)
      exact ⟨Finset.mem_insert_of_mem hy', hj⟩
  · intro y hy j hj
    by_cases hxy : y = x
    · subst y
      have hj' : j < cells.length := by rwa [hlen]
      refine ⟨cells[j], (hfresh _ _).mpr ⟨List.getElem_mem hj', hn.idxOf_getElem j hj'⟩, ?_⟩
      intro d hd
      obtain ⟨hm, hidx⟩ := (hfresh d j).mp hd
      have hidx' := List.idxOf_lt_length_of_mem hm
      calc
        d = cells[cells.idxOf d] := (List.getElem_idxOf hidx').symm
        _ = cells[j] := by congr
    · have hy' : y ∈ done := (Finset.mem_insert.mp hy).resolve_left hxy
      obtain ⟨d, hd, hu⟩ := h.cellOf y hy' j hj
      exact ⟨d, (hother d y j hxy).mpr hd, fun e he => hu e ((hother e y j hxy).mp he)⟩
  · intro y j j' a d e ha hd he hj
    by_cases hy : y = x
    · subst y
      have had := hrank a d 0 j ha hd (Nat.zero_le _)
      have hae := hrank a e 0 j' ha he (Nat.zero_le _)
      have hde : cdist (c x) d < cdist (c x) e := by
        have hle := hrank d e j j' hd he hj.le
        by_contra hnle
        have hEq : cdist (c x) d = cdist (c x) e := by omega
        have hcell : d = e := by rw [← shift_distance (c x) d, ← shift_distance (c x) e, hEq]
        have hjEq : j = j' := by simpa [hcell, he] using hd.symm
        omega
      rw [distance_from_cut (c x) a d, if_pos had, distance_from_cut (c x) a e, if_pos hae]
      omega
    · exact h.wordOrder y j j' a d e ((hother _ _ _ hy).mp ha) ((hother _ _ _ hy).mp hd)
        ((hother _ _ _ hy).mp he) hj
  · intro y d hd
    by_cases hy : y = x
    · subst y
      obtain ⟨a, e, ha, he, hde⟩ := hd
      have hae := hrank a e 0 (len x - 1) ha he (Nat.zero_le _)
      have hle : cdist (c x) d ≤ cdist (c x) e := by
        rw [distance_from_cut (c x) a e, if_pos hae, distance_from_cut (c x) a d] at hde
        split at hde <;> have := distance_lt (c x) e <;> omega
      -- An empty cell before the last selected cell is itself selected.
      by_cases hf : occ d = none
      · have hm : d ∈ cells := mem_take_of_distance_le ((hfresh e _).mp he).1 hf hle
        simp [hnew, hm]
      · simpa [hold d hf] using hf
    · have hp := h.fullInterval y d ((hsame y d hy).mp hd)
      simpa [hold d hp] using hp
  · intro y z hyz
    by_cases hy : y = x
    · subst y
      exact Or.inr (hprotect z (Ne.symm hyz))
    · by_cases hz : z = x
      · subst z
        exact Or.inl (hprotect y hy)
      · rcases h.avoidsPair y z hyz with hprev | hprev
        · exact Or.inl (fun d hd j he =>
            hprev d ((hsame y d hy).mp hd) j ((hother d z j hz).mp he))
        · exact Or.inr (fun d hd j he =>
            hprev d ((hsame z d hz).mp hd) j ((hother d y j hy).mp he))
  · have hsub : cells.toFinset ⊆ freeCells occ := by
      intro d hd
      simpa [freeCells] using hfree d (List.mem_toFinset.mp hd)
    have hdiff : freeCells next = freeCells occ \ cells.toFinset := by
      ext d
      by_cases hd : d ∈ cells <;> simp [freeCells, hnew, hd]
    change (freeCells next).card + (∑ y ∈ insert x done, len y) = m
    rw [hdiff, Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hn, hlen,
      Finset.sum_insert hx]
    have hcap := h.capacity
    omega

private theorem bottomUp_partial {m : ℕ} {ι : Type u} (len : ι → ℕ) (c : ι → Fin m)
    (order : List ι) (hnd : order.Nodup) (hload : (∑ x ∈ order.toFinset, len x) < m) :
    PartialTable len order.toFinset (bottomUp len c order) := by
  induction order using List.reverseRecOn with
  | nil => exact empty_partial len
  | append_singleton order x ih =>
    have hnd' := List.nodup_append.mp hnd
    have hx : x ∉ order.toFinset := by
      intro hm
      exact hnd'.2.2 _ (List.mem_toFinset.mp hm) _ (List.mem_singleton_self _) rfl
    have hset : (order ++ [x]).toFinset = insert x order.toFinset := by
      ext y
      simp
    rw [hset, Finset.sum_insert hx] at hload
    have hp := ih hnd'.1 (by omega)
    have hroom : len x ≤ (freeCells (bottomUp len c order)).card := by
      have := hp.capacity
      omega
    rw [hset]
    simp only [bottomUp, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact insert_partial hp c x hx hroom

private theorem interval_ranks {m : ℕ} (t a e d : Fin m)
    (ht : ¬ cdist a t ≤ cdist a e) :
    cdist a d ≤ cdist a e ↔ cdist t a ≤ cdist t d ∧ cdist t d ≤ cdist t e := by
  have hta : 0 < cdist t a := by
    by_contra! h
    have ha := distance_eq_zero (Nat.eq_zero_of_le_zero h)
    subst a
    simp [distance_self] at ht
  have hae : cdist t a ≤ cdist t e := by
    by_contra! h
    rw [distance_from_cut t a t, distance_self, if_neg (by omega),
      distance_from_cut t a e, if_neg (by omega)] at ht
    omega
  rw [distance_from_cut t a e, if_pos hae, distance_from_cut t a d]
  split <;> have := distance_lt t e <;> omega

/-- Every occupied item interval becomes an ordinary interval when cut at a free cell. -/
private theorem item_ranks {m : ℕ} {ι : Type u} {len : ι → ℕ} {occ : Occupancy m ι}
    {done : Finset ι} (h : PartialTable len done occ) {x : ι} (hx : x ∈ done)
    (hpos : 1 ≤ len x) (t : Fin m) (ht : occ t = none) :
    ∃ a e, occ a = some (x, 0) ∧ occ e = some (x, len x - 1) ∧
      (∀ d, InInterval len occ x d ↔ cdist t a ≤ cdist t d ∧ cdist t d ≤ cdist t e) := by
  obtain ⟨a, ha, hua⟩ := h.cellOf x hx 0 (by omega)
  obtain ⟨e, he, hue⟩ := h.cellOf x hx (len x - 1) (by omega)
  have hcut : ¬ cdist a t ≤ cdist a e := fun hle =>
    h.fullInterval x t ⟨a, e, ha, he, hle⟩ ht
  refine ⟨a, e, ha, he, fun d => ?_⟩
  rw [← interval_ranks t a e d hcut]
  constructor
  · rintro ⟨a', e', ha', he', hd⟩
    rwa [hua a' ha', hue e' he'] at hd
  · exact fun hd => ⟨a, e, ha, he, hd⟩

private theorem disjoint_or_nested {m : ℕ} {ι : Type u} {len : ι → ℕ}
    {occ : Occupancy m ι} {done : Finset ι} (h : PartialTable len done occ)
    {x y : ι} (hx : x ∈ done) (hy : y ∈ done) (hpos : ∀ z, 1 ≤ len z)
    (t : Fin m) (ht : occ t = none) (hprotect : Avoids len occ x y) :
    (∀ d, ¬ (InInterval len occ x d ∧ InInterval len occ y d)) ∨
      StrictSubInterval len occ x y := by
  obtain ⟨ax, ex, _, _, hxr⟩ := item_ranks h hx (hpos x) t ht
  obtain ⟨ay, ey, hay, hey, hyr⟩ := item_ranks h hy (hpos y) t ht
  by_cases hd : ∃ d, InInterval len occ x d ∧ InInterval len occ y d
  · obtain ⟨d, hxd, hyd⟩ := hd
    have hleft := (hxr d).mp hxd
    have hright := (hyr d).mp hyd
    have hnotA : ¬ InInterval len occ x ay := fun h => hprotect ay h 0 hay
    have hnotE : ¬ InInterval len occ x ey := fun h => hprotect ey h (len y - 1) hey
    have hleft' := mt ((hxr ay).2) hnotA
    have hright' := mt ((hxr ey).2) hnotE
    have hfirst : cdist t ay < cdist t ax := by omega
    have hlast : cdist t ex < cdist t ey := by omega
    right
    refine ⟨?_, ay, ?_, hnotA⟩
    · intro e he
      have he' := (hxr e).mp he
      exact (hyr e).mpr (by omega)
    · exact (hyr ay).mpr ⟨le_rfl, hright.1.trans hright.2⟩
  · exact Or.inl (fun d h => hd ⟨d, h⟩)

theorem solution {m : ℕ} {ι : Type u} [Fintype ι] (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (c : ι → Fin m) (order : List ι) (hnodup : order.Nodup) (hall : ∀ x, x ∈ order)
    (hload : ∑ x, len x < m) :
    IsPlacement len (bottomUp len c order) ∧ CatalanNesting len (bottomUp len c order) := by
  have huniv : order.toFinset = Finset.univ := by
    ext x
    simp [hall x]
  let occ := bottomUp len c order
  have hp := bottomUp_partial len c order hnodup (by simpa only [huniv] using hload)
  have hmem (x : ι) : x ∈ order.toFinset := List.mem_toFinset.mpr (hall x)
  have hfree : 0 < (freeCells occ).card := by
    change 0 < (freeCells (bottomUp len c order)).card
    have hcap := hp.capacity
    rw [huniv] at hcap
    omega
  obtain ⟨t, ht'⟩ := Finset.card_pos.mp hfree
  have ht : occ t = none := (Finset.mem_filter.mp ht').2
  refine ⟨⟨fun d x j h => (hp.wordBound d x j h).2, fun x => hp.cellOf x (hmem x),
    hp.wordOrder⟩, hp.fullInterval, ?_, ?_⟩
  · intro x y hxy
    rcases hp.avoidsPair x y hxy with h | h
    · rcases disjoint_or_nested hp (hmem x) (hmem y) hlen t ht h with hd | hn
      · exact Or.inl hd
      · exact Or.inr (Or.inr hn)
    · rcases disjoint_or_nested hp (hmem y) (hmem x) hlen t ht h with hd | hn
      · exact Or.inl (fun d hd' => hd d ⟨hd'.2, hd'.1⟩)
      · exact Or.inr (Or.inl hn)
  · intro x y hxy hsub
    rcases hp.avoidsPair x y hxy with h | h
    · obtain ⟨a, ha, _⟩ := hp.cellOf y (hmem y) 0 (by have := hlen y; omega)
      obtain ⟨e, he, _⟩ := hp.cellOf y (hmem y) (len y - 1) (by have := hlen y; omega)
      have hay : InInterval len occ y a := ⟨a, e, ha, he, by simp [distance_self]⟩
      exact (h a (hsub.1 a hay) 0 ha).elim
    · exact h
