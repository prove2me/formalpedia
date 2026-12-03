-- Prove2me | solution 1 for CatalanHashing.Dynamic.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T06:06:13.178012+00:00
-- url     : https://prove2.me/submissions/2aca7e73-066d-49b1-99f8-46b27a3ef2c5

import Theorems.hex_87.hex_c0.Thm_CatalanHashing_Dynamic_scan_interval_stacks

open CatalanHashing.Dynamic
open scoped Classical

private theorem scan_succ {m : ℕ} {W : Type*} (tag : Fin m → Tag) (wd : Fin m → W)
    (t : Fin m) (n : ℕ) :
    parseRun tag wd t (n+1) =
      let p := parseRun tag wd t n
      let r := parserStep p.1 (tag (shift t n)) (wd (shift t n))
      (r.1, match r.2 with | some ws => p.2 ++ [(n, ws)] | none => p.2) := by
  simp [parseRun, List.range_succ, List.foldl_append]
  split <;> simp_all

private theorem words_step {m : ℕ} {ι W : Type*} (occ : Occupancy m ι)
    (word : ι → ℕ → W) (t : Fin m) (n : ℕ) {x : ι} {j : ℕ}
    (hc : occ (shift t n) = some (x,j)) (y : ι) :
    seenWords occ word t y (n+1) =
      if x = y then seenWords occ word t y n ++ [word x j] else seenWords occ word t y n := by
  by_cases h : x = y <;> simp_all [seenWords, List.range_succ]

private theorem no_words {m : ℕ} {ι W : Type*} (occ : Occupancy m ι)
    (word : ι → ℕ → W) (t : Fin m) (x : ι) (n : ℕ)
    (h : ∀ k < n, ∀ i, occ (shift t k) ≠ some (x,i)) : seenWords occ word t x n = [] := by
  induction n with
  | zero => simp [seenWords]
  | succ n ih =>
    have hp := ih (fun k hk => h k (by omega))
    cases he : occ (shift t n) with
    | none => simpa [seenWords, List.range_succ, he] using hp
    | some p =>
      obtain ⟨y,j⟩ := p
      have hne : y ≠ x := fun hxy => h n (by omega) j (hxy ▸ he)
      simpa [words_step _ _ _ _ he, hne] using hp

private theorem map_indices {m : ℕ} {ι W : Type*} (occ : Occupancy m ι)
    (word : ι → ℕ → W) (t : Fin m) (x : ι) (n : ℕ) :
    seenWords occ word t x n = (seenWords occ (fun _ i => i) t x n).map (word x) := by
  induction n with
  | zero => simp [seenWords]
  | succ n ih =>
    cases he : occ (shift t n) with
    | none => simpa [seenWords, List.range_succ, he] using ih
    | some p =>
      obtain ⟨y,j⟩ := p
      by_cases hy : y = x <;> simp_all [words_step _ _ _ _ he]

/-- Only the first hidden frame may already have received words. -/
private def HiddenCounts {ι W : Type*} (ws : ι → List W) (f : ℕ) : List ι → Prop
  | [] => f = 0
  | x :: xs => f = (ws x).length ∧ ∀ y ∈ xs, ws y = []

private theorem hidden_congr {ι W : Type*} {ws ws' : ι → List W} {f : ℕ} {xs : List ι}
    (h : HiddenCounts ws f xs) (he : ∀ y ∈ xs, ws' y = ws y) : HiddenCounts ws' f xs := by
  cases xs with
  | nil => exact h
  | cons z zs =>
    exact ⟨(he z (by simp)) ▸ h.1, fun y hy => (he y (by simp [hy])).trans (h.2 y hy)⟩

private theorem hidden_zero {ι W : Type*} {ws : ι → List W} {xs : List ι}
    (h : ∀ y ∈ xs, ws y = []) : HiddenCounts ws 0 xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact ⟨by simp [h x (by simp)], fun y hy => h y (by simp [hy])⟩

private theorem step_state {m : ℕ} {ι W : Type*} {len : ι → ℕ} {occ : Occupancy m ι}
    {wd : Fin m → W} {word : ι → ℕ → W} {t : Fin m} {n : ℕ} {x : ι} {j : ℕ}
    (hc : occ (shift t n) = some (x,j)) (hw : wd (shift t n) = word x j)
    {v h : List ι} (hnd : (v ++ h).Nodup)
    (hopen : j = 0 → x ∉ v ++ h ∧ ∀ k < n, ∀ i, occ (shift t k) ≠ some (x,i))
    (howner : 0 < j → (v ++ h).head? = some x)
    (hj : j < len x)
    (state : ParserState W) (hr : state.halted = false)
    (hs : state.stack = v.map (fun y => seenWords occ word t y n))
    (hf : HiddenCounts (fun y => seenWords occ word t y n) state.f h) :
    let next := (parserStep state (tagOf len occ (shift t n)) (wd (shift t n))).1
    let v' := if len x = 1 then v else if j = 0 then x :: v
      else if j + 1 = len x then v.tail else v
    let h' := if 0 < j ∧ j+1 = len x ∧ v = [] then h.tail else h
    next.halted = false ∧ next.stack = v'.map (fun y => seenWords occ word t y (n+1)) ∧
      HiddenCounts (fun y => seenWords occ word t y (n+1)) next.f h' := by
  let prev := fun y => seenWords occ word t y n
  let curr := fun y => seenWords occ word t y (n+1)
  have same (y : ι) (hxy : x ≠ y) : curr y = prev y := by simp [curr, prev, words_step _ _ _ _ hc, hxy]
  have self : curr x = prev x ++ [word x j] := by simp [curr, prev, words_step _ _ _ _ hc]
  have map_same (l : List ι) (ha : x ∉ l) : l.map curr = l.map prev :=
    List.map_congr_left (fun y hy => same y (fun he => ha (he ▸ hy)))
  have hidden_same (ha : x ∉ h) : HiddenCounts curr state.f h :=
    hidden_congr hf (fun y hy => same y (fun he => ha (he ▸ hy)))
  dsimp only
  change state.stack = v.map prev at hs
  by_cases hzero : j = 0
  · obtain ⟨hab, hprior⟩ := hopen hzero
    have hv : x ∉ v := fun hm => hab (List.mem_append_left _ hm)
    have hh : x ∉ h := fun hm => hab (List.mem_append_right _ hm)
    have hnew : curr x = [word x j] := by rw [self, show prev x = [] from no_words _ _ _ _ _ hprior, List.nil_append]
    by_cases hone : len x = 1
    · simpa [tagOf, hc, hone, parserStep, hr, hs, hzero, ← map_same v hv, curr, prev]
        using (show state.halted = false ∧ state.stack = v.map curr ∧ HiddenCounts curr state.f h
          from ⟨hr, (map_same v hv) ▸ hs, hidden_same hh⟩)
    · simp only [tagOf, hc, hone, hzero, if_false, if_true, parserStep, hr, Bool.false_eq_true,
        hs, List.map_cons, hw, Nat.lt_irrefl, false_and]
      exact ⟨trivial, congrArg₂ List.cons (by simpa only [hzero] using hnew.symm) (map_same v hv).symm, hidden_same hh⟩
  · have hjpos : 0 < j := by omega
    have hone : len x ≠ 1 := by omega
    have hhead := howner hjpos
    cases v with
    | cons z zs =>
      have hz : z = x := by simpa using hhead
      subst z
      have hn := List.nodup_cons.mp (show (x :: (zs ++ h)).Nodup from hnd)
      have hv : x ∉ zs := fun hm => hn.1 (List.mem_append_left _ hm)
      have hh : x ∉ h := fun hm => hn.1 (List.mem_append_right _ hm)
      by_cases hclose : j+1 = len x
      · simp only [tagOf, hc, hone, hzero, hclose, if_false, if_true, parserStep, hr,
          Bool.false_eq_true, hs, List.map_cons, List.tail_cons, List.cons_ne_nil, and_false, hw]
        exact ⟨trivial, (map_same zs hv).symm, hidden_same hh⟩
      · simp only [tagOf, hc, hone, hzero, hclose, if_false, parserStep, hr,
          Bool.false_eq_true, hs, List.map_cons, and_false, false_and, hw]
        exact ⟨trivial, congrArg₂ List.cons self.symm (map_same zs hv).symm, hidden_same hh⟩
    | nil =>
      cases h with
      | nil => simp at hhead
      | cons z zs =>
        have hz : z = x := by simpa using hhead
        subst z
        have hv : x ∉ zs := (List.nodup_cons.mp (by simpa using hnd : (x::zs).Nodup)).1
        have tail_clear (y : ι) (hy : y ∈ zs) : curr y = [] :=
          (same y (fun he => hv (he ▸ hy))).trans (hf.2 y hy)
        by_cases hclose : j+1 = len x
        · simpa [tagOf, hc, hone, hzero, hclose, parserStep, hr, hs, hjpos, curr] using hidden_zero tail_clear
        · simp only [tagOf, hc, hone, hzero, hclose, if_false, parserStep, hr,
            Bool.false_eq_true, hs, List.map_nil, and_false, false_and]
          exact ⟨trivial, trivial, by change state.f + 1 = (curr x).length ∧ _; rw [self, hf.1]; exact ⟨by simp [prev], tail_clear⟩⟩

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

private theorem scan_word_indices {m : ℕ} {ι : Type*} (len : ι → ℕ) (occ : Occupancy m ι)
    (hpl : IsPlacement len occ) (t : Fin m) (n : ℕ) (hn : n ≤ m) (x : ι) :
    (seenWords occ (fun _ j => j) t x n).length ≤ len x ∧
    (∀ a e, occ a = some (x, 0) → occ e = some (x, len x - 1) →
      cdist t a ≤ cdist t e → n = cdist t e + 1 →
      seenWords occ (fun _ j => j) t x n = List.range (len x)) := by
  let tok := fun d => (occ (shift t d)).bind (fun p => if p.1 = x then some p.2 else none)
  have htok (d i : ℕ) : tok d = some i ↔ occ (shift t d) = some (x,i) := by
    cases he : occ (shift t d) with
    | none => simp [tok,he]
    | some p =>
      obtain ⟨y,j⟩ := p
      by_cases h : y = x <;> simp [tok,he,h]
  have repr : seenWords occ (fun _ j => j) t x n = (List.range n).filterMap tok := by
    unfold seenWords
    apply List.filterMap_congr
    intro d _
    cases he : occ (shift t d) with
    | none => simp [tok,he]
    | some p => obtain ⟨y,j⟩ := p; simp [tok,he]
  rw [repr]
  let l := (List.range n).filterMap tok
  have occurs (i : ℕ) : i ∈ l ↔ ∃ d < n, occ (shift t d) = some (x,i) := by
    simp only [l, List.mem_filterMap, List.mem_range, htok]
  have byOrder (r : ℕ → ℕ → Prop)
      (h : ∀ d e, d < e → e < n → ∀ i j, occ (shift t d) = some (x,i) →
        occ (shift t e) = some (x,j) → r i j) : l.Pairwise r := by
    apply List.pairwise_filterMap.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro d e _ he hde i hi j hj
    exact h d e hde (List.mem_range.mp he) i j ((htok ..).mp hi) ((htok ..).mp hj)
  have nd : l.Nodup := by
    apply byOrder
    intro d e hde he i j hi hj hij
    subst j
    have huniq := hpl.2.1 x i (hpl.1 _ _ _ hi)
    have heq := congrArg (cdist t) (huniq.unique hi hj)
    rw [distance_shift _ _ (by omega), distance_shift _ _ (by omega)] at heq
    omega
  have subset : l ⊆ List.range (len x) := by
    intro i hi
    obtain ⟨d,_,hd⟩ := (occurs i).mp hi
    exact List.mem_range.mpr (hpl.1 _ _ _ hd)
  refine ⟨by simpa using nd.length_le_of_subset subset, ?_⟩
  intro a e ha he hae hlast
  -- In coordinates from the scan origin, the complete item's span does not wrap.
  have coord (d : Fin m) (i : ℕ) (hd : occ d = some (x,i)) :
      cdist t a ≤ cdist t d ∧ cdist t d ≤ cdist t e ∧
      cdist a d = cdist t d - cdist t a := by
    have hi := hpl.1 _ _ _ hd
    have hadd : cdist a d ≤ cdist a e := by
      by_cases hil : i = len x - 1
      · subst i
        have heq := (hpl.2.1 x (len x - 1) hi).unique hd he
        simp [heq]
      · exact (hpl.2.2 x i (len x - 1) a d e ha hd he (by omega)).le
    rw [distance_from_cut t a e, if_pos hae, distance_from_cut t a d] at hadd
    have hbound := distance_lt t e
    split at hadd
    · rename_i hle
      exact ⟨hle, by omega, by rw [distance_from_cut t a d, if_pos hle]⟩
    · omega
  have sorted : l.Pairwise (· < ·) := by
    apply byOrder
    intro d f hdf hf i j hi hj
    have hdi := coord _ _ hi
    have hfj := coord _ _ hj
    rw [distance_shift _ _ (by omega)] at hdi
    rw [distance_shift _ _ (by omega)] at hfj
    by_contra! h
    rcases eq_or_lt_of_le h with hij | hji
    · subst j
      have heq := congrArg (cdist t) ((hpl.2.1 x i (hpl.1 _ _ _ hi)).unique hi hj)
      rw [distance_shift _ _ (by omega), distance_shift _ _ (by omega)] at heq
      omega
    · have hrev := hpl.2.2 x j i a _ _ ha hj hi hji
      omega
  apply sorted.eq_of_mem_iff List.pairwise_lt_range
  intro i
  refine ⟨fun hi => subset hi, ?_⟩
  intro hi
  obtain ⟨d,hd,_⟩ := hpl.2.1 x i (List.mem_range.mp hi)
  have hle := (coord d i hd).2.1
  exact (occurs i).mpr ⟨cdist t d, by omega, by rwa [shift_distance]⟩

/-- Correctness of the Catalan parser for every occupied prefix of a scan. -/
theorem solution {m : ℕ} {ι W : Type*} (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (occ : Occupancy m ι) (hpl : IsPlacement len occ) (hnest : CatalanNesting len occ)
    (hempty : ∃ d, occ d = none)
    (itemWord : ι → ℕ → W) (cellWord : Fin m → W)
    (hword : ∀ d x j, occ d = some (x, j) → cellWord d = itemWord x j) (t : Fin m) :
    (∀ y a e, occ a = some (y, 0) → occ e = some (y, len y - 1) → cdist t a ≤ cdist t e →
      (∀ d ≤ cdist t e, occ (shift t d) ≠ none) →
      (cdist t e, (List.range (len y)).map (itemWord y)) ∈
        (parseRun (tagOf len occ) cellWord t (cdist t e + 1)).2) ∧
    (∀ n, (∀ d < n, occ (shift t d) ≠ none) →
      (∃ ys : List ι, ys.Nodup ∧
        (parseRun (tagOf len occ) cellWord t n).1.stack =
          ys.map (fun y => seenWords occ itemWord t y n) ∧
        ∀ y ∈ ys, (∃ a, occ a = some (y, 0) ∧ cdist t a < n) ∧
          (seenWords occ itemWord t y n).length ≤ len y) ∧
      (0 < (parseRun (tagOf len occ) cellWord t n).1.f →
        ∃ w, (∃ a, occ a = some (w, 0) ∧ a ≠ t ∧ InInterval len occ w t) ∧
          (∃ e, occ e = some (w, len w - 1) ∧ n ≤ cdist t e) ∧
          (parseRun (tagOf len occ) cellWord t n).1.f = (seenWords occ itemWord t w n).length ∧
          (parseRun (tagOf len occ) cellWord t n).1.f ≤ len w ∧
          ∀ w', w' ≠ w → (∃ a, occ a = some (w', 0) ∧ a ≠ t ∧ InInterval len occ w' t) →
            (∃ e, occ e = some (w', len w' - 1) ∧ n ≤ cdist t e) →
            StrictSubInterval len occ w w')) := by
  obtain ⟨V,H,hV,htrace⟩ := scan_interval_stacks len hlen occ hpl hnest hempty t
  let state := fun n => (parseRun (tagOf len occ) cellWord t n).1
  let ws := fun n y => seenWords occ itemWord t y n
  let live := fun n => ∀ d < n, occ (shift t d) ≠ none
  have state_ok (n : ℕ) (hn : live n) :
      (state n).halted = false ∧ (state n).stack = (V n).map (ws n) ∧
        HiddenCounts (ws n) (state n).f (H n) := by
    induction n with
    | zero =>
      refine ⟨rfl, by rw [hV]; rfl, ?_⟩
      exact hidden_zero (fun y _ => by simp [ws, seenWords])
    | succ n ih =>
      have hp : live n := fun d hd => hn d (by omega)
      obtain ⟨hr, hs, hf⟩ := ih hp
      obtain ⟨hnd, _, _, step⟩ := htrace n hp
      obtain ⟨⟨x,j⟩,hc⟩ := Option.ne_none_iff_exists'.mp (hn n (by omega))
      obtain ⟨hopen,howner,hv,hh⟩ := step x j hc
      have next := step_state hc (hword _ _ _ hc) hnd hopen howner (hpl.1 _ _ _ hc)
        (state n) hr hs hf
      rw [hv,hh]
      simpa only [state, ws, scan_succ, Prod.fst] using next
  have scan_bound (n : ℕ) (hn : live n) : n ≤ m := by
    obtain ⟨e,he⟩ := hempty
    by_contra! h
    exact hn (cdist t e) (lt_trans (distance_lt t e) h) (by rwa [shift_distance])
  have word_bound (n : ℕ) (hn : live n) (x : ι) : (ws n x).length ≤ len x := by
    simpa only [ws, map_indices occ itemWord, List.length_map] using
      (scan_word_indices len occ hpl t n (scan_bound n hn) x).1
  constructor
  · intro y a e ha he hae hopen
    let n := cdist t e
    have hp : live n := fun d hd => hopen d (Nat.le_of_lt hd)
    have hcell : shift t n = e := shift_distance t e
    have hc : occ (shift t n) = some (y,len y - 1) := hcell ▸ he
    obtain ⟨hr,hs,_⟩ := state_ok n hp
    obtain ⟨_,hvis,_,step⟩ := htrace n hp
    obtain ⟨hop,howner,_,_⟩ := step y (len y - 1) hc
    have hlen := hlen y
    have hidx := (scan_word_indices len occ hpl t (n+1) (by have := distance_lt t e; dsimp [n]; omega) y).2 a e ha he hae rfl
    have hfull : ws (n+1) y = (List.range (len y)).map (itemWord y) := by
      rw [show ws (n+1) y = _ from map_indices occ itemWord t y (n+1), hidx]
    have hw := hword _ _ _ hc
    have hlast : len y - 1 + 1 = len y := by omega
    have hemits : (parserStep (state n) (tagOf len occ (shift t n)) (cellWord (shift t n))).2 =
        some (ws (n+1) y) := by
      by_cases hone : len y = 1
      · have hfirst : len y - 1 = 0 := by omega
        have hnil := no_words occ itemWord t y n (hop hfirst).2
        simp [parserStep, hr, tagOf, hc, hone, ws, words_step _ _ _ _ hc, hnil, hw]
      · have hpos : 0 < len y - 1 := by omega
        have hlt : cdist t a < n := by
          refine lt_of_le_of_ne hae ?_
          intro heq
          have hac : a = e := by rw [← shift_distance t a, heq, shift_distance]
          have hj : 0 = len y - 1 := by simpa [hac, he] using ha.symm
          omega
        have hmem := (hvis y).mpr ⟨a,e,ha,he,hlt,le_rfl⟩
        have hh := howner hpos
        cases hv : V n with
        | nil => simp [hv] at hmem
        | cons z zs =>
          have hz : z = y := by simpa [hv] using hh
          subst z
          simp [parserStep, hr, tagOf, hc, hone, hpos.ne', hlast, hs, hv, ws,
            words_step _ _ _ _ hc, hw]
    change (n, _) ∈ (parseRun _ _ t (n+1)).2
    rw [scan_succ]
    change (n, _) ∈ (match (parserStep (state n) _ _).2 with
      | some l => (parseRun (tagOf len occ) cellWord t n).2 ++ [(n,l)]
      | none => (parseRun (tagOf len occ) cellWord t n).2)
    rw [hemits,hfull]
    simp
  · intro n hn
    obtain ⟨hr,hs,hf⟩ := state_ok n hn
    obtain ⟨hnd,hvis,hhidden,_⟩ := htrace n hn
    constructor
    · refine ⟨V n,(List.nodup_append.mp hnd).1,hs,?_⟩
      intro y hy
      obtain ⟨a, e, ha, _, hlt, _⟩ := (hvis y).mp hy
      exact ⟨⟨a,ha,hlt⟩,word_bound n hn y⟩
    · intro hfpos
      change 0 < (state n).f at hfpos
      cases hh : H n with
      | nil =>
        rw [hh] at hf
        exact ((Nat.ne_of_gt hfpos) hf).elim
      | cons w rs =>
        rw [hh] at hf
        obtain ⟨ha,he,hinner⟩ := hhidden w (by simp [hh])
        exact ⟨w,ha,he,hf.1,hf.1 ▸ word_bound n hn w,hinner⟩
