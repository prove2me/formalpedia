-- Prove2me | solution 1 for CatalanHashing.Dynamic.immutable_arch_reader
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T14:54:26.11609+00:00
-- url     : https://prove2.me/submissions/421a82d4-d8ac-464e-839f-127e9e6535ed

import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3
import Theorems.hex_9c.hex_8b.Thm_CatalanHashing_Dynamic_lemma_A_1
import Theorems.hex_87.hex_c0.Thm_CatalanHashing_Dynamic_scan_interval_stacks
import Definitions.hex_4d.hex_58.Def_CatalanHashing_Dynamic_StaticReader

open CatalanHashing.Dynamic WindowKernels WindowRouting WindowCharges
open StaticReader
open scoped Classical
namespace ImmutableARCH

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



private theorem times_lt {m : ℕ} {W : Type*} (tag : Fin m → Tag) (word : Fin m → W) (t : Fin m)
    (n d : ℕ) (ws : List W) (mem : (d,ws) ∈ (parseRun tag word t n).2) : d < n := by
  induction n with
  | zero => simp [parseRun] at mem
  | succ n ih =>
    rw [scan_succ] at mem
    dsimp only at mem
    split at mem
    next =>
      simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at mem
      rcases mem with h | ⟨rfl,_⟩
      · exact (ih h).trans (Nat.lt_succ_self _)
      · omega
    next => exact (ih mem).trans (Nat.lt_succ_self _)

private theorem last_output {m : ℕ} {W : Type*} (tag : Fin m → Tag) (word : Fin m → W)
    (t : Fin m) (n : ℕ) (ws : List W) :
    (n,ws) ∈ (parseRun tag word t (n+1)).2 ↔
      (parserStep (parseRun tag word t n).1 (tag (shift t n)) (word (shift t n))).2 = some ws := by
  have no : (n,ws) ∉ (parseRun tag word t n).2 := fun h => (Nat.lt_irrefl n) (times_lt tag word t n n ws h)
  rw [scan_succ]
  dsimp only
  cases h : (parserStep (parseRun tag word t n).1 (tag (shift t n)) (word (shift t n))).2 <;> simp [no,eq_comm]

private theorem exact_output {m : ℕ} {ι W : Type*} (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (occ : Occupancy m ι) (hpl : IsPlacement len occ) (hnest : CatalanNesting len occ)
    (hempty : ∃ d, occ d = none) (itemWord : ι → ℕ → W) (cellWord : Fin m → W)
    (hword : ∀ d x j, occ d = some (x,j) → cellWord d = itemWord x j)
    (t : Fin m) (n : ℕ) (hn : n < m) (before : ∀ d < n, occ (shift t d) ≠ none) (wsOut : List W) :
    (parserStep (parseRun (tagOf len occ) cellWord t n).1 (tagOf len occ (shift t n)) (cellWord (shift t n))).2 =
      some wsOut ↔
    ∃ x a, occ a = some (x,0) ∧ occ (shift t n) = some (x,len x-1) ∧
      cdist t a ≤ n ∧ wsOut = (List.range (len x)).map (itemWord x) := by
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

  let pos := shift t n
  have dist : cdist t pos = n := distance_shift t n hn
  have emits (x : ι) (a : Fin m) (ha : occ a = some (x,0)) (hc : occ pos = some (x,len x-1))
      (le : cdist t a ≤ n) :
      (parserStep (state n) (tagOf len occ pos) (cellWord pos)).2 =
        some ((List.range (len x)).map (itemWord x)) := by
    have live' : ∀ d ≤ n, occ (shift t d) ≠ none := by
      intro d hd
      rcases lt_or_eq_of_le hd with h | rfl
      · exact before _ h
      · change occ pos ≠ none
        simp [hc]
    have h := (lemma_A_1 len hlen occ hpl hnest hempty itemWord cellWord hword t).1 x a pos ha hc
      (le.trans_eq dist.symm) (by simpa [dist] using live')
    rw [dist,last_output] at h
    exact h
  constructor
  · intro out
    change (parserStep (state n) (tagOf len occ pos) (cellWord pos)).2 = some wsOut at out
    obtain ⟨running,stack,_⟩ := state_ok n before
    cases hit : occ pos with
    | none => simp [tagOf,hit,parserStep,running] at out
    | some p =>
      obtain ⟨x,j⟩ := p
      have hj := hpl.1 pos x j hit
      have hlenx := hlen x
      have identify (a : Fin m) (ha : occ a = some (x,0)) (last : j = len x - 1) (le : cdist t a ≤ n) :
          ∃ x a, occ a = some (x,0) ∧ occ (shift t n) = some (x,len x-1) ∧
            cdist t a ≤ n ∧ wsOut = (List.range (len x)).map (itemWord x) := by
        have hc : occ pos = some (x,len x-1) := last ▸ hit
        have e := emits x a ha hc le
        exact ⟨x,a,ha,hc,le,Option.some.inj (out.symm.trans e)⟩
      by_cases one : len x = 1
      · have zero : j = 0 := by omega
        rw [← hit]
        exact identify pos (zero ▸ hit) (by omega) dist.le
      · by_cases zero : j = 0
        · simp [tagOf,hit,one,zero,parserStep,running] at out
        have own := ((htrace n before).2.2.2 x j hit).2.1 (by omega)
        cases v : V n with
        | nil => by_cases last : j+1 = len x <;> simp [tagOf,hit,one,zero,last,parserStep,running,stack,v] at out
        | cons z zs =>
          have zid : z = x := by simpa [v] using own
          have vis : x ∈ V n := by simp [v,zid]
          obtain ⟨a,_,ha,_,lt,_⟩ := ((htrace n before).2.1 x).mp vis
          by_cases final : j+1 = len x
          · rw [← hit]
            exact identify a ha (by omega) lt.le
          · simp [tagOf,hit,one,zero,final,parserStep,running,stack,v] at out
  · rintro ⟨x,a,ha,hc,le,rfl⟩
    exact emits x a ha hc le

private theorem unpack_payload {w : ℕ} (k : Key w) (v : Value w) :
    unpack (payload k v) = some (k,v) := by
  simp [unpack,payload,List.filter_map,k.property,Function.comp_def]

private theorem symbol_list {w : ℕ} (s : LiveSet w) (x : keys s) :
    (List.range (residentLength s x)).map (itemSymbol s x) =
      payload x.val ((s.lookup x.val).getD []) := by
  have h : (payload x.val ((s.lookup x.val).getD [])).length = residentLength s x := by
    simp [payload,residentLength,itemLength]
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp [itemSymbol,List.getElem?_eq_getElem hj]

private theorem empty_tag {ι : Type*} {m : ℕ} (L : ι → ℕ) (occ : Occupancy m ι) (d : Fin m) :
    tagOf L occ d = .empty ↔ occ d = none := by
  cases h : occ d with
  | none => simp [tagOf,h]
  | some p =>
    obtain ⟨x,j⟩ := p
    simp only [tagOf,h,reduceCtorEq,iff_false]
    split <;> (repeat' split) <;> decide

private theorem parsed_congr {m : ℕ} {W : Type*} {t : Fin m}
    (u v : Fin m → Tag) (a b : Fin m → W) (d : ℕ)
    (eq : ∀ j < d, u (shift t j) = v (shift t j) ∧ a (shift t j) = b (shift t j)) :
    parseRun u a t d = parseRun v b t d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := eq d (by omega)
    rw [scan_succ,scan_succ,ih (fun j hj => eq j (by omega)),h.1,h.2]

private theorem entry_congr {m w : ℕ} {t : Fin m} (a b : Fin m → Cell w 6) (d : ℕ)
    (eq : ∀ j ≤ d, a (shift t j) = b (shift t j)) :
    entryAt a t d = entryAt b t d := by
  classical
  let tag := fun (c : Fin m → Cell w 6) z => (unpackFlags (c z).2).tag
  let sym := fun (c : Fin m → Cell w 6) z => ((c z).1,(unpackFlags (c z).2).keyPart)
  have pars := parsed_congr (t:=t) (tag a) (tag b) (sym a) (sym b) d
    (fun j hj => by simp [tag,sym,eq j hj.le])
  have live : (∀ i < d, tag a (shift t i) ≠ .empty) ↔ ∀ i < d, tag b (shift t i) ≠ .empty := by
    constructor <;> intro h i hi <;> specialize h i hi <;> simpa [tag,eq i hi.le] using h
  unfold entryAt
  dsimp only
  simp only [tag,sym] at live pars
  simp only [live,pars,eq d le_rfl]

private theorem read_prefix {m w : ℕ} (t : Fin m) (cell : Fin m → Cell w 6) (n : ℕ)
    (hn : n ≤ m) {j : ℕ} (hj : j < n) :
    observed t ((List.range n).map fun d => cell (shift t d)) (shift t j) = cell (shift t j) := by
  simp [observed,distance_shift t j (hj.trans_le hn),List.getElem?_eq_getElem,
    hj, List.getElem_range]

private theorem render_flags {m w : ℕ} (s : LiveSet w) (c : keys s → Fin m)
    (occ : Occupancy m (keys s)) (d : Fin m) :
    (unpackFlags (render s c occ d).2).tag = tagOf (residentLength s) occ d ∧
    (unpackFlags (render s c occ d).2).home = decide (homeBit c d) ∧
    (unpackFlags (render s c occ d).2).stop = decide (stopBit c occ d) := by
  simp [render,flags_inverse]

private theorem entry_spec {m w : ℕ} (s : LiveSet w) (c : keys s → Fin m)
    (occ : Occupancy m (keys s)) (placed : IsCatalanPlacement (residentLength s) c occ)
    (empty : ∃ d, occ d = none) (t : Fin m) (d : ℕ) (hd : d < m) (p : Entry w) :
    entryAt (render s c occ) t d = some p ↔
    (∀ i < d, occ (shift t i) ≠ none) ∧ ∃ x a, occ a = some (x,0) ∧
      occ (shift t d) = some (x,residentLength s x - 1) ∧ cdist t a ≤ d ∧
      p = ⟨x.val,(s.lookup x.val).getD [],decide (stopBit c occ (shift t d))⟩ := by
  classical
  let wd (z : Fin m) : Symbol w := ((render s c occ z).1,(unpackFlags (render s c occ z).2).keyPart)
  have words (z x j) (hc : occ z = some (x,j)) : wd z = itemSymbol s x j := by
    simp [wd,render,flags_inverse,hc]
  have pos (x : keys s) : 1 ≤ residentLength s x := by
    have h := List.length_pos_iff.mpr x.val.property
    change 1 ≤ x.val.val.length + _
    omega
  let cell := render s c occ
  let state := (parseRun (tagOf (residentLength s) occ) wd t d).1
  let out := (parserStep state (tagOf (residentLength s) occ (shift t d)) (wd (shift t d))).2
  have tag_eq : (fun z => (unpackFlags (cell z).2).tag) = tagOf (residentLength s) occ :=
    funext (fun z => (render_flags s c occ z).1)
  have expr : entryAt cell t d = if ∀ i < d, occ (shift t i) ≠ none then
      (out.bind unpack).map (fun r => (⟨r.1,r.2,decide (stopBit c occ (shift t d))⟩ : Entry w)) else none := by
    unfold entryAt
    dsimp only
    simp only [cell] at tag_eq ⊢
    simp only [(render_flags s c occ _).1,(render_flags s c occ _).2.2,ne_eq,empty_tag]
    rfl
  rw [expr]
  by_cases live : ∀ i < d, occ (shift t i) ≠ none
  · simp only [if_pos live,live,true_and]
    have spec (ws : List (Symbol w)) := exact_output (residentLength s) pos occ placed.1 placed.2.1
      empty (itemSymbol s) wd words t d hd live ws
    constructor
    · intro he
      cases e : out with
      | none => simp [e] at he
      | some ws =>
        obtain ⟨x,a,ha,hend,le,rfl⟩ := (spec ws).mp e
        simp [e,symbol_list,unpack_payload] at he
        exact ⟨live,x,a,ha,hend,le,he.symm⟩
    · rintro ⟨_,x,a,ha,hend,le,rfl⟩
      have e : out = some ((List.range (residentLength s x)).map (itemSymbol s x)) :=
        (spec _).mpr ⟨x,a,ha,hend,le,rfl⟩
      simp [e,symbol_list,unpack_payload]
  · simp [live]

private theorem draw_bind {w : ℕ} {α β : Type} (d : Draw w α) (k : α → Draw w β) (ω : Omega w) :
    (d.bind k).eval ω = (k (d.eval ω)).eval ω := by
  induction d with
  | pure => rfl
  | sample s next ih => exact ih _

private theorem stop_eval {w : ℕ} (m t : ℕ) (ps : List (Entry w)) (ω : Omega w) :
    (stopHome m t ps).eval ω = true ↔ ∃ p ∈ ps, p.stop = true ∧ home m ω p.key = t := by
  induction ps with
  | nil => simp [stopHome,Draw.eval]
  | cons p ps ih =>
    have eq : (homeObservation m p.key).eval ω = home m ω p.key := rfl
    by_cases hs : p.stop = true
    · by_cases matchHome : home m ω p.key = t <;>
        simp [stopHome,hs,Draw.eval,eq,matchHome,ih]
    · simp [stopHome,hs,ih]

private theorem lookup_mem {w : ℕ} (s : LiveSet w) (k : Key w) :
    (s.lookup k).isSome ↔ k ∈ keys s := by
  induction s with
  | nil => simp [LiveSet.lookup, keys]
  | cons p s ih =>
    by_cases matchKey : p.1 = k
    · simp [LiveSet.lookup,keys,matchKey]
    · simpa [LiveSet.lookup,keys,matchKey,Ne.symm matchKey] using ih

private theorem shift_cdist {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  rw [Nat.add_mod_mod]
  have ar : a.val + (b.val + m - a.val) = b.val + m := by have := a.isLt; omega
  rw [ar,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]

private theorem canonical_home {m w : ℕ} [NeZero m] (ω : Omega w) (k : Key w) :
    (canonical m (ω (0,k))).val = home m ω k := by
  change min _ _ = min _ _
  rw [min_comm]
  rfl

private def done {m w : ℕ} (ω : Omega w) (t : Fin m) (n : ℕ) (homeOK : Prop)
    (isEmpty : ℕ → Prop) (es : List (Entry w)) : Prop :=
  ¬ homeOK ∨ (∃ d < n, isEmpty d) ∨ m ≤ n ∨
    ∃ p ∈ es, p.stop = true ∧ home m ω p.key = t.val

private noncomputable def result {w : ℕ} (k : Key w) (n : ℕ) (es : List (Entry w)) (stop : Prop) :
    Option (Answer w) := by
  classical
  exact if n=0 then none else
    match es.find? (fun p => decide (p.key=k)) with
    | some p => some (some p.value)
    | none => if stop then some none else none

private theorem evaluate {m w : ℕ} (t : Fin m) (k : Key w) (xs : List (Cell w 6)) (ω : Omega w) :
    let n := min m xs.length
    let rd := observed t xs
    let es := (List.range n).filterMap (entryAt rd t)
    (StaticReader.inspect t k xs).eval ω = result k n es (done ω t n
      ((unpackFlags (rd t).2).home = true) (fun d => (unpackFlags (rd (shift t d)).2).tag = .empty) es) := by
  classical
  dsimp only
  unfold StaticReader.inspect result
  dsimp only
  split
  · rfl
  · split
    · rename_i found
      rw [found]
      rfl
    · rename_i miss
      rw [miss]
      simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
      split
      next simple =>
        simp only [Draw.eval]
        unfold done
        split <;> simp_all only [Bool.not_eq_true] <;> grind
      next complex =>
        rw [draw_bind]
        simp only [Draw.eval,stop_eval]
        unfold done
        split <;> split <;> simp_all only [Bool.not_eq_true] <;> grind

private theorem query_bound {m : ℕ} {ι : Type*} (L : ι → ℕ) (c : ι → Fin m)
    (occ : Occupancy m ι) (target : Option ι) (t : Fin m) (n : ℕ)
    (bound : queryCost L c occ target t ≤ n) :
    0 < n ∧ (¬homeBit c t ∨ m ≤ n ∨ ∃ d < n, queryStopsAt L c occ target t (shift t d)) := by
  classical
  unfold queryCost at bound
  split at bound
  next empty => exact ⟨by omega,Or.inl empty⟩
  next present =>
    cases f : (List.range m).find? (fun d => decide (queryStopsAt L c occ target t (shift t d))) with
    | none =>
      rw [f] at bound
      exact ⟨(Nat.zero_lt_of_lt t.isLt).trans_le bound,Or.inr (Or.inl bound)⟩
    | some d =>
      rw [f] at bound
      have hd : queryStopsAt L c occ target t (shift t d) := by simpa using List.find?_some f
      change d+1 ≤ n at bound
      exact ⟨by omega,Or.inr (Or.inr ⟨d,by omega,hd⟩)⟩


private theorem physical_result {m w : ℕ} (s : LiveSet w) (c : keys s → Fin m)
    (occ : Occupancy m (keys s)) (t : Fin m) (k : Key w) (ω : Omega w) (n : ℕ) (hn : n ≤ m) :
    let cell := render s c occ
    let xs := (List.range n).map fun d => cell (shift t d)
    let es := (List.range n).filterMap (entryAt cell t)
    (StaticReader.inspect t k xs).eval ω = result k n es
      (done ω t n (homeBit c t) (fun d => occ (shift t d) = none) es) := by
  classical
  dsimp only
  rw [evaluate]
  simp only [List.length_map,List.length_range,min_eq_right hn]
  let cell := render s c occ
  let xs := (List.range n).map fun d => cell (shift t d)
  let rd := observed t xs
  have eq (i : ℕ) (hi : i < n) : rd (shift t i) = cell (shift t i) :=
    read_prefix t cell n hn hi
  have same : (List.range n).filterMap (entryAt rd t) = (List.range n).filterMap (entryAt cell t) := by
    apply List.filterMap_congr
    intro d hd
    exact entry_congr rd cell d (fun j hj => eq j (hj.trans_lt (List.mem_range.mp hd)))
  change result k n _ _ = result k n _ _
  rw [show (List.range n).filterMap (entryAt (observed t ((List.range n).map fun d => render s c occ (shift t d))) t) =
    (List.range n).filterMap (entryAt (render s c occ) t) from same]
  by_cases h : 0 < n
  · have zero : shift t 0 = t := Fin.ext (by simp [shift,Nat.mod_eq_of_lt t.isLt])
    have first : rd t = cell t := by simpa [zero] using eq 0 h
    congr 1
    apply propext
    unfold done
    have hbit : (unpackFlags (rd t).2).home = decide (homeBit c t) := first ▸ (render_flags ..).2.1
    have empt : (∃ d < n, (unpackFlags (rd (shift t d)).2).tag = .empty) ↔ ∃ d < n, occ (shift t d) = none := by
      constructor <;> rintro ⟨d,hd,he⟩ <;> refine ⟨d,hd,?_⟩
      · rwa [eq d hd,(render_flags ..).1,empty_tag] at he
      · simpa [eq d hd,cell,(render_flags ..).1,empty_tag] using he
    change (¬ (unpackFlags (rd t).2).home = true ∨ _ ∨ _ ∨ _) ↔ _
    simp only [hbit,decide_eq_true_eq]
    exact or_congr Iff.rfl (or_congr empt Iff.rfl)
  · have z : n=0 := by omega
    simp [z,result]

private theorem search {m w : ℕ} [NeZero m] (s : LiveSet w) (k : Key w) (ω : Omega w)
    (occ : Occupancy m (keys s))
    (placed : IsCatalanPlacement (residentLength s) (fun x => canonical m (ω (0,x.val))) occ)
    (empty : ∃ z, occ z = none) (n : ℕ) (hn : n ≤ m) :
    let c := fun x : keys s => canonical m (ω (0,x.val))
    let t := canonical m (ω (0,k))
    let target := if h : k ∈ keys s then some (⟨k,h⟩ : keys s) else none
    let out := (StaticReader.inspect t k ((List.range n).map fun d => render s c occ (shift t d))).eval ω
    (∀ a, out = some a → a = s.lookup k) ∧
      (queryCost (residentLength s) c occ target t ≤ n ∨ m ≤ n → out.isSome) := by
  classical
  let L := residentLength s
  let c := fun x : keys s => canonical m (ω (0,x.val))
  let t := canonical m (ω (0,k))
  let target := if h : k ∈ keys s then some (⟨k,h⟩ : keys s) else none
  let es := (List.range n).filterMap (entryAt (render s c occ) t)
  let stop := done ω t n (homeBit c t) (fun d => occ (shift t d) = none) es
  dsimp only
  rw [physical_result s c occ t k ω n hn]
  change (∀ a, result k n es stop = some a → a = s.lookup k) ∧
    (queryCost L c occ target t ≤ n ∨ m ≤ n → (result k n es stop).isSome)
  have atEntry (p : Entry w) (hp : p ∈ es) :
      ∃ d < n, ∃ x a, occ a = some (x,0) ∧ occ (shift t d) = some (x,L x-1) ∧
        cdist t a ≤ d ∧ p = ⟨x.val,(s.lookup x.val).getD [],decide (stopBit c occ (shift t d))⟩ := by
    obtain ⟨d,hd,hh⟩ := List.mem_filterMap.mp hp
    have lt := List.mem_range.mp hd
    exact ⟨d,lt,((entry_spec s c occ placed empty t d (lt.trans_le hn) p).mp hh).2⟩
  have atEnd (x : keys s) (home : c x = t) (e : Fin m) (endSlot : occ e = some (x,L x-1))
      (short : cdist t e < n) :
      (⟨x.val,(s.lookup x.val).getD [],decide (stopBit c occ e)⟩ : Entry w) ∈ es := by
    obtain ⟨a,ha,_⟩ := placed.1.2.1 x 0 (by have := List.length_pos_iff.mpr x.val.property; change 0 < x.val.val.length + _; omega)
    have rule := placed.2.2 x a e ha endSlot
    change cdist (c x) a ≤ cdist (c x) e ∧ ∀ j ≤ cdist (c x) e, occ (shift (c x) j) ≠ none at rule
    rw [home] at rule
    apply List.mem_filterMap.mpr
    refine ⟨cdist t e,List.mem_range.mpr short,(entry_spec s c occ placed empty t _ (short.trans_le hn) _).mpr ?_⟩
    rw [shift_cdist]
    exact ⟨fun j hj => rule.2 j hj.le,x,a,ha,endSlot,rule.1,rfl⟩
  have lastSlot (x : keys s) : ∃ e, occ e = some (x,L x-1) := by
    have pos := List.length_pos_iff.mpr x.val.property
    have lt : L x-1 < L x := by change _ + _ - 1 < x.val.val.length + _; omega
    exact (placed.1.2.1 x _ lt).exists
  have reach (hstop : stop) (hk : k ∈ keys s) : ∃ p ∈ es, p.key = k := by
    let x : keys s := ⟨k,hk⟩
    obtain ⟨e,he⟩ := lastSlot x
    suffices le : cdist t e < n from ⟨_,atEnd x rfl e he le,rfl⟩
    rcases hstop with nohome | hole | full | matchHome
    · exact (nohome ⟨x,rfl⟩).elim
    · obtain ⟨j,hj,hole⟩ := hole
      obtain ⟨a,ha,_⟩ := placed.1.2.1 x 0 (by have := List.length_pos_iff.mpr k.property; change 0 < k.val.length + _; omega)
      have before := (placed.2.2 x a e ha he).2
      by_contra! le
      exact before j (by change j ≤ cdist t e; omega) hole
    · exact (distance_lt t e).trans_le full
    · obtain ⟨p,hp,mark,home⟩ := matchHome
      obtain ⟨d,lt,y,a,ha,endSlot,_,ep⟩ := atEntry p hp
      subst p
      change decide (stopBit c occ (shift t d)) = true at mark
      have hmark := of_decide_eq_true mark
      obtain ⟨y',j,hy,last⟩ := hmark
      have hy' := (Prod.mk.inj (Option.some.inj (hy.symm.trans endSlot))).1
      subst y'
      have homeY : c y = t := Fin.ext ((canonical_home ω y.val).trans home)
      have le := last x (by exact homeY.symm) e _ he
      change cdist (c y) e ≤ cdist (c y) (shift t d) at le
      rw [homeY,distance_shift t d (lt.trans_le hn)] at le
      exact le.trans_lt lt
  have decisive (bnd : queryCost L c occ target t ≤ n ∨ m ≤ n) :
      0 < n ∧ ((∃ p ∈ es, p.key = k) ∨ stop) := by
    rcases bnd with bnd | full
    · obtain ⟨pos,reason⟩ := query_bound L c occ target t n bnd
      refine ⟨pos,?_⟩
      rcases reason with noHome | full | ⟨d,hd,doStop⟩
      · exact Or.inr (Or.inl noHome)
      · exact Or.inr (Or.inr (Or.inr (Or.inl full)))
      · rcases doStop with hole | ⟨x,found,e⟩ | ⟨x,_,home,e,marked⟩
        · exact Or.inr (Or.inr (Or.inl ⟨d,hd,hole⟩))
        · have key : x.val = k := by
            dsimp [target] at found
            split at found
            next => cases found; rfl
            next => contradiction
          exact Or.inl ⟨_,atEnd x (by change canonical m (ω (0,x.val)) = t; simp [key,t]) _
            e (by rwa [distance_shift t d (hd.trans_le hn)]),key⟩
        · right
          apply Or.inr (Or.inr (Or.inr _))
          exact ⟨_,atEnd x home _ e (by rwa [distance_shift t d (hd.trans_le hn)]),
            by simpa using marked, (canonical_home ω x.val).symm.trans (congrArg Fin.val home)⟩
    · exact ⟨(NeZero.pos m).trans_le full,Or.inr (Or.inr (Or.inr (Or.inl full)))⟩
  by_cases z : n = 0
  · simp only [result,if_pos z,reduceCtorEq,false_implies,implies_true,true_and]
    intro bnd
    have := (decisive bnd).1
    omega
  change (∀ a, _ → a = s.lookup k) ∧ _
  simp only [result,if_neg z]
  cases f : es.find? (fun p => decide (p.key = k)) with
  | some p =>
    have key : p.key = k := by simpa using List.find?_some f
    obtain ⟨_,_,x,_,_,_,_,hp⟩ := atEntry p (List.mem_of_find?_eq_some f)
    subst p
    change x.val = k at key
    have hmem := (lookup_mem s k).mpr (key ▸ x.property)
    have v : s.lookup k = some ((s.lookup k).getD []) := by
      cases h : s.lookup k <;> simp_all
    constructor
    · intro a h
      change some (some ((s.lookup x.val).getD [])) = some a at h
      exact (Option.some.inj h).symm.trans (key ▸ v.symm)
    · intro _
      rfl
  | none =>
    have noMatch : ¬ ∃ p ∈ es, p.key = k := by
      simpa [List.find?_eq_none] using f
    constructor
    · intro a eq
      change (if stop then some none else none) = some a at eq
      split at eq
      next stop =>
        have miss : k ∉ keys s := fun hk => noMatch (reach stop hk)
        have empty' : s.lookup k = Option.none := by
          cases h : s.lookup k with
          | none => rfl
          | some v => exact (miss ((lookup_mem s k).mp (by simp [h]))).elim
        simpa [empty'] using (Option.some.inj eq).symm
      next => contradiction
    · intro bnd
      have stop := (decisive bnd).2.resolve_left noMatch
      simp [stop]
universe u
open MeasureTheory
private theorem mem_scan {m : ℕ} (t d : Fin m) : d ∈ scanFrom t := by
  exact List.mem_map.mpr ⟨cdist t d, List.mem_range.mpr (distance_lt _ _), shift_cdist _ _⟩

private theorem sorted_scan {m : ℕ} (t : Fin m) :
    (scanFrom t).Pairwise (fun a b => cdist t a < cdist t b) := by
  rw [scanFrom, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (S := fun i j => cdist t (shift t i) < cdist t (shift t j))
      _ List.pairwise_lt_range
  intro i j hi hj hij
  rwa [distance_shift _ _ (List.mem_range.mp hi), distance_shift _ _ (List.mem_range.mp hj)]

noncomputable def freeScan {m : ℕ} {ι : Type u}
    (occ : Occupancy m ι) (t : Fin m) : List (Fin m) :=
  (scanFrom t).filter (fun d => decide (occ d = none))

private theorem mem_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t d : Fin m) :
    d ∈ freeScan occ t ↔ occ d = none := by
  simp [freeScan, mem_scan]

private theorem sorted_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).Pairwise (fun a b => cdist t a < cdist t b) :=
  (sorted_scan t).filter _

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


private theorem home_prefix {m : ℕ} {ι : Type u} (len : ι → ℕ) (c : ι → Fin m)
    (order : List ι) (hnd : order.Nodup) :
    (∀ d x j, bottomUp len c order d = some (x,j) → x ∈ order) ∧
    ∀ x a e, bottomUp len c order a = some (x,0) → bottomUp len c order e = some (x,len x - 1) →
      cdist (c x) a ≤ cdist (c x) e ∧
      ∀ k ≤ cdist (c x) e, bottomUp len c order (shift (c x) k) ≠ none := by
  induction order using List.reverseRecOn with
  | nil => simp [bottomUp]
  | append_singleton order y ih =>
    have nd := List.nodup_append.mp hnd
    obtain ⟨oldMem, oldPrefix⟩ := ih nd.1
    let old := bottomUp len c order
    let cells := (freeScan old (c y)).take (len y)
    let new := placeItem len c old y
    have cell (d : Fin m) : new d = if d ∈ cells then some (y,cells.idxOf d) else old d := rfl
    have fresh : y ∉ order := fun hy => nd.2.2 _ hy _ (List.mem_singleton_self _) rfl
    have prev (d : Fin m) (hd : old d ≠ none) : new d ≠ none := by
      rw [cell]; split_ifs <;> simp_all
    have inserted (d : Fin m) (j : ℕ) (h : new d = some (y,j)) :
        d ∈ cells ∧ cells.idxOf d = j := by
      rw [cell] at h
      split_ifs at h with hd
      · exact ⟨hd, (Prod.mk.inj (Option.some.inj h)).2⟩
      · exact (fresh (oldMem d y j h)).elim
    have other (d : Fin m) (x : ι) (j : ℕ) (hxy : x ≠ y) (h : new d = some (x,j)) :
        old d = some (x,j) := by
      rw [cell] at h
      split_ifs at h with hd
      · exact (hxy (Prod.mk.inj (Option.some.inj h)).1.symm).elim
      · exact h
    have same : bottomUp len c (order ++ [y]) = new := by simp [new,old,bottomUp]
    rw [same]
    constructor
    · intro d x j hx
      by_cases hxy : x = y
      · simp [hxy]
      · exact List.mem_append_left _ (oldMem d x j (other d x j hxy hx))
    · intro x a e ha he
      by_cases hxy : x = y
      · subst x
        obtain ⟨ha, hi⟩ := inserted a 0 ha
        obtain ⟨he, hj⟩ := inserted e _ he
        have hs : cells.Pairwise (fun d b => cdist (c y) d < cdist (c y) b) :=
          (sorted_freeScan old (c y)).take
        constructor
        · by_cases hae : a = e
          · simp [hae]
          · have ia := List.idxOf_lt_length_of_mem ha
            have ie := List.idxOf_lt_length_of_mem he
            have hlt : cells.idxOf a < cells.idxOf e := by
              by_contra! hn
              have eq : cells.idxOf a = cells.idxOf e := by omega
              exact hae ((List.getElem_idxOf ia).symm.trans (by simpa only [eq] using List.getElem_idxOf ie))
            have hp := List.pairwise_iff_getElem.mp hs _ _ ia ie hlt
            simpa only [List.getElem_idxOf] using hp.le
        · intro k hk
          let d := shift (c y) k
          change new d ≠ none
          by_cases hd : old d = none
          · have hdist : cdist (c y) d = k := distance_shift _ _ (lt_of_le_of_lt hk (distance_lt _ _))
            have hmem : d ∈ cells := mem_take_of_distance_le he hd (hdist ▸ hk)
            simp [cell d, hmem]
          · exact prev d hd
      · obtain ⟨h1,h2⟩ := oldPrefix x a e (other a x _ hxy ha) (other e x _ hxy he)
        exact ⟨h1,fun k hk => prev _ (h2 k hk)⟩

private theorem arch_placement {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι] (len : ι → ℕ)
    (hlen : ∀ x, 1 ≤ len x) (hroom : ∑ x, len x < m) (h : ι → unitInterval) :
    IsCatalanPlacement len (fun z => canonical m (h z)) (arch m len h) := by
  let order := archOrder m len h
  have perm : order.Perm (Finset.univ : Finset ι).toList := List.mergeSort_perm _ _
  have hn := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hall (x : ι) : x ∈ order := perm.mem_iff.mpr (by simp)
  obtain ⟨hp,hnest⟩ := lemma_3_3 len hlen (fun z => canonical m (h z)) order hn hall hroom
  exact ⟨hp, hnest, (home_prefix len _ order hn).2⟩


private theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

private theorem arch_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    {β : Type*} [MeasurableSpace β] (f : (ι → Fin m) → Occupancy m ι → β) :
    Measurable fun h : ι → unitInterval => f (fun z => canonical m (h z)) (arch m len h) := by
  let C := ι → Fin m
  let B := ι → ι → Bool
  let homes (h : ι → unitInterval) : C := fun z => canonical m (h z)
  have hc : Measurable homes := measurable_pi_lambda _ (fun z => (measurable_canonical m).comp (measurable_pi_apply z))
  have hk (x : ι) : Measurable fun h => archKey m len h x := by
    let start (v : C) : ℝ := ((runStart len v (v x)).val : ℝ)
    have hs := (measurable_of_finite start).comp hc
    let r (h : ι → unitInterval) := (m : ℝ) * (h x : ℝ) - start (homes h)
    have hr : Measurable r := (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply x))).sub hs
    exact (hr.add measurable_const).ite (measurableSet_lt hr measurable_const) hr
  let cmp (h : ι → unitInterval) : B := fun y z => decide (archKey m len h z ≤ archKey m len h y)
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro y
    apply measurable_pi_lambda
    intro z
    have hs := measurableSet_le (hk z) (hk y)
    change Measurable fun h => decide (archKey m len h z ≤ archKey m len h y)
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [e] using (measurable_const (a := true)).ite hs (measurable_const (a := false))
  let read (p : C × B) := f p.1 (bottomUp len p.1 ((Finset.univ : Finset ι).toList.mergeSort p.2))
  exact (measurable_of_finite read).comp (hc.prodMk hb)



private theorem vacancy {m : ℕ} {ι : Type*} [Fintype ι] {len : ι → ℕ} {occ : Occupancy m ι}
    (placed : IsPlacement len occ) (room : ∑ x, len x < m) : ∃ z, occ z = none := by
  classical
  by_contra! filled
  let p (d : Fin m) := (Option.ne_none_iff_exists'.mp (filled d)).choose
  have spec (d : Fin m) : occ d = some (p d) := (Option.ne_none_iff_exists'.mp (filled d)).choose_spec
  let f (d : Fin m) : Σ x, Fin (len x) := ⟨(p d).1,⟨(p d).2,placed.1 d _ _ (spec d)⟩⟩
  have inj : Function.Injective f := by
    intro d e same
    let unwrap (a : Σ x, Fin (len x)) := (a.1,a.2.val)
    have pair : p d = p e := congrArg unwrap same
    exact (placed.2.1 _ _ (placed.1 d _ _ (spec d))).unique (spec d) ((spec e).trans (congrArg some pair.symm))
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_sigma] at card
  omega

private theorem draw_snapshot {m w : ℕ} [NeZero m] (s : LiveSet w) :
    ∃ build : Draw w (Memory m w 6), ∀ ω : Omega w,
      build.eval ω = render s (fun x => canonical m (ω (0,x.val))) (arch m (residentLength s) (fun x => ω (0,x.val))) := by
  classical
  let enum := (Finset.univ : Finset (keys s)).toList
  let requests := enum.map fun x => (0,x.val)
  let vals (us : List unitInterval) (x : keys s) := us[enum.idxOf x]?.getD 0
  have read (ω : Omega w) : vals (requests.map ω) = fun x => ω (0,x.val) := by
    funext x
    have mem : x ∈ enum := by simp [enum]
    have lt := List.idxOf_lt_length_iff.mpr mem
    simp [vals,requests,List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf]
  let code := Fintype.equivFin (Memory m w 6)
  let coord (v : keys s → unitInterval) :=
    (code (render s (fun x => canonical m (v x)) (arch m (residentLength s) v))).val
  let o : Observation w := {
    requests := requests
    statistic := fun us => coord (vals us)
    measurable_statistic := by
      simp only [read]
      exact (arch_observe m (residentLength s) (fun c occ => (code (render s c occ)).val)).comp
        (measurable_pi_lambda _ (fun x => measurable_pi_apply (0,x.val))) }
  let build : Draw w (Memory m w 6) := .sample o fun n =>
    .pure (if h : n < Fintype.card (Memory m w 6) then code.symm ⟨n,h⟩ else initialMemory _ _ _)
  refine ⟨build,fun ω => ?_⟩
  have ev : o.eval ω = coord (fun x => ω (0,x.val)) := congrArg coord (read ω)
  simp only [build,Draw.eval,ev,coord,Fin.isLt,dif_pos,Fin.eta,Equiv.symm_apply_apply]

end ImmutableARCH

open ImmutableARCH

theorem solution {m w : ℕ} [NeZero m] (s : LiveSet w)
    (room : (∑ x : keys s, residentLength s x) < m) :
    ∃ build : Draw w (Memory m w 6), ∀ ω : Omega w,
      let c := fun x : keys s => canonical m (ω (0,x.val))
      let occ := arch m (residentLength s) (fun x => ω (0,x.val))
      build.eval ω = render s c occ ∧ ∀ k : Key w, ∀ n ≤ m,
        let t := canonical m (ω (0,k))
        let out := (StaticReader.inspect t k ((List.range n).map fun d => build.eval ω (shift t d))).eval ω
        (∀ a, out = some a → a = s.lookup k) ∧ (archScan m s k ω ≤ n ∨ m ≤ n → out.isSome) := by
  classical
  obtain ⟨build,spec⟩ := draw_snapshot (m:=m) s
  refine ⟨build,fun ω => ?_⟩
  dsimp only
  refine ⟨spec ω,fun k n hn => ?_⟩
  let L := residentLength s
  let h (x : keys s) := ω (0,x.val)
  have pos (x : keys s) : 1 ≤ L x := by
    have len := List.length_pos_iff.mpr x.val.property
    change 1 ≤ x.val.val.length + _
    omega
  have placed := arch_placement L pos room h
  rw [spec ω]
  exact search s k ω (arch m L h) placed (vacancy placed.1 room) n hn
