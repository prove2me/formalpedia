-- Prove2me | solution 1 for CatalanHashing.Dynamic.exact_low_load_answers
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T16:33:57.069988+00:00
-- url     : https://prove2.me/submissions/3f1ef68b-6b68-42fd-9c91-78b12029da89

import Definitions.hex_c1.hex_4b.Def_CatalanHashing_Dynamic_Buddy
import Definitions.hex_4d.hex_58.Def_CatalanHashing_Dynamic_StaticReader
import Definitions.hex_6a.hex_52.Def_CatalanHashing_Dynamic_ResidentOverlay
import Definitions.hex_f5.hex_d7.Def_CatalanHashing_Dynamic_ExactLookupMachine
import Definitions.hex_ba.hex_e7.Def_CatalanHashing_Dynamic_LowLoadMachine
import Mathlib
import Theorems.hex_a5.hex_82.Thm_CatalanHashing_Dynamic_lemma_6_3

namespace CatalanHashing.Dynamic.GroupedMemory
open WindowRouting WindowKernels BufferedRows ResidentOverlay

/-- Address translation for the main table and the four auxiliary lanes. -/
def mainAddr (G S : ℕ) (hm : 0 < slots G S) (i : ℕ) : Fin (slots G S) :=
  ⟨mainPos S i % slots G S,Nat.mod_lt _ hm⟩
def sideAddr (G S : ℕ) (hm : 0 < slots G S) (i : ℕ) (l : Fin 4) : Fin (slots G S) :=
  ⟨sidePos S i l % slots G S,Nat.mod_lt _ hm⟩

/-- Physical metadata permits the first six bits to encode a static cell. -/
def narrowStatic {w b : ℕ} (cell : Cell w b) : Cell w 6 :=
  (cell.1,cell.2.setWidth 6)

def widenStatic {w b : ℕ} (cell : Cell w 6) : Cell w (b+6) :=
  (cell.1,cell.2.setWidth (b+6))

/-- Unwrap just the main words of a rounded scan, capped at one full cycle. -/
def mainWords {α : Type} (m H : ℕ) (xs : List α) : List α :=
  (List.range (min m ((xs.length/(H+4))*H))).filterMap fun d =>
    xs[(d/H)*(H+4)+d%H]?

/-- Buffer query rounds consume the first three side cells, in lane order. -/
def bufferWords {α : Type} (H : ℕ) (xs : List α) : List (Fin 3 → Option α) :=
  (List.range (xs.length/(H+4))).map fun j l => xs[j*(H+4)+H+l.val]?

private theorem flattened_length {α : Type} (rows : List (List α)) (b : ℕ)
    (sizes : ∀ x ∈ rows, x.length = b) : rows.flatten.length = rows.length*b := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append,sizes x (by simp),ih (fun z hz => sizes _ (by simp [hz]))]
    simp [Nat.succ_mul,Nat.add_comm]

private theorem flattened_at {α : Type} (rows : List (List α)) (b : ℕ)
    (sizes : ∀ x ∈ rows, x.length = b) (i j : ℕ) (hi : i < rows.length) (hj : j < b) :
    rows.flatten[i*b+j]? = rows[i][j]? := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := sizes x (by simp)
    rw [List.flatten_cons]
    cases i with
    | zero => simp [List.getElem?_append_left (by omega : j < x.length)]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have a : x.length ≤ (i+1)*b+j := by rw [Nat.succ_mul]; omega
      rw [List.getElem?_append_right a]
      rw [show (i+1)*b+j-x.length = i*b+j by rw [Nat.succ_mul,hx]; omega]
      exact ih (fun z hz => sizes _ (by simp [hz])) i hi'

theorem prefixes_count {M w b : ℕ} (mem : Memory M w b) (rows seen) :
    (prefixes mem rows seen).length = rows.length := by
  induction rows generalizing seen <;> simp [prefixes, *]

private theorem prefix_eq {M w b : ℕ} (mem : Memory M w b) (rows seen) (j : ℕ)
    (hj : j < (prefixes mem rows seen).length) :
    (prefixes mem rows seen)[j] = seen ++ ((rows.take (j+1)).map (List.map mem)).flatten := by
  induction rows generalizing seen j with
  | nil => simp [prefixes] at hj
  | cons a as ih =>
    cases j with
    | zero => simp [prefixes]
    | succ j =>
      simp only [prefixes,List.getElem_cons_succ]
      rw [ih]
      simp [List.append_assoc]

def rounds (G S H t : ℕ) (hm : 0 < slots G S) :=
  (List.range (G*S)).map fun j => roundAddresses G S H t j hm

def snap {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ) (hm : 0 < slots G S) (j : ℕ)
    (hj : j < G*S) : List (Cell w b) :=
  (prefixes mem (rounds G S H t hm) [])[j]'(by simpa [prefixes_count,rounds] using hj)

theorem snap_rows {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ)
    (hm : 0 < slots G S) (j : ℕ) (hj : j < G*S) :
    snap mem H t hm j hj = ((List.range (j+1)).map fun i => (roundAddresses G S H t i hm).map mem).flatten := by
  unfold snap
  rw [prefix_eq]
  simp [rounds,←List.map_take,List.take_range,Nat.min_eq_left (by omega : j+1 ≤ G*S),Function.comp_def]

private theorem row_size (G S H t j : ℕ) (hm : 0 < slots G S) :
    (roundAddresses G S H t j hm).length = H+4 := by simp [roundAddresses]

theorem snap_length {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ)
    (hm : 0 < slots G S) (j : ℕ) (hj : j < G*S) :
    (snap mem H t hm j hj).length = (j+1)*(H+4) := by
  rw [snap_rows,flattened_length _ (H+4)]
  · simp
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp [row_size]

private theorem snap_cell {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ)
    (hm : 0 < slots G S) (j : ℕ) (hj : j < G*S) (i q : ℕ) (hi : i ≤ j) (hq : q < H+4) :
    (snap mem H t hm j hj)[i*(H+4)+q]? = ((roundAddresses G S H t i hm).map mem)[q]? := by
  rw [snap_rows,flattened_at _ (H+4) _ i q (by simp; omega) hq]
  · simp
  · intro x hx
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
    simp [row_size]

private theorem main_at (G S H t i q : ℕ) (hm : 0 < slots G S) (hq : q < H) :
    (roundAddresses G S H t i hm)[q]? = some (mainAddr G S hm (t+i*H+q)) := by
  unfold roundAddresses
  rw [List.getElem?_append_left (by simpa using hq)]
  simp [hq,mainAddr]

private theorem side_at (G S H t i : ℕ) (hm : 0 < slots G S) (l : Fin 4) :
    (roundAddresses G S H t i hm)[H+l.val]? = some (sideAddr G S hm (t/S+i) l) := by
  unfold roundAddresses
  rw [List.getElem?_append_right (by simp)]
  simp [sideAddr,List.getElem?_eq_getElem,l.isLt]

private theorem filter_range {α : Type} (n : ℕ) (f : ℕ → Option α) (g : ℕ → α)
    (agree : ∀ d < n, f d = some (g d)) : (List.range n).filterMap f = (List.range n).map g := by
  rw [← List.filterMap_eq_map']
  apply List.filterMap_congr
  intro d hd
  exact agree d (List.mem_range.mp hd)

theorem main_projection {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ)
    (hm : 0 < slots G S) (j : ℕ) (hj : j < G*S) (hH : 0 < H) :
    mainWords (G*S) H (snap mem H t hm j hj) =
      (List.range (min (G*S) ((j+1)*H))).map (fun d => mem (mainAddr G S hm (t+d))) := by
  unfold mainWords
  rw [snap_length,Nat.mul_div_cancel _ (by omega : 0 < H+4)]
  apply filter_range
  intro d hd
  have a := (lt_min_iff.mp hd).2
  have row : d/H ≤ j := by have := (Nat.div_lt_iff_lt_mul hH).mpr a; omega
  have slot := Nat.mod_lt d hH
  rw [snap_cell _ _ _ _ _ _ _ _ row (by omega),List.getElem?_map,main_at _ _ _ _ _ _ _ slot]
  simp [Nat.add_assoc,Nat.div_add_mod']

theorem fourth_projection {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ)
    (hm : 0 < slots G S) (j : ℕ) (hj : j < G*S) :
    fourth H (snap mem H t hm j hj) =
      (List.range (j+1)).map (fun i => mem (sideAddr G S hm (t/S+i) 3)) := by
  unfold fourth
  rw [snap_length,Nat.mul_div_cancel _ (by omega : 0 < H+4)]
  apply filter_range
  intro i hi
  rw [Nat.add_assoc,snap_cell _ _ _ _ _ _ _ _ (by omega) (by omega),List.getElem?_map]
  change Option.map mem ((roundAddresses G S H t i hm)[H+(3 : Fin 4).val]?) = _
  rw [side_at]
  rfl

theorem buffer_projection {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ)
    (hm : 0 < slots G S) (j : ℕ) (hj : j < G*S) :
    bufferWords H (snap mem H t hm j hj) =
      (List.range (j+1)).map (fun i l => some (mem (sideAddr G S hm (t/S+i) ⟨l.val,by omega⟩))) := by
  unfold bufferWords
  rw [snap_length,Nat.mul_div_cancel _ (by omega : 0 < H+4)]
  apply List.map_congr_left
  intro i hi
  funext l
  have il := List.mem_range.mp hi
  have hl := l.isLt
  rw [Nat.add_assoc,snap_cell _ _ _ _ _ _ _ _ (by omega) (by omega),List.getElem?_map]
  change Option.map mem ((roundAddresses G S H t i hm)[H+(⟨l.val,by omega⟩ : Fin 4).val]?) = _
  rw [side_at]
  rfl

/-- Interleave disjoint main and side images by physical group and offset. -/
def assemble {G S : ℕ} {α : Type} (main : ℕ → α) (side : ℕ → Fin 4 → α) :
    Fin (slots G S) → α := fun i =>
  let row := i.val / (S+4)
  let col := i.val % (S+4)
  if col < S then main (row*S+col) else side row ⟨(col-S)%4,by omega⟩

private theorem row_mod (G a r q : ℕ) (hg : 0 < G) (hq : q < a) :
    (r*a+q) % (G*a) = (r%G)*a+q := by
  have small : (r%G)*a+q < G*a := by
    have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt (Nat.mod_lt r hg))
    rw [Nat.succ_mul] at this
    omega
  have div := Nat.mod_add_div r G
  have fit : r*a+q = (r%G)*a+q+(r/G)*(G*a) := by
    calc
      r*a+q = ((r%G)+G*(r/G))*a+q := congrArg (fun z => z*a+q) div.symm
      _ = _ := by ring
  rw [fit,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]

private theorem main_split (S t : ℕ) :
    mainPos S t = (t/S)*(S+4)+t%S := by
  unfold mainPos
  have h := Nat.mod_add_div t S
  calc
    t + 4*(t/S) = (t%S+S*(t/S))+4*(t/S) := by rw [h]
    _ = _ := by ring

private theorem quotient (r a q : ℕ) (hq : q < a) : (r*a+q)/a=r := by
  rw [Nat.mul_comm r a,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hq,Nat.add_zero]

private theorem groups_pos {G S : ℕ} (hm : 0 < slots G S) : 0 < G := by
  by_contra! h
  have zero : G=0 := by omega
  simp [slots,zero] at hm

theorem assemble_main {G S : ℕ} {α : Type} (main : ℕ → α) (side : ℕ → Fin 4 → α)
    (hm : 0 < slots G S) (hS : 0 < S) (i : ℕ) :
    assemble main side (mainAddr G S hm i) = main (i % (G*S)) := by
  have hg : 0<G := groups_pos hm
  have q := Nat.mod_lt i hS
  have q' : i%S < S+4 := by omega
  have addr : (mainAddr G S hm i).val = ((i/S)%G)*(S+4)+i%S := by
    change mainPos S i % (G*(S+4)) = _
    rw [main_split,row_mod _ _ _ _ hg q']
  simp only [assemble,addr,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt q',
    quotient _ _ _ q',if_pos q]
  congr 1
  have := row_mod G S (i/S) (i%S) hg q
  rw [Nat.div_add_mod'] at this
  exact this.symm

theorem assemble_side {G S : ℕ} {α : Type} (main : ℕ → α) (side : ℕ → Fin 4 → α)
    (hm : 0 < slots G S) (i : ℕ) (l : Fin 4) :
    assemble main side (sideAddr G S hm i l) = side (i%G) l := by
  have hg : 0<G := groups_pos hm
  have q : S+l.val<S+4 := by have := l.isLt; omega
  have addr : (sideAddr G S hm i l).val = (i%G)*(S+4)+(S+l.val) := by
    change (i*(S+4)+S+l.val) % (G*(S+4)) = _
    rw [Nat.add_assoc,row_mod _ _ _ _ hg q]
  simp only [assemble,addr,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt q,quotient _ _ _ q,Nat.not_lt.mpr (Nat.le_add_right ..),
    if_false,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt l.isLt]

theorem sideAddr_reduce {G S : ℕ} (hm : 0 < slots G S) (i : ℕ) (l : Fin 4) :
    sideAddr G S hm (i%G) l = sideAddr G S hm i l := by
  apply Fin.ext
  have hg := groups_pos hm
  have hq : S+l.val < S+4 := by have := l.isLt; omega
  change (_ + S + l.val) % (G*(S+4)) = (_ + S + l.val) % (G*(S+4))
  rw [Nat.add_assoc,Nat.add_assoc,row_mod _ _ _ _ hg hq,row_mod _ _ _ _ hg hq,Nat.mod_mod]

end CatalanHashing.Dynamic.GroupedMemory

namespace CatalanHashing.Dynamic.DeletionLane
open WindowCharges WindowKernels WindowRouting ResidentOverlay GroupedMemory BufferedRows
open scoped Classical

theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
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

theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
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


theorem distance_self {m : ℕ} (t : Fin m) : cdist t t = 0 := by
  have ht := t.isLt
  simp [cdist, show t.val + m - t.val = m by omega]

theorem distance_eq_zero {m : ℕ} {t d : Fin m} (h : cdist t d = 0) : d = t := by
  rw [← shift_distance t d, h]
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt t.isLt]


/-- The unit-record table before replacing its keys by packed words. -/
structure Placed {κ : Type} {G : ℕ} (home : κ → Fin G) (s : Finset κ) (table : Fin G → Option κ) : Prop where
  support : ∀ k, k ∈ s ↔ ∃ p, table p = some k
  unique : ∀ x a e, table a = some x → table e = some x → a = e
  path : ∀ k e, table e = some k → ∀ j ≤ cdist (home k) e, table (shift (home k) j) ≠ none

theorem empty_placed {κ : Type} {G : ℕ} (home : κ → Fin G) :
    Placed home ∅ (fun _ => none) := by
  constructor <;> simp

noncomputable def occ {κ : Type} {G : ℕ} (s : Finset κ) (table : Fin G → Option κ) :
    Occupancy G s := fun p => (table p).bind fun k =>
      if hk : k ∈ s then some (⟨k,hk⟩,0) else none

private theorem member {κ : Type} {G : ℕ} {home : κ → Fin G} {s : Finset κ} {table : Fin G → Option κ}
    (h : Placed home s table) (d : Fin G) (x : s) (j : ℕ) :
    occ s table d = some (x,j) ↔ table d = some x.val ∧ j = 0 := by
  cases hd : table d with
  | none => simp [occ,hd]
  | some y =>
    have hy := (h.support y).mpr ⟨d,hd⟩
    simp [occ,hd,hy,Subtype.ext_iff,eq_comm,and_comm]

theorem typed {κ : Type} {G : ℕ} {home : κ → Fin G} {s : Finset κ} {table : Fin G → Option κ}
    (h : Placed home s table) :
    IsCatalanPlacement (fun _ : s => 1) (fun x => home x.val) (occ s table) := by
  have same (x : s) (d : Fin G) : InInterval (fun _ : s => 1) (occ s table) x d ↔ table d = some x.val := by
    constructor
    · rintro ⟨a,e,ha,he,le⟩
      have ha' := ((member h a x 0).mp ha).1
      have he' := ((member h e x 0).mp he).1
      have eq := h.unique _ _ _ he' ha'
      subst e
      rw [distance_self] at le
      rwa [distance_eq_zero (Nat.eq_zero_of_le_zero le)]
    · intro hd
      have cell := (member h d x 0).mpr ⟨hd,rfl⟩
      exact ⟨d,d,cell,cell,le_rfl⟩
  have none_iff (d : Fin G) : occ s table d = none ↔ table d = none := by
    cases hd : table d with
    | none => simp [occ,hd]
    | some x => simp [occ,hd,(h.support x).mpr ⟨d,hd⟩]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro d x j hj
    have := ((member h d x j).mp hj).2
    change j < 1
    omega
  · intro x j hj
    have z : j=0 := by change j<1 at hj; omega
    obtain ⟨d,hd⟩ := (h.support x.val).mp x.property
    exact ⟨d,(member h d x j).mpr ⟨hd,z⟩,fun e he => h.unique _ _ _ ((member h e x j).mp he).1 hd⟩
  · intro x j l a b e _ hj hl lt
    have h1 := ((member h b x j).mp hj).2
    have h2 := ((member h e x l).mp hl).2
    omega
  · intro x d hd
    exact fun hn => by simpa [(same x d).mp hd] using (none_iff d).mp hn
  · intro x y ne
    left
    rintro d ⟨hx,hy⟩
    exact ne (Subtype.ext (Option.some.inj (((same x d).mp hx).symm.trans ((same y d).mp hy))))
  · intro x y ne _ d hy j hj
    exact ne (Subtype.ext (Option.some.inj (((member h d x j).mp hj).1.symm.trans ((same y d).mp hy))))
  · intro x a e ha he
    have ha' := ((member h a x 0).mp ha).1
    have he' := ((member h e x 0).mp he).1
    rw [h.unique _ _ _ ha' he']
    exact ⟨le_rfl,fun j hj hn => h.path x.val e he' j hj ((none_iff _).mp hn)⟩

theorem forget_occ {κ : Type} {G : ℕ} {home : κ → Fin G} {s : Finset κ} {table : Fin G → Option κ}
    (h : Placed home s table) (d : Fin G) :
    ((occ s table d).map fun p => p.1.val) = table d := by
  cases hd : table d with
  | none => simp [occ,hd]
  | some x => simp [occ,hd,(h.support x).mpr ⟨d,hd⟩]

theorem first_empty {κ : Type} {G : ℕ} {home : κ → Fin G} {s : Finset κ} {table : Fin G → Option κ}
    (h : Placed home s table) (room : s.card < G) (t : Fin G) :
    let d := gap (fun p => table p ≠ none) t
    d < G ∧ table (shift t d) = none ∧ ∀ j < d, table (shift t j) ≠ none := by
  classical
  have hole : ∃ p, table p = none := by
    by_contra! full
    let y (p : Fin G) := (Option.ne_none_iff_exists'.mp (full p)).choose
    have yv (p : Fin G) : table p = some (y p) := (Option.ne_none_iff_exists'.mp (full p)).choose_spec
    let f (p : Fin G) : s := ⟨y p,(h.support _).mpr ⟨p,yv p⟩⟩
    have inj : Function.Injective f := by
      intro a b eq
      have same : y a=y b := congrArg Subtype.val eq
      exact h.unique _ _ _ (yv a) ((yv b).trans (congrArg some same.symm))
    have := Fintype.card_le_of_injective f inj
    simp at this
    omega
  dsimp only
  cases hit : (List.range G).find? (fun j => decide (¬ table (shift t j) ≠ none)) with
  | none =>
    obtain ⟨p,hp⟩ := hole
    have fail := List.find?_range_eq_none.mp hit (cdist t p) (distance_lt _ _)
    simp [shift_distance,hp] at fail
  | some d =>
    have eq : gap (fun p => table p ≠ none) t = d := by
      unfold gap
      convert congrArg (fun o : Option ℕ => o.getD G) hit using 1 <;> congr! <;> exact Subsingleton.elim _ _
    rw [eq]
    obtain ⟨ok,range,before⟩ := List.find?_range_eq_some.mp hit
    exact ⟨List.mem_range.mp range,by simpa using ok,fun j hj => by simpa using before j hj⟩

noncomputable def put {κ : Type} {G : ℕ} (home : κ → Fin G) (table : Fin G → Option κ) (k : κ) :
    Fin G → Option κ :=
  Function.update table (shift (home k) (gap (fun p => table p ≠ none) (home k))) (some k)

theorem put_placed {κ : Type} [DecidableEq κ] {G : ℕ} {home : κ → Fin G} {s : Finset κ} {table : Fin G → Option κ}
    (h : Placed home s table) (room : s.card < G) (k : κ) (fresh : k ∉ s) :
    Placed home (insert k s) (put home table k) := by
  let d := gap (fun p => table p ≠ none) (home k)
  let e := shift (home k) d
  obtain ⟨hd,hole,before⟩ := first_empty h room (home k)
  have no (p : Fin G) : table p ≠ some k := fun hp => fresh ((h.support k).mpr ⟨p,hp⟩)
  have split (p : Fin G) : put home table k p = if p=e then some k else table p := by
    classical
    by_cases eq : p=e <;> simp [put,Function.update_apply,e,d,eq] at *
  have keep (p : Fin G) (hp : table p ≠ none) : put home table k p ≠ none := by
    rw [split]; split <;> simp_all
  constructor
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | old
      · exact ⟨e,by simp [split]⟩
      · obtain ⟨p,hp⟩ := (h.support x).mp old
        have ne : p≠e := fun eq => by subst p; rw [hole] at hp; contradiction
        exact ⟨p,by simpa [split,ne] using hp⟩
    · rintro ⟨p,hp⟩
      rw [split] at hp
      split at hp
      next => exact Finset.mem_insert.mpr (Or.inl (Option.some.inj hp).symm)
      next => exact Finset.mem_insert_of_mem ((h.support _).mpr ⟨_,hp⟩)
  · intro x a b ha hb
    rw [split] at ha hb
    split at ha <;> split at hb
    · simp_all
    · exact ((no b) (by simpa [Option.some.inj ha] using hb)).elim
    · exact ((no a) (by simpa [Option.some.inj hb] using ha)).elim
    · exact h.unique _ _ _ ha hb
  · intro x p hp j hj
    rw [split] at hp
    split at hp
    next eq =>
      have key := Option.some.inj hp
      subst x
      subst p
      rw [distance_shift _ _ hd] at hj
      rcases lt_or_eq_of_le hj with lt | rfl
      · exact keep _ (before j lt)
      · simp [split,e,d]
    next => exact keep _ (h.path _ _ hp _ hj)

end CatalanHashing.Dynamic.DeletionLane

namespace CatalanHashing.Dynamic.LowLoadAccess
open BufferAction BufferPass BufferWords ForwardBuffer BackupLevels LowLoadTrace
abbrev Rows (w : ℕ) := List (R w)

/-- A compositional judgment that retains both the final image and the greatest
address reached by a complete execution. -/
def Runs {w : ℕ} {α : Type} (m : M w α) (rows : Rows w) (a : α) (out : Rows w) (limit : ℕ) : Prop :=
  ∃ n ≤ limit, m.exec rows = some ⟨a,out,n⟩

theorem weaken {w : ℕ} {α : Type} {m : M w α} {rows out : Rows w} {a : α} {n n' : ℕ}
    (h : Runs m rows a out n) (le : n ≤ n') : Runs m rows a out n' := by
  obtain ⟨k,hk,ok⟩ := h; exact ⟨k,hk.trans le,ok⟩

theorem pure_ok {w : ℕ} {α : Type} (a : α) (rows : Rows w) (n : ℕ) :
    Runs (pure a) rows a rows n := ⟨0,Nat.zero_le _,rfl⟩

theorem bind_ok {w : ℕ} {α β : Type} {m : M w α} {f : α → M w β} {rows mid out : Rows w}
    {a : α} {b : β} {n : ℕ} (h : Runs m rows a mid n) (next : Runs (f a) mid b out n) :
    Runs (m >>= f) rows b out n := by
  obtain ⟨j,hj,one⟩ := h
  obtain ⟨k,hk,two⟩ := next
  refine ⟨max j k,max_le hj hk,?_⟩
  change (m.thenDo f).exec rows=_
  simp [exec_then,one,two]

theorem read_ok {w : ℕ} (rows : Rows w) {d n : ℕ} (h : d<rows.length) (hn : d<n) :
    Runs (readAt d) rows rows[d] rows n := by
  refine ⟨d+1,hn,?_⟩
  simp [readAt,Cmd.exec,List.getElem?_eq_getElem h]

theorem lane_ok {w : ℕ} (rows : Rows w) {d n : ℕ} (h : d<rows.length) (hn : d<n) (l : Fin 3) :
    Runs (laneWord d l) rows (rows[d] l) rows n :=
  bind_ok (read_ok rows h hn) (pure_ok _ _ _)

theorem write_ok {w : ℕ} (rows : Rows w) {d n : ℕ} (h : d<rows.length) (hn : d<n) (r : R w) :
    Runs (writeAt d r) rows () (rows.set d r) n := by
  refine ⟨d+1,hn,?_⟩; simp [writeAt,Cmd.exec,h]

def setLane {w : ℕ} (rows : Rows w) (d : ℕ) (l : Fin 3) (v : Cell w 1) :=
  rows.modify d (fun r => Function.update r l v)

theorem put_ok {w : ℕ} (rows : Rows w) {d n : ℕ} (h : d<rows.length) (hn : d<n) (l : Fin 3) (v : Cell w 1) :
    Runs (putWord d l v) rows () (setLane rows d l v) n := by
  simp only [setLane,List.modify_eq_set,List.getElem?_eq_getElem h,Option.getD_some]
  exact bind_ok (read_ok rows h hn) (write_ok rows h hn _)

theorem opt_ok {w : ℕ} {α : Type} (a : α) (rows : Rows w) (n : ℕ) :
    Runs (required (some a)) rows a rows n := pure_ok _ _ _

def entryAt {w : ℕ} (Q : ℕ) (rows : Rows w) (d : ℕ) : Option Record :=
  (rows[d]?).bind (fun r => (Headers.decode Q (r 1).1).entry)

theorem entry_get {w : ℕ} (Q : ℕ) (rows : Rows w) {d : ℕ} (h : d<rows.length) :
    entryAt Q rows d = (Headers.decode Q (rows[d] 1).1).entry := by simp [entryAt,List.getElem?_eq_getElem h]

/-- Candidate directory slots, in probe order, through a known first gap. -/
def candidates {w : ℕ} (Q fp : ℕ) (rows : Rows w) (d : ℕ) : ℕ → List (ℕ × Record)
  | 0 => []
  | k+1 =>
    let tail := candidates Q fp rows (d+1) k
    match entryAt Q rows d with
    | none => tail
    | some a => if a.fingerprint=fp then (d,a)::tail else tail

theorem directory_ok {w : ℕ} (Q fp : ℕ) (rows : Rows w) (d k fuel : ℕ) (enough : k<fuel)
    (fits : d+k<rows.length) (empty : entryAt Q rows (d+k)=none)
    (occupied : ∀ j<k, (entryAt Q rows (d+j)).isSome) :
    Runs (directory Q fp fuel d) rows ⟨candidates Q fp rows d k,some (d+k)⟩ rows (d+k+1) := by
  induction k generalizing fuel d with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold directory
      apply bind_ok (lane_ok rows (by omega) (by omega) 1)
      simp only [Nat.add_zero] at empty
      dsimp only
      rw [←entry_get Q rows (d:=d) (by omega),empty]
      simpa [candidates] using (pure_ok (⟨[],some d⟩:DirectoryScan) rows (d+0+1))
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hd : d<rows.length := by omega
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (occupied 0 (by omega))
      simp only [Nat.add_zero] at ha
      have swap : d+1+k=d+(k+1) := by omega
      have rest := ih (d+1) fuel (by omega) (by omega) (by simpa [swap] using empty)
        (fun j hj => by simpa [Nat.add_assoc,Nat.add_comm 1 j] using occupied (j+1) (by omega))
      simp only [swap] at rest
      unfold directory
      apply bind_ok (lane_ok rows hd (by omega) 1)
      dsimp only
      rw [←entry_get Q rows hd,ha]
      apply bind_ok rest
      split <;> rename_i h <;> simpa [candidates,ha,h] using
        (pure_ok _ rows (d+(k+1)+1))

private theorem idThen {w : ℕ} {α : Type} (m : Cmd w α) : m.thenDo Cmd.ret = m := by
  induction m with
  | ret => rfl
  | fail => rfl
  | read d f ih => change Cmd.read d _ = _; congr; funext r; exact ih r
  | write d r next ih => change Cmd.write d r _ = _; rw [ih]

private theorem assocThen {w : ℕ} {α β γ : Type} (m : Cmd w α) (f : α → Cmd w β) (g : β → Cmd w γ) :
    (m.thenDo f).thenDo g = m.thenDo (fun a => (f a).thenDo g) := by
  induction m with
  | ret => rfl
  | fail => rfl
  | read d q ih => change Cmd.read d _ = Cmd.read d _; congr; funext r; exact ih r
  | write d r next ih => change Cmd.write d r _ = Cmd.write d r _; rw [ih]

instance (w : ℕ) : LawfulMonad (Cmd w) :=
  LawfulMonad.mk' _ idThen (fun _ _ => rfl) assocThen

theorem map_reads {w : ℕ} {α β : Type} (xs : List α) (f : α → M w β) (g : α → β) (rows : Rows w)
    (n : ℕ) (h : ∀ x ∈ xs, Runs (f x) rows (g x) rows n) :
    Runs (xs.mapM f) rows (xs.map g) rows n := by
  induction xs with
  | nil => exact pure_ok _ _ _
  | cons x xs ih =>
    rw [List.mapM_cons,List.map_cons]
    exact bind_ok (h x (by simp)) (bind_ok (ih (fun a ha => h a (by simp [ha]))) (pure_ok _ _ _))

theorem filter_reads {w : ℕ} {α β : Type} (xs : List α) (f : α → M w (Option β)) (g : α → Option β)
    (rows : Rows w) (n : ℕ) (h : ∀ x ∈ xs, Runs (f x) rows (g x) rows n) :
    Runs (xs.filterMapM f) rows (xs.filterMap g) rows n := by
  induction xs with
  | nil => exact pure_ok _ _ _
  | cons x xs ih =>
    rw [List.filterMapM_cons,List.filterMap_cons]
    apply bind_ok (h x (by simp))
    have tail := ih (fun a ha => h a (by simp [ha]))
    cases v : g x with
    | none => exact tail
    | some y => exact bind_ok tail (pure_ok _ _ _)

def backCell {w : ℕ} (Q : ℕ) (rows : Rows w) (off : ℕ) : Option Chunk :=
  rows[off]?.bind fun r => Chunk.decode Q (r 2)

theorem chunk_roundtrip {Q w : ℕ} (pos : 0<Q) (fits : Q^3≤2^w) (c : Chunk)
    (small : ∀ x ∈ [c.owner,c.keyLength,c.valueLength],x<Q) :
    Chunk.decode Q (c.encode (w:=w) Q)=some c := by
  cases c with
  | mk o k v =>
    have full := unpack (w:=w) pos [o,k,v] small fits
    simp only [Chunk.decode,Chunk.encode]
    change digits Q 3 (pack (w:=w) Q [o,k,v]).toNat = [o,k,v] at full
    rw [full]
    rfl

def finishProbe (id off : ℕ) (cell : Option Chunk) : Option Probe :=
  match cell with
  | none => some (.free off)
  | some c => if c.owner=id then some (.found off c) else none

theorem probe_ok {w : ℕ} (Q G t id : ℕ) (l : Level) (rows : Rows w) (d k fuel n : ℕ)
    (enough : k<fuel) (safe : ∀ i ≤ k, l.offset G t (d+i) 0 < min rows.length n)
    (before : ∀ i < k, finishProbe id (d+i) (backCell Q rows (l.offset G t (d+i) 0))=none)
    (a : Probe) (atEnd : finishProbe id (d+k) (backCell Q rows (l.offset G t (d+k) 0))=some a) :
    Runs (probe Q G t id l fuel d) rows a rows n := by
  induction k generalizing d fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hs := safe 0 (by omega)
      simp only [Nat.add_zero,lt_min_iff] at hs
      unfold probe
      apply bind_ok (lane_ok rows hs.1 hs.2 2)
      simp only [Nat.add_zero,backCell,List.getElem?_eq_getElem hs.1,Option.bind_some] at atEnd
      cases h : Chunk.decode Q (rows[l.offset G t d 0] 2) with
      | none => simp [h,finishProbe] at atEnd ⊢; subst a; exact pure_ok _ _ _
      | some c =>
        by_cases owner : c.owner=id
        · simp [h,finishProbe,owner] at atEnd ⊢; subst a; exact pure_ok _ _ _
        · simp [h,finishProbe,owner] at atEnd
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hs := safe 0 (by omega)
      simp only [Nat.add_zero,lt_min_iff] at hs
      have prior := before 0 (by omega)
      simp only [Nat.add_zero,backCell,List.getElem?_eq_getElem hs.1,Option.bind_some] at prior
      unfold probe
      apply bind_ok (lane_ok rows hs.1 hs.2 2)
      cases h : Chunk.decode Q (rows[l.offset G t d 0] 2) with
      | none => simp [h,finishProbe] at prior
      | some c =>
        by_cases owner : c.owner=id
        · simp [h,finishProbe,owner] at prior
        · simp only [if_neg owner]
          apply ih (d+1) fuel (by omega)
          · intro i hi; simpa only [Nat.add_assoc,Nat.add_comm 1 i] using safe (i+1) (by omega)
          · intro i hi; simpa only [Nat.add_assoc,Nat.add_comm 1 i] using before (i+1) (by omega)
          · simpa only [Nat.add_assoc,Nat.add_comm 1 k] using atEnd

theorem fetch_ok {w : ℕ} (G t : ℕ) (atChunk : Location) (rows : Rows w) (n : ℕ)
    (words : ℕ → Word w) (safe : ∀ j < atChunk.2.2.keyLength+atChunk.2.2.valueLength,
      atChunk.1.offset G t atChunk.2.1 (j+1) < min rows.length n)
    (rep : ∀ j (hj : j < atChunk.2.2.keyLength+atChunk.2.2.valueLength),
      ((rows[atChunk.1.offset G t atChunk.2.1 (j+1)]'((lt_min_iff.mp (safe j hj)).1)) 2).1=words j) :
    Runs (getCopy G t atChunk) rows ((List.range (atChunk.2.2.keyLength+atChunk.2.2.valueLength)).map words) rows n := by
  apply map_reads
  intro j hj
  have small := List.mem_range.mp hj
  have bounds := lt_min_iff.mp (safe j small)
  apply bind_ok (lane_ok rows bounds.1 bounds.2 2)
  rw [←rep j small]
  exact pure_ok _ _ _

end CatalanHashing.Dynamic.LowLoadAccess

namespace CatalanHashing.Dynamic.BufferImage
open BufferWords BufferAction BufferPass LowLoadAccess BufferExecution ThreeLaneBuffer LowLoadTrace WindowRouting

structure Fields (G w : ℕ) where
  primary : Fin G → Option (Symbol × Word w)
  entries : Fin G → Option Record
  backing : Fin G → Cell w 1

def initial (G w : ℕ) : Fields G w := ⟨fun _ => none,fun _ => none,fun _ => (0,0)⟩

def hdr {G w : ℕ} (s : Fields G w) (p : Fin G) : Headers := ⟨(s.primary p).map Prod.fst,s.entries p⟩

def row {G w : ℕ} (Q : ℕ) (s : Fields G w) (p : Fin G) : R w :=
  fun l => if l=0 then (((s.primary p).map Prod.snd).getD 0,0)
    else if l=1 then ((hdr s p).encode Q,0) else s.backing p

def image {G w : ℕ} (Q : ℕ) (s : Fields G w) : Image G w 1 := fun p => row Q s p.1 p.2

def rows {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) : Rows w := scan (image Q s) t G

theorem row0 {G w : ℕ} (Q : ℕ) (s : Fields G w) (p : Fin G) :
    row Q s p 0=(((s.primary p).map Prod.snd).getD 0,0) := rfl
theorem row1 {G w : ℕ} (Q : ℕ) (s : Fields G w) (p : Fin G) :
    row Q s p 1=((hdr s p).encode Q,0) := rfl
theorem row2 {G w : ℕ} (Q : ℕ) (s : Fields G w) (p : Fin G) : row Q s p 2=s.backing p := rfl

theorem initial_image (G w Q : ℕ) : image Q (initial G w)=zero G w 1 := by
  funext p
  obtain ⟨p,l⟩ := p
  fin_cases l <;> simp [image,row,hdr,initial,zero,Headers.encode,Headers.fields,pack,number]

theorem len {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) : (rows Q s t).length=G := by simp [rows,scan]

theorem getrow {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) {d : ℕ} (hd : d<G) :
    (rows Q s t)[d]'(by rw [len]; exact hd)=row Q s (shift t d) := by simp [rows,scan,image,hd]

theorem optrow {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) {d : ℕ} (hd : d<G) :
    (rows Q s t)[d]?=some (row Q s (shift t d)) := by rw [List.getElem?_eq_getElem (by rw [len]; exact hd),getrow _ _ _ hd]

theorem from_rows {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) : imageFrom t (rows Q s t) = image Q s := by
  funext p; obtain ⟨p,l⟩ := p
  simp only [imageFrom,optrow Q s t (distance_lt t p),shift_distance,Option.getD_some,image]

def Small {G w : ℕ} (Q : ℕ) (s : Fields G w) : Prop :=
  ∀ p, ∀ a ∈ (hdr s p).fields,a<Q

theorem read_header {G w : ℕ} (Q : ℕ) (s : Fields G w) (p : Fin G)
    (hq : 0<Q) (fits : Q^11≤2^w) (small : Small Q s) : Headers.decode Q ((row Q s p 1).1)=hdr s p :=
  headers_roundtrip hq fits _ (small p)

def putEntry {G w : ℕ} (s : Fields G w) (p : Fin G) (v : Option Record) : Fields G w :=
  {s with entries:=Function.update s.entries p v}

def putBackup {G w : ℕ} (s : Fields G w) (p : Fin G) (v : Cell w 1) : Fields G w :=
  {s with backing:=Function.update s.backing p v}

theorem shifted_eq {G : ℕ} (t : Fin G) {j k : ℕ} (hj : j<G) (hk : k<G) :
    shift t j=shift t k ↔ j=k := by
  constructor
  · intro e; simpa only [distance_shift t j hj,distance_shift t k hk] using congrArg (cdist t) e
  · rintro rfl; rfl

theorem set_rows {G w : ℕ} (Q : ℕ) (s s' : Fields G w) (t : Fin G) (d : ℕ) (hd : d<G) (l : Fin 3) (v : Cell w 1)
    (changed : row Q s' (shift t d)=Function.update (row Q s (shift t d)) l v)
    (unchanged : ∀ p, p≠shift t d → row Q s' p=row Q s p) :
    setLane (rows Q s t) d l v=rows Q s' t := by
  apply List.ext_getElem
  · simp [setLane,len]
  · intro j h1 h2
    have hj : j<G := by simpa [len] using h2
    simp only [setLane,List.getElem_modify]
    rw [getrow _ _ _ hj,getrow _ _ _ hj]
    by_cases eq : j=d
    · subst j; simpa using changed.symm
    · simpa [eq,Ne.symm eq] using (unchanged _ ((shifted_eq t hj hd).not.mpr eq)).symm

theorem backup_patch {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) (d : ℕ) (hd : d<G) (v : Cell w 1) :
    setLane (rows Q s t) d 2 v=rows Q (putBackup s (shift t d) v) t := by
  apply set_rows _ _ _ _ _ hd
  · funext l; fin_cases l <;> simp [row,putBackup,hdr,Function.update]
  · intro p ne; funext l; fin_cases l <;> simp [row,putBackup,hdr,Function.update,ne]

theorem entry_patch {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) (d : ℕ) (hd : d<G) (v : Option Record) :
    let h := hdr s (shift t d)
    setLane (rows Q s t) d 1 (({h with entry:=v}:Headers).encode Q,0)=rows Q (putEntry s (shift t d) v) t := by
  apply set_rows _ _ _ _ _ hd
  · funext l; fin_cases l <;> simp [row,putEntry,hdr,Function.update]
  · intro p ne; funext l; fin_cases l <;> simp [row,putEntry,hdr,Function.update,ne]

theorem change_entry {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) (d n : ℕ) (hd : d<G) (hn : d<n)
    (v : Option Record) (pos : 0<Q) (fits : Q^11≤2^w) (small : Small Q s) :
    Runs (setHeaders Q d (fun h => {h with entry:=v})) (rows Q s t) ()
      (rows Q (putEntry s (shift t d) v) t) n := by
  have h : d<(rows Q s t).length := by rwa [len]
  apply bind_ok (lane_ok _ h hn 1)
  dsimp only
  rw [getrow Q s t hd,read_header _ _ _ pos fits small]
  rw [←entry_patch Q s t d hd v]
  exact put_ok _ h hn _ _

end CatalanHashing.Dynamic.BufferImage

namespace CatalanHashing.Dynamic.PrimaryPaint
open LowLoadAccess BufferAction BufferPass BufferWords

def blocked {w : ℕ} (Q id cls : ℕ) (r : R w) : Bool :=
  (Headers.decode Q (r 1).1).symbol.any (fun y => decide (ahead y id cls))

def painted {w : ℕ} (Q id cls index : ℕ) (a : Word w) (r : R w) : R w :=
  let h := Headers.decode Q (r 1).1
  Function.update (Function.update r 0 (a,0)) 1
    (({h with symbol:=some ⟨id,cls,index⟩}:Headers).encode Q,0)

/-- Traverse a prefix of the original physical rows. Previously placed higher
priority symbols stay in place. Each other row consumes the next coded word. -/
inductive Paint {w : ℕ} (Q id cls : ℕ) : ℕ → List (Word w) → Rows w → Rows w → ℕ → Prop where
  | done (i : ℕ) (rows : Rows w) : Paint Q id cls i [] rows rows 0
  | skip {i a as r xs ys n} : blocked Q id cls r=true → Paint Q id cls i (a::as) xs ys n →
      Paint Q id cls i (a::as) (r::xs) (r::ys) (n+1)
  | take {i a as r xs ys n} : blocked Q id cls r=false → Paint Q id cls (i+1) as xs ys n →
      Paint Q id cls i (a::as) (r::xs) (painted Q id cls i a r::ys) (n+1)

theorem exists_paint {w : ℕ} (Q id cls : ℕ) (index : ℕ) (words : List (Word w)) (rows : Rows w)
    (room : words.length ≤ rows.countP (!blocked Q id cls ·)) :
    ∃ out n, Paint Q id cls index words rows out n := by
  induction rows generalizing index words with
  | nil =>
    have : words=[] := by simpa using room
    subst words; exact ⟨_,_,.done ..⟩
  | cons r xs ih =>
    cases words with
    | nil => exact ⟨_,_,.done ..⟩
    | cons a as =>
      cases hb : blocked Q id cls r with
      | true =>
        obtain ⟨out,n,h⟩ := ih index (a::as) (by simpa [List.countP_cons,hb] using room)
        exact ⟨_,_,.skip hb h⟩
      | false =>
        obtain ⟨out,n,h⟩ := ih (index+1) as (by simpa [List.countP_cons,hb] using room)
        exact ⟨_,_,.take hb h⟩

theorem lengths {w Q id cls index n : ℕ} {words : List (Word w)} {xs ys : Rows w}
    (p : Paint Q id cls index words xs ys n) : n≤xs.length ∧ ys.length=xs.length := by
  induction p with
  | done => simp
  | skip _ _ ih => simpa using ih
  | take _ _ ih => simpa using ih

private theorem change_next {w : ℕ} (pre : Rows w) (r : R w) (xs : Rows w) (l : Fin 3) (v : Cell w 1) :
    setLane (pre++r::xs) pre.length l v = pre++(Function.update r l v)::xs := by
  induction pre with
  | nil => rfl
  | cons a pre ih => exact congrArg (List.cons a) ih

theorem execute {w Q id cls index n : ℕ} {words : List (Word w)} {xs ys : Rows w}
    (p : Paint Q id cls index words xs ys n) (pre : Rows w) (fuel : ℕ) (enough : n≤fuel) :
    Runs (place Q id cls fuel pre.length index words) (pre++xs) (some (pre.length+n)) (pre++ys) (pre.length+n) := by
  induction p generalizing pre fuel with
  | done i rows =>
    cases fuel <;> simpa [place] using (pure_ok (some pre.length) (pre++rows) pre.length)
  | @skip i a as r xs ys n stop p ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hd : pre.length<(pre++r::xs).length := by simp
      have hn : pre.length<pre.length+(n+1) := by omega
      unfold place
      apply bind_ok (lane_ok _ hd hn 1)
      have get : (pre++r::xs)[pre.length]=r := by simp
      rw [get]
      dsimp only
      rw [show (Headers.decode Q (r 1).1).symbol.any (fun y => decide (ahead y id cls))=true from stop,if_pos rfl]
      simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm 1 n] using
        ih (pre++[r]) fuel (by omega)
  | @take i a as r xs ys n stop p ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hd : pre.length<(pre++r::xs).length := by simp
      have hn : pre.length<pre.length+(n+1) := by omega
      unfold place
      apply bind_ok (lane_ok _ hd hn 1)
      have get : (pre++r::xs)[pre.length]=r := by simp
      rw [get]
      dsimp only
      rw [show (Headers.decode Q (r 1).1).symbol.any (fun y => decide (ahead y id cls))=false from stop,if_neg (by decide)]
      apply bind_ok (put_ok _ hd hn 0 (a,0))
      rw [change_next]
      apply bind_ok (put_ok _ (by simp) hn 1 _)
      rw [change_next]
      simpa [painted,List.append_assoc,Nat.add_assoc,Nat.add_comm 1 n] using
        ih (pre++[painted Q id cls i a r]) fuel (by omega)

def taken {w : ℕ} (Q id cls : ℕ) (xs : Rows w) (d : ℕ) : ℕ :=
  (xs.take d).countP (!blocked Q id cls ·)

theorem exact_count {w Q id cls index n : ℕ} {words : List (Word w)} {xs ys : Rows w}
    (p : Paint Q id cls index words xs ys n) :
    taken Q id cls xs n=words.length ∧ ∀ k<n, taken Q id cls xs k<words.length := by
  induction p with
  | done => simp [taken]
  | @skip i a as r xs ys n stop p ih =>
    constructor
    · simpa [taken,List.countP_cons,stop] using ih.1
    · intro k hk
      cases k with
      | zero => simp [taken]
      | succ k => simpa [taken,List.countP_cons,stop] using ih.2 k (by omega)
  | @take i a as r xs ys n stop p ih =>
    constructor
    · simpa [taken,List.countP_cons,stop] using ih.1
    · intro k hk
      cases k with
      | zero => simp [taken]
      | succ k => simpa [taken,List.countP_cons,stop] using ih.2 k (by omega)

/-- Full pointwise behavior of the physical row updates, including preservation
of the membership entry and the entire third lane. -/
theorem cells {w Q id cls index n : ℕ} {words : List (Word w)} {xs ys : Rows w}
    (p : Paint Q id cls index words xs ys n) (d : ℕ) :
    ys[d]? = xs[d]?.map (fun r =>
      if d<n ∧ blocked Q id cls r=false then
        let j := taken Q id cls xs d
        painted Q id cls (index+j) (words[j]?.getD 0) r
      else r) := by
  induction p generalizing d with
  | done i rows => simp
  | @skip i a as r xs ys n stop p ih =>
    cases d with
    | zero => simp [stop]
    | succ d => simpa [taken,List.countP_cons,stop] using ih d
  | @take i a as r xs ys n stop p ih =>
    cases d with
    | zero => simp [stop,taken]
    | succ d => simpa [taken,List.countP_cons,stop,Nat.add_assoc,Nat.add_comm 1] using ih d

end CatalanHashing.Dynamic.PrimaryPaint

namespace CatalanHashing.Dynamic.PrimaryRanks
open scoped Classical

/-- Number of positions available to a copy in a completed forward prefix. -/
noncomputable def count (A : ℕ → Prop) (n : ℕ) := ((Finset.range n).filter A).card

theorem count_zero (A : ℕ → Prop) : count A 0=0 := by simp [count]

theorem count_next (A : ℕ → Prop) (n : ℕ) : count A (n+1) = count A n + if A n then 1 else 0 := by
  by_cases h : A n <;> simp [count,Finset.range_add_one,Finset.filter_insert,h]

theorem count_mono (A : ℕ → Prop) : Monotone (count A) := by
  apply monotone_nat_of_le_succ; intro n; rw [count_next]; omega

theorem fewer {A B : ℕ → Prop} (h : ∀ n, B n → A n) (n : ℕ) : count B n ≤ count A n := by
  apply Finset.card_le_card
  intro j hj; obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj; exact Finset.mem_filter.mpr ⟨hj,h _ hb⟩

theorem at_most_one_per_cell (A : ℕ → Prop) {i j : ℕ} (h : i≤j) :
    count A j ≤ count A i+(j-i) := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j h ih => rw [count_next]; split <;> omega

theorem increasing {A : ℕ → Prop} {i j : ℕ} (hi : A i) (lt : i<j) : count A i < count A j := by
  have first := count_next A i
  exact (by rw [first,if_pos hi]; omega : count A i < count A (i+1)).trans_le (count_mono A lt)

/-- First completed prefix that contains the requested number of available cells. -/
noncomputable def finish (A : ℕ → Prop) (s : ℕ) (enough : ∃ j,s≤count A j) := Nat.find enough

theorem finish_upper (A : ℕ → Prop) (s j : ℕ) (h : s≤count A j) :
    finish A s ⟨j,h⟩ ≤ j := Nat.find_min' _ h

theorem completed (A : ℕ → Prop) (s : ℕ) (h : ∃ j,s≤count A j) : count A (finish A s h)=s := by
  let n := finish A s h
  have above : s≤count A n := Nat.find_spec h
  by_cases zero : n=0
  · change count A n = s
    rw [zero,count_zero] at above ⊢; omega
  · have previous : ¬ s≤count A (n-1) := Nat.find_min h (by change n-1<n; omega)
    have step := count_next A (n-1)
    rw [show n-1+1=n by omega] at step
    change count A n=s; split at step <;> omega

theorem in_prefix {A : ℕ → Prop} {s : ℕ} (h : ∃ j,s≤count A j) {j : ℕ} :
    j<finish A s h ↔ count A j<s := by
  constructor
  · intro before; exact Nat.lt_of_not_ge (Nat.find_min h before)
  · intro fewer
    by_contra! prior
    exact (Nat.not_le_of_lt fewer) ((Nat.find_spec h).trans ((count_mono A) prior))

theorem endpoints {A B : ℕ → Prop} (subset : ∀ j, B j → A j) {s : ℕ}
    (hA : ∃ j, s≤count A j) (hB : ∃ j, s≤count B j) : finish A s hA ≤ finish B s hB := by
  apply Nat.find_min'
  exact (Nat.find_spec hB).trans (fewer subset _)

theorem reinflate {A B : ℕ → Prop} (subset : ∀ j, B j → A j) (s : ℕ)
    (hA : ∃ j, 2*s≤count A j) (hB : ∃ j, 2*s≤count B j)
    (loss : count B (finish A (2*s) hA) < s) :
    finish A (2*s) hA + s ≤ finish B (2*s) hB := by
  have mono := endpoints subset hA hB
  have cap := at_most_one_per_cell B mono
  rw [completed] at cap
  omega

theorem keep_selected {A B : ℕ → Prop} (shrink : ∀ j, B j → A j) {s : ℕ}
    (hA : ∃ j, s≤count A j) (hB : ∃ j, s≤count B j) {j : ℕ}
    (old : j<finish A s hA) : j<finish B s hB := old.trans_le (endpoints shrink hA hB)

/-- Among the selected positions every code index is unique. -/
theorem index_injective {A : ℕ → Prop} {n : ℕ} :
    Set.InjOn (count A) {j | j<n ∧ A j} := by
  intro j hj k hk eq
  rcases lt_trichotomy j k with lt | same | gt
  · exact ((increasing hj.2 lt).ne eq).elim
  · exact same
  · exact ((increasing hk.2 gt).ne eq.symm).elim

end CatalanHashing.Dynamic.PrimaryRanks

namespace CatalanHashing.Dynamic.PrimaryVersions
open PrimaryRanks DeletionLane
open scoped Classical

structure CellData (W : Type) where
  owner : ℕ
  index : ℕ
  word : W
deriving DecidableEq

structure Version (G : ℕ) (W : Type) where
  key : ℕ
  home : Fin G
  finish : ℕ
  oldMask : ℕ → Prop
  data : ℕ → W
  size : ℕ

abbrev Table (G : ℕ) (W : Type) := Fin G → Option (CellData W)

def Eligible {G : ℕ} {W : Type} (P : Table G W) (key : ℕ) (p : Fin G) : Prop :=
  ∀ s, P p=some s → key ≤ s.owner

/-- The cells of a copy still surviving are exactly its eligible cells before
the previous endpoint. Their indices refer to their ranks at the last placement,
even when intervening higher-priority writes have erased many of them. -/
structure Stored {G : ℕ} {W : Type} (P : Table G W) (v : Version G W) : Prop where
  bounded : v.finish≤G
  oldCount : count v.oldMask v.finish=v.size
  oldStart : ∀ d<v.finish, count v.oldMask d<v.size
  shrinking : ∀ d<G, Eligible P v.key (shift v.home d) → v.oldMask d
  belongs : ∀ p, (∃ s, P p=some s ∧ s.owner=v.key) ↔ cdist v.home p<v.finish ∧ Eligible P v.key p
  correct : ∀ p s, P p=some s → s.owner=v.key →
    s.index=count v.oldMask (cdist v.home p) ∧ s.word=v.data s.index

noncomputable def paint {G : ℕ} {W : Type} (P : Table G W) (v : Version G W) : Table G W :=
  fun p => if cdist v.home p<v.finish ∧ Eligible P v.key p then
    let i := count v.oldMask (cdist v.home p)
    some ⟨v.key,i,v.data i⟩ else P p

private theorem shrink {G : ℕ} {W : Type} (P : Table G W) (v : Version G W) (x : ℕ) (p : Fin G) :
    Eligible (paint P v) x p → Eligible P x p := by
  classical
  intro h s hs
  by_cases apply : cdist v.home p<v.finish ∧ Eligible P v.key p
  · have ord := h _ (show paint P v p = some ⟨v.key,_,_⟩ from if_pos apply)
    exact ord.trans (apply.2 s hs)
  · apply h s; simpa [paint,apply] using hs

theorem preserve {G : ℕ} {W : Type} (P : Table G W) (v other : Version G W)
    (distinct : other.key≠v.key) (h : Stored P other) : Stored (paint P v) other := by
  classical
  refine ⟨h.bounded,h.oldCount,h.oldStart,fun d hd he => h.shrinking d hd (shrink _ _ _ _ he),?_,?_⟩
  · intro p
    by_cases change : cdist v.home p<v.finish ∧ Eligible P v.key p
    · have eq : paint P v p=some ⟨v.key,_,_⟩ := if_pos change
      constructor
      · rintro ⟨s,hs,own⟩
        have e := Option.some.inj (hs.symm.trans eq)
        exact (distinct (own ▸ congrArg CellData.owner e)).elim
      · rintro ⟨within,eligible⟩
        have prior := (h.belongs p).2 ⟨within,shrink _ _ _ _ eligible⟩
        obtain ⟨s,hs,own⟩ := prior
        have le := change.2 s hs
        have ge := eligible _ eq
        change other.key ≤ v.key at ge
        exact (distinct (by omega)).elim
    · have no : paint P v p=P p := if_neg change
      simpa only [Eligible,no] using h.belongs p
  · intro p s hp own
    by_cases change : cdist v.home p<v.finish ∧ Eligible P v.key p
    · have eq : paint P v p=some ⟨v.key,_,_⟩ := if_pos change
      have e := Option.some.inj (hp.symm.trans eq)
      exact (distinct (own ▸ congrArg CellData.owner e)).elim
    · exact h.correct p s (by simpa [paint,change] using hp) own

theorem installed {G : ℕ} {W : Type} (P : Table G W) (v : Version G W) (within : v.finish≤G)
    (mask : ∀ d<G, v.oldMask d ↔ Eligible P v.key (shift v.home d))
    (counted : count v.oldMask v.finish=v.size) (minimal : ∀ d<v.finish,count v.oldMask d<v.size)
    (retire : ∀ p s, P p=some s → s.owner=v.key → cdist v.home p<v.finish) : Stored (paint P v) v := by
  classical
  refine ⟨within,counted,minimal,fun d hd h => (mask d hd).2 (shrink _ _ _ _ h),?_,?_⟩
  · intro p
    by_cases change : cdist v.home p<v.finish ∧ Eligible P v.key p
    · have eq : paint P v p=some ⟨v.key,_,_⟩ := if_pos change
      refine ⟨fun _ => ⟨change.1,?_⟩, fun _ => ⟨_,eq,rfl⟩⟩
      intro s hs
      have same := Option.some.inj (hs.symm.trans eq)
      exact le_of_eq (congrArg CellData.owner same).symm
    · constructor
      · rintro ⟨s,hs,own⟩
        have old : P p=some s := by simpa [paint,change] using hs
        have ok : Eligible P v.key p := by intro a ha; have e := Option.some.inj (ha.symm.trans old); simpa [e,own]
        exact (change ⟨retire p s old own,ok⟩).elim
      · rintro ⟨endp,able⟩
        exact (change ⟨endp,shrink _ _ _ _ able⟩).elim
  · intro p s hp own
    by_cases change : cdist v.home p<v.finish ∧ Eligible P v.key p
    · have e := Option.some.inj (hp.symm.trans (show paint P v p=some ⟨v.key,_,_⟩ from if_pos change))
      cases e; exact ⟨rfl,rfl⟩
    · have old : P p=some s := by simpa [paint,change] using hp
      have able : Eligible P v.key p := by intro a ha; have e := Option.some.inj (ha.symm.trans old); simpa [e,own]
      exact (change ⟨retire p s old own,able⟩).elim

/-- A new placement of the same padded copy covers every surviving symbol of
its old version, as the new mask is a subset of its historical mask. -/
theorem retire_old {G : ℕ} {W : Type} (P : Table G W) (old : Version G W) (h : Stored P old)
    (en : ℕ) (finite : en≤G) (counted : count (fun d => Eligible P old.key (shift old.home d)) en=old.size) :
    ∀ p s, P p=some s → s.owner=old.key → cdist old.home p<en := by
  classical
  intro p s hp own
  have prior := (h.belongs p).1 ⟨s,hp,own⟩
  by_contra! tooLate
  have before : en<old.finish := tooLate.trans_lt prior.1
  have inc : count (fun d => Eligible P old.key (shift old.home d)) en ≤ count old.oldMask en := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨inRange,ok⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨inRange,h.shrinking d ((Finset.mem_range.mp inRange).trans_le finite) ok⟩
  rw [counted] at inc
  exact (Nat.not_le_of_lt (h.oldStart en before)) inc

theorem index_lt {G : ℕ} {W : Type} {P : Table G W} {v : Version G W} (h : Stored P v)
    {p : Fin G} {s : CellData W} (atCell : P p=some s) (own : s.owner=v.key) : s.index<v.size := by
  have hp := ((h.belongs p).1 ⟨s,atCell,own⟩).1
  rw [(h.correct p s atCell own).1]
  exact h.oldStart _ hp

theorem index_unique {G : ℕ} {W : Type} {P : Table G W} {v : Version G W} (h : Stored P v)
    {p q : Fin G} {s t : CellData W} (one : P p=some s) (two : P q=some t)
    (own : s.owner=v.key) (own' : t.owner=v.key) (eq : s.index=t.index) : p=q := by
  have hp := (h.belongs p).1 ⟨s,one,own⟩
  have hq := (h.belongs q).1 ⟨t,two,own'⟩
  have mp := h.shrinking _ (distance_lt v.home p) (by simpa [shift_distance] using hp.2)
  have mq := h.shrinking _ (distance_lt v.home q) (by simpa [shift_distance] using hq.2)
  have ranks : count v.oldMask (cdist v.home p)=count v.oldMask (cdist v.home q) := by
    simpa only [(h.correct p s one own).1,(h.correct q t two own').1] using eq
  have dist : cdist v.home p=cdist v.home q :=
    (index_injective (A:=v.oldMask) (n:=v.finish)) ⟨hp.1,mp⟩ ⟨hq.1,mq⟩ ranks
  simpa only [shift_distance] using congrArg (shift v.home) dist

theorem occupancy {G : ℕ} {W : Type} {P : Table G W} {v : Version G W} (h : Stored P v) :
    (Finset.univ.filter (fun p => ∃ s, P p=some s ∧ s.owner=v.key)).card ≤ v.size := by
  classical
  let S := Finset.univ.filter (fun p => ∃ s, P p=some s ∧ s.owner=v.key)
  have value (p : S) : ∃ s, P p.val=some s ∧ s.owner=v.key := (Finset.mem_filter.mp p.property).2
  let f (p : S) : Fin v.size :=
    ⟨(value p).choose.index,index_lt h (value p).choose_spec.1 (value p).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    exact index_unique h (value p).choose_spec.1 (value q).choose_spec.1
      (value p).choose_spec.2 (value q).choose_spec.2 (congrArg Fin.val eq)
  change S.card ≤ v.size
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem prefix_occupied {G : ℕ} {W : Type} {P : Table G W} {v : Version G W} (h : Stored P v)
    {p : Fin G} {s : CellData W} (atCell : P p=some s) (own : s.owner=v.key) (e : Fin G)
    (close : cdist v.home e ≤ cdist v.home p) : ∃ b, P e=some b ∧ b.owner≤v.key := by
  have inside := close.trans_lt ((h.belongs p).1 ⟨s,atCell,own⟩).1
  by_cases able : Eligible P v.key e
  · obtain ⟨b,hb,eq⟩ := (h.belongs e).2 ⟨inside,able⟩
    exact ⟨b,hb,eq.le⟩
  · unfold Eligible at able
    push_neg at able
    obtain ⟨b,hb,lt⟩ := able
    exact ⟨b,hb,lt.le⟩

/-- A deficient read of the same copy forces the next endpoint to increase
by at least its half-code size. This refers to the actual surviving-cell mask. -/
theorem deficient_advance {G : ℕ} {W : Type} {P : Table G W} (v : Version G W) (h : Stored P v)
    (s en : ℕ) (dim : v.size=2*s) (finite : en≤G)
    (counted : count (fun d => Eligible P v.key (shift v.home d)) en=2*s)
    (deficit : count (fun d => Eligible P v.key (shift v.home d)) v.finish < s) : v.finish+s≤en := by
  let A := fun d => Eligible P v.key (shift v.home d)
  have c : count A en=2*s := counted
  have less : count A v.finish<s := deficit
  have le : v.finish≤en := by
    by_contra! below; have := count_mono A below.le; omega
  have growth := at_most_one_per_cell A le
  omega

end CatalanHashing.Dynamic.PrimaryVersions

namespace CatalanHashing.Dynamic.PhysicalPrimary
open BufferWords BufferPass BufferAction LowLoadAccess PrimaryPaint PrimaryRanks PrimaryVersions BufferImage
open scoped Classical

def rank (G cls id : ℕ) := cls*G+id

theorem rank_less {G id cls : ℕ} {h : Symbol} (left : h.owner<G) (right : id<G) :
    rank G h.cls h.owner < rank G cls id ↔ ahead h id cls := by
  unfold rank ahead
  rcases lt_trichotomy h.cls cls with lt | eq | gt
  · have bound := Nat.mul_le_mul_right G lt; rw [Nat.succ_mul] at bound; simp [lt]; omega
  · simp [eq]
  · have bound := Nat.mul_le_mul_right G gt; rw [Nat.succ_mul] at bound; simp [gt.not_ge,gt.ne',lt_asymm gt]; omega

theorem rank_unique {G c k i j : ℕ} (hi : i<G) (hj : j<G) : rank G c i=rank G k j ↔ c=k ∧ i=j := by
  have pos : 0<G := by omega
  constructor
  · intro eq
    have q := congrArg (fun x => x/G) eq
    simp only [rank,Nat.mul_comm _ G,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,Nat.add_zero] at q
    exact ⟨q,by unfold rank at eq; rw [q] at eq; omega⟩
  · rintro ⟨rfl,rfl⟩; rfl

def abstract {G w : ℕ} (s : Fields G w) : Table G (Word w) :=
  fun p => (s.primary p).map fun pair => ⟨rank G pair.1.cls pair.1.owner,pair.1.index,pair.2⟩

def ownersFit {G w : ℕ} (s : Fields G w) : Prop :=
  ∀ p h a, s.primary p=some (h,a) → h.owner<G

def avail {G w : ℕ} (s : Fields G w) (id cls : ℕ) (p : Fin G) : Bool :=
  !((s.primary p).any fun pair => decide (ahead pair.1 id cls))

theorem isEligible {G w : ℕ} (s : Fields G w) (id cls : ℕ) (p : Fin G) (within : ownersFit s) (right : id<G) :
    avail s id cls p=true ↔ Eligible (abstract s) (rank G cls id) p := by
  cases hp : s.primary p with
  | none => simp [avail,abstract,Eligible,hp]
  | some pair =>
    obtain ⟨h,a⟩ := pair
    simp [avail,abstract,Eligible,hp,←rank_less (within p h a hp) right]

theorem reader_block {G w : ℕ} (Q : ℕ) (s : Fields G w) (p : Fin G) (id cls : ℕ)
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    blocked Q id cls (BufferImage.row Q s p) = !avail s id cls p := by
  unfold blocked avail
  rw [read_header _ _ _ pos space small]
  cases hp : s.primary p with
  | none => simp [hdr,hp]
  | some pair => simp [hdr,hp]

def mask {G w : ℕ} (s : Fields G w) (t : Fin G) (id cls : ℕ) (j : ℕ) : Prop := avail s id cls (shift t j)=true

theorem taken_count {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) (id cls : ℕ) (d : ℕ) (hd : d≤G)
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    taken Q id cls (rows Q s t) d = count (mask s t id cls) d := by
  induction d with
  | zero => simp [taken,count]
  | succ d ih =>
    have lt : d<G := by omega
    have rem : (rows Q s t)[d]?=some (BufferImage.row Q s (shift t d)) := optrow _ _ _ lt
    have inc := List.take_succ_eq_append_getElem (l:=rows Q s t) (i:=d) (by rw [len]; omega)
    simp only [taken] at *
    rw [inc,List.countP_append,count_next,ih lt.le]
    rw [getrow Q s t lt,List.countP_cons]
    simp only [reader_block Q s (shift t d) id cls pos space small,List.countP_nil]
    cases bit : avail s id cls (shift t d) <;> simp [mask,bit]

noncomputable def install {G w : ℕ} (s : Fields G w) (t : Fin G) (id cls endp : ℕ) (words : List (Word w)) : Fields G w :=
  {s with primary := fun p =>
    let j := cdist t p
    if j<endp ∧ avail s id cls p then
      let i := count (mask s t id cls) j
      some (⟨id,cls,i⟩,words[i]?.getD 0)
    else s.primary p}

noncomputable def version {G w : ℕ} (s : Fields G w) (t : Fin G) (id cls endp : ℕ) (words : List (Word w)) : Version G (Word w) :=
  ⟨rank G cls id,t,endp,mask s t id cls,(fun i => words[i]?.getD 0),words.length⟩

theorem installed_model {G w : ℕ} (s : Fields G w) (t : Fin G) (id cls endp : ℕ) (words : List (Word w))
    (ids : ownersFit s) (right : id<G) :
    abstract (install s t id cls endp words) = PrimaryVersions.paint (abstract s) (version s t id cls endp words) := by
  funext p
  by_cases mark : cdist t p<endp ∧ avail s id cls p=true
  · have eq : cdist t p<endp ∧ Eligible (abstract s) (rank G cls id) p :=
      ⟨mark.1,(isEligible s id cls p ids right).1 mark.2⟩
    simp only [abstract,install,version,PrimaryVersions.paint,mark,eq,if_true,Option.map_some]
    rfl
  · have no : ¬(cdist t p<endp ∧ Eligible (abstract s) (rank G cls id) p) :=
      fun h => mark ⟨h.1,(isEligible s id cls p ids right).2 h.2⟩
    calc
      _ = abstract s p := by simp only [abstract,install,if_neg mark]
      _ = _ := (if_neg (show ¬ (cdist (version s t id cls endp words).home p < (version s t id cls endp words).finish ∧ Eligible (abstract s) (version s t id cls endp words).key p) from no)).symm

theorem rows_install {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) (id cls : ℕ) (words : List (Word w))
    (out : Rows w) (en : ℕ) (trace : Paint Q id cls 0 words (rows Q s t) out en)
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    out=rows Q (install s t id cls en words) t := by
  have size := (PrimaryPaint.lengths trace).2
  apply List.ext_getElem
  · simpa only [len] using size
  · intro d hd hd'
    have lt : d<G := by simpa only [len] using hd'
    have one := PrimaryPaint.cells trace d
    rw [List.getElem?_eq_getElem hd,optrow _ _ _ lt,Option.map_some,Option.some.injEq] at one
    rw [one,getrow _ _ _ lt,reader_block _ _ _ _ _ pos space small]
    rw [taken_count _ _ _ _ _ _ lt.le pos space small]
    simp only [Nat.zero_add]
    have dist := BufferExecution.distance_shift t d lt
    by_cases mark : d<en ∧ avail s id cls (shift t d)=true
    · have branch : d<en ∧ (!avail s id cls (shift t d))=false := by simpa using mark
      rw [if_pos branch]; unfold painted; rw [read_header _ _ _ pos space small]; funext l
      fin_cases l <;> simp [painted,BufferImage.row,hdr,install,dist,mark,Function.update,read_header,pos,space,small]
    · have branch : ¬(d<en ∧ (!avail s id cls (shift t d))=false) := by simpa using mark
      rw [if_neg branch]; funext l
      fin_cases l <;> simp [BufferImage.row,hdr,install,dist,mark]

theorem place_complete {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) (id cls : ℕ) (words : List (Word w))
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) (room : words.length ≤ count (mask s t id cls) G) :
    ∃ en ≤ G, Runs (place Q id cls G 0 0 words) (rows Q s t) (some en) (rows Q (install s t id cls en words) t) en ∧
      count (mask s t id cls) en=words.length ∧ ∀ d<en, count (mask s t id cls) d<words.length := by
  have available := taken_count Q s t id cls G le_rfl pos space small
  simp only [taken,List.take_of_length_le (show (rows Q s t).length ≤ G by rw [len])] at available
  obtain ⟨out,en,h⟩ := exists_paint Q id cls 0 words (rows Q s t) (available.symm ▸ room)
  have endp : en≤G := by simpa only [len] using (PrimaryPaint.lengths h).1
  have result := PrimaryPaint.execute h [] G endp
  rw [rows_install _ _ _ _ _ _ _ _ h pos space small] at result
  have counted := exact_count h
  refine ⟨en,endp,by simpa using result,?_,?_⟩
  · rw [←taken_count _ _ _ _ _ _ endp pos space small]; exact counted.1
  · intro d before; rw [←taken_count _ _ _ _ _ _ (before.le.trans endp) pos space small]; exact counted.2 d before

end CatalanHashing.Dynamic.PhysicalPrimary

namespace CatalanHashing.Dynamic.LowLoadReads
open LowLoadAccess BufferAction BufferPass BufferWords BackupLevels LowLoadTrace

def visible {w : ℕ} (Q id cls : ℕ) (r : R w) : Option (ℕ × Word w) :=
  (Headers.decode Q (r 1).1).symbol.bind fun h =>
    if h.owner=id ∧ h.cls=cls then some (h.index,(r 0).1) else none

def observed {w : ℕ} (Q id cls extent : ℕ) (rows : Rows w) :=
  (List.range extent).filterMap fun j => rows[j]?.bind (visible Q id cls)

def sample {w : ℕ} (Q id cls extent : ℕ) (rows : Rows w) (i : Fin (2*dim cls)) : Option (Word w) :=
  (observed Q id cls extent rows).lookup i.val

noncomputable def result {w : ℕ} (code : Codebook w) (Q id cls extent : ℕ) (rows : Rows w) : Option (List (Word w)) :=
  let cells := sample Q id cls extent rows
  if (Finset.univ.filter (fun j => (cells j).isSome)).card < dim cls then none
  else (code.decode (dim cls) cells).map List.ofFn

theorem recover {w : ℕ} (code : Codebook w) (Q id cls extent : ℕ) (rows : Rows w) (fits : extent≤rows.length) :
    Runs (recoverPrimary code Q id cls extent) rows (result code Q id cls extent rows) rows extent := by
  unfold recoverPrimary
  apply bind_ok (filter_reads (List.range extent) _ (fun j => rows[j]?.bind (visible Q id cls)) rows extent ?_)
  · dsimp only
    let o := sample Q id cls extent rows
    let less := (Finset.univ.filter (fun j => (o j).isSome)).card < dim cls
    let fallback := (code.decode (dim cls) o).map List.ofFn
    change Runs (if less then pure none else pure fallback) rows (if less then none else fallback) rows extent
    by_cases h : less <;> simp only [h,if_pos,if_neg] <;> exact pure_ok _ _ _
  · intro x hx
    have lt := List.mem_range.mp hx
    have ok := lt.trans_le fits
    apply bind_ok (read_ok rows ok lt)
    simp only [List.getElem?_eq_getElem ok,Option.bind_some]
    exact pure_ok _ _ _

/-- Every successful count-threshold decode is the complete correct padded word
array, at arbitrary starting positions and also in the presence of hash collisions. -/
theorem exact_decode {w : ℕ} (code : Codebook w) (Q id cls extent : ℕ) (rows : Rows w)
    (good : GoodCode code) (room : 2*dim cls≤2^w) (data : Fin (dim cls) → Word w)
    (sound : ∀ j<extent, ∀ r, rows[j]?=some r → ∀ i : Fin (2*dim cls), ∀ a,
      visible Q id cls r=some (i.val,a) → a=code.encode _ data i) :
    result code Q id cls extent rows = if (Finset.univ.filter (fun j => (sample Q id cls extent rows j).isSome)).card < dim cls
      then none else some (List.ofFn data) := by
  classical
  simp only [result]
  split
  next => rfl
  next enough =>
    have ok : ∀ j a, sample Q id cls extent rows j=some a → a=code.encode _ data j := by
      intro i a hi
      obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp hi
      have source : (i.val,a) ∈ observed Q id cls extent rows := by rw [eq]; simp
      obtain ⟨j,hj,hp⟩ := List.mem_filterMap.mp source
      obtain ⟨r,hr,hcell⟩ := Option.bind_eq_some_iff.mp hp
      exact sound j (List.mem_range.mp hj) r hr i a hcell
    have length := good _ room data _ ok (by omega)
    rw [length]; rfl

noncomputable def probeResult {w : ℕ} (Q G t id : ℕ) (rows : Rows w) (l : Level) : ℕ → ℕ → Probe
  | 0,_ => .full
  | n+1,d => match finishProbe id d (backCell Q rows (l.offset G t d 0)) with
    | some r => r
    | none => probeResult Q G t id rows l n (d+1)

theorem probe_run {w : ℕ} (Q G t id : ℕ) (rows : Rows w) (l : Level) (n d : ℕ)
    (room : 0 < G) (size : rows.length=G) :
    Runs (probe Q G t id l n d) rows (probeResult Q G t id rows l n d) rows G := by
  induction n generalizing d with
  | zero => exact pure_ok _ _ _
  | succ n ih =>
    have inside : l.offset G t d 0 < G := Nat.mod_lt _ room
    have fits : l.offset G t d 0 < rows.length := size ▸ inside
    unfold probe probeResult
    apply bind_ok (lane_ok rows fits inside 2)
    simp only [backCell,List.getElem?_eq_getElem fits,Option.bind_some]
    cases h : Chunk.decode Q (rows[l.offset G t d 0] 2) with
    | none => exact pure_ok _ _ _
    | some c =>
      by_cases own : c.owner=id
      · simpa [finishProbe,own] using (pure_ok (.found d c : Probe) rows G)
      · simpa [finishProbe,own] using ih (d+1)

noncomputable def locate {w : ℕ} (Q G K t id cls : ℕ) (rows : Rows w) : List Level → Option Location
  | [] => none
  | l::ls =>
    if l.cls=cls then
      match probeResult Q G t id rows l (l.chunks K) 0 with
      | .found d c => some (l,d,c)
      | _ => locate Q G K t id cls rows ls
    else locate Q G K t id cls rows ls

theorem find_run {w : ℕ} (Q G K t id cls : ℕ) (rows : Rows w) (ls : List Level) (room : 0 < G) (size : rows.length=G) :
    Runs (findCopy Q G K t id cls ls) rows (locate Q G K t id cls rows ls) rows G := by
  induction ls with
  | nil => exact pure_ok _ _ _
  | cons l ls ih =>
    unfold findCopy locate
    by_cases hc : l.cls=cls
    · simp only [if_pos hc]
      apply bind_ok (probe_run Q G t id rows l _ _ room size)
      cases v : probeResult Q G t id rows l (l.chunks K) 0 with
      | found => exact pure_ok _ _ _
      | free => exact ih
      | full => exact ih
    · simpa [hc] using ih

end CatalanHashing.Dynamic.LowLoadReads

namespace CatalanHashing.Dynamic.BackupAddresses
open BackupLevels

theorem stride_pos (l : Level) : 0<l.stride := by unfold Level.stride; positivity
theorem chunks_pos (l : Level) (K : ℕ) : 0<l.chunks K := by unfold Level.chunks; positivity

theorem within {l : Level} {j : ℕ} (ph : l.phase<l.stride) (small : j<l.width) :
    l.phase+j*l.stride<l.span := by
  have m := Nat.mul_le_mul_right l.stride small
  rw [Nat.succ_mul] at m; change _<l.width*l.stride; omega

theorem normal {l : Level} {K z j : ℕ} (fit : l.depth+l.cls+2≤K) (ph : l.phase<l.stride) (small : j<l.width) :
    memIndex l (2^K) z j = (z+1)%(l.chunks K)*l.span + (l.phase+j*l.stride) := by
  let n := l.chunks K
  have geom : n*l.span=2^K := geometry l K fit
  have decomp := Nat.mod_add_div (z+1) n
  have within := within ph small
  have hmod : (z+1)%n < n := Nat.mod_lt _ (chunks_pos ..)
  have ml := Nat.mul_le_mul_right l.span hmod
  rw [Nat.succ_mul] at ml
  have less : (z+1)%n*l.span + (l.phase+j*l.stride)<2^K := by omega
  have exp : (z+1)*l.span+l.phase+j*l.stride =
      ((z+1)%n*l.span+(l.phase+j*l.stride)) + (2^K)*((z+1)/n) := by
    rw [←geom]; linear_combination (norm := ring) congrArg (fun a => a*l.span) decomp.symm
  rw [memIndex,exp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]

theorem address_phase {l : Level} {K z j : ℕ} (fit : l.depth+l.cls+2≤K) (ph : l.phase<l.stride)
    (small : j<l.width) : memIndex l (2^K) z j % l.stride = l.phase := by
  rw [normal fit ph small]
  have rearr : (z+1)%l.chunks K*l.span+(l.phase+j*l.stride) =
      l.phase+(j+(z+1)%l.chunks K*l.width)*l.stride := by unfold Level.span; ring
  rw [rearr,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ph]

theorem address_pair {l : Level} {K z z' j j' : ℕ} (fit : l.depth+l.cls+2≤K)
    (ph : l.phase<l.stride) (small : j<l.width) (small' : j'<l.width) :
    memIndex l (2^K) z j = memIndex l (2^K) z' j' ↔ z%l.chunks K=z'%l.chunks K ∧ j=j' := by
  rw [normal fit ph small,normal fit ph small']
  let n := l.chunks K
  let a := l.phase+j*l.stride
  let b := l.phase+j'*l.stride
  have al : a<l.span := within ph small
  have bl : b<l.span := within ph small'
  have hp := span_pos l
  constructor
  · intro same
    change (z+1)%n*l.span+a=(z'+1)%n*l.span+b at same
    have parts := congrArg (fun x => x/l.span) same
    rw [Nat.mul_comm _ l.span,Nat.mul_comm ((z'+1)%n) l.span,Nat.mul_add_div hp,Nat.mul_add_div hp,Nat.div_eq_of_lt al,Nat.div_eq_of_lt bl,Nat.add_zero,Nat.add_zero] at parts
    simp only [Nat.add_zero] at parts
    have phase : a=b := by rw [parts] at same; exact Nat.add_left_cancel same
    have word : j=j' := by
      dsimp only [a,b] at phase
      exact Nat.eq_of_mul_eq_mul_right (stride_pos l) (Nat.add_left_cancel phase)
    have zn : z%n=z'%n := by
      have hz := congrArg (fun x => (x+(n-1))%n) parts
      have hn := chunks_pos l K
      simpa only [Nat.mod_add_mod, show z+1+(n-1)=z+n by dsimp [n]; omega,
        show z'+1+(n-1)=z'+n by dsimp [n]; omega, Nat.add_mod_right] using hz
    exact ⟨zn,word⟩
  · rintro ⟨eq,rfl⟩
    have e := congrArg (fun x => (x+1)%l.chunks K) eq
    simp only [Nat.mod_add_mod] at e
    rw [e]

end CatalanHashing.Dynamic.BackupAddresses

namespace CatalanHashing.Dynamic.BackupContents
open BackupLevels BackupAddresses BufferAction BufferWords LowLoadReads LowLoadAccess BufferPass

structure Item (w : ℕ) where
  owner : ℕ
  key : Key w
  value : Value w
deriving DecidableEq

def Item.words {w : ℕ} (a : Item w) := a.key.val++a.value
def Item.head {w : ℕ} (a : Item w) : Chunk := ⟨a.owner,a.key.val.length,a.value.length⟩

theorem words_length {w : ℕ} (a : Item w) : a.words.length=a.head.keyLength+a.head.valueLength := by simp [Item.words,Item.head]
theorem words_key {w : ℕ} (a : Item w) : a.words.take a.head.keyLength=a.key.val := by simp [Item.words,Item.head]
theorem words_value {w : ℕ} (a : Item w) : (a.words.drop a.head.keyLength).take a.head.valueLength=a.value := by simp [Item.words,Item.head]

theorem single_valued {w : ℕ} {α : Type} {m : M w α} {xs ys zs : Rows w} {a b : α} {u v : ℕ}
    (first : Runs m xs a ys u) (second : Runs m xs b zs v) : a=b ∧ ys=zs := by
  obtain ⟨i,_,h⟩ := first
  obtain ⟨j,_,h'⟩ := second
  rw [h] at h'
  cases h'; exact ⟨rfl,rfl⟩

theorem result_found {w : ℕ} (Q G t id : ℕ) (rows : Rows w) (l : Level) {n d off : ℕ} {c : Chunk}
    (hit : probeResult Q G t id rows l n d=Probe.found off c) :
    d≤off ∧ off<d+n ∧ backCell Q rows (l.offset G t off 0)=some c ∧ c.owner=id := by
  induction n generalizing d with
  | zero => contradiction
  | succ n ih =>
    cases hc : backCell Q rows (l.offset G t d 0) with
    | none => simp [probeResult,finishProbe,hc] at hit
    | some e =>
      by_cases own : e.owner=id
      · simp [probeResult,finishProbe,hc,own] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨le_rfl,by omega,hc,own⟩
      · have rest := ih (d:=d+1) (by simpa [probeResult,finishProbe,hc,own] using hit)
        exact ⟨by omega,by omega,rest.2.2⟩

theorem location_found {w : ℕ} (Q G K t id cls : ℕ) (rows : Rows w) (ls : List Level) {l : Level} {d : ℕ} {c : Chunk}
    (hit : locate Q G K t id cls rows ls=some (l,d,c)) :
    l∈ls ∧ l.cls=cls ∧ d<l.chunks K ∧ backCell Q rows (l.offset G t d 0)=some c ∧ c.owner=id := by
  induction ls with
  | nil => contradiction
  | cons m ls ih =>
    by_cases hc : m.cls=cls
    · cases h : probeResult Q G t id rows m (m.chunks K) 0 with
      | found off b =>
        simp [locate,hc,h] at hit
        obtain ⟨rfl,rfl,rfl⟩ := hit
        have real := result_found Q G t id rows m h
        exact ⟨by simp,hc,by simpa using real.2.1,real.2.2⟩
      | free off =>
        obtain ⟨mem,ok⟩ := ih (by simpa [locate,hc,h] using hit); exact ⟨List.mem_cons_of_mem _ mem,ok⟩
      | full =>
        obtain ⟨mem,ok⟩ := ih (by simpa [locate,hc,h] using hit); exact ⟨List.mem_cons_of_mem _ mem,ok⟩
    · obtain ⟨mem,ok⟩ := ih (by simpa [locate,hc] using hit); exact ⟨List.mem_cons_of_mem _ mem,ok⟩

theorem location_exists {w : ℕ} (Q G K t id cls : ℕ) (rows : Rows w) (ls : List Level) {l : Level}
    (mem : l∈ls) (cl : l.cls=cls) (inside : ∃ d c, probeResult Q G t id rows l (l.chunks K) 0=Probe.found d c) :
    (locate Q G K t id cls rows ls).isSome := by
  induction ls with
  | nil => contradiction
  | cons m ls ih =>
    by_cases equal : l=m
    · subst m; obtain ⟨d,c,h⟩ := inside; simp [locate,cl,h]
    · have later := ih ((List.mem_cons.mp mem).resolve_left equal)
      by_cases mc : m.cls=cls
      · cases h : probeResult Q G t id rows m (m.chunks K) 0 <;> simp_all [locate]
      · simpa [locate,mc] using later

/-- A ghost description of the populated chunks. The virtual index is a
residue modulo the number of chunks. It is deliberately independent of the
current occupancy counter in the level record. -/
abbrev Boxes (w : ℕ) := ℕ → ℕ → ℕ → Option (Item w)

structure ImageOK {w : ℕ} (Q G K t : ℕ) (rows : Rows w) (ls : List Level) (boxes : Boxes w) : Prop where
  positive : 0<G
  length : rows.length=G
  header : ∀ l ∈ ls, ∀ d, backCell Q rows (l.offset G t d 0) =
    (boxes l.cls l.level ((t/l.span+d)%l.chunks K)).map Item.head
  data : ∀ l ∈ ls, ∀ d a, boxes l.cls l.level ((t/l.span+d)%l.chunks K)=some a →
    ∀ j (hj : j<a.words.length), ∃ row, rows[l.offset G t d (j+1)]?=some row ∧ (row 2).1=a.words[j]

theorem read_location {w : ℕ} (Q G K t id cls : ℕ) (rows : Rows w) (ls : List Level) (boxes : Boxes w)
    (rep : ImageOK Q G K t rows ls boxes) (loc : Location) (hit : locate Q G K t id cls rows ls=some loc) :
    ∃ a : Item w, a.owner=id ∧ loc.1.cls=cls ∧ loc.2.2=a.head ∧
      boxes loc.1.cls loc.1.level ((t/loc.1.span+loc.2.1)%loc.1.chunks K)=some a ∧
      Runs (getCopy G t loc) rows a.words rows G := by
  obtain ⟨l,d,c⟩ := loc
  obtain ⟨member,cl,_,real,own⟩ := location_found Q G K t id cls rows ls hit
  rw [rep.header l member d] at real
  obtain ⟨a,atBox,same⟩ := Option.map_eq_some_iff.mp real
  subst c
  refine ⟨a,own,cl,rfl,atBox,?_⟩
  have bound (j : ℕ) : l.offset G t d (j+1) < min rows.length G := by
    rw [rep.length,min_self]; exact Nat.mod_lt _ rep.positive
  let word (j : ℕ) := a.words[j]?.getD 0
  have read := fetch_ok G t (l,d,a.head) rows G word (fun j _ => bound j) (by
    intro j hj
    have valid : j<a.words.length := by simpa [words_length] using hj
    obtain ⟨r,hr,eq⟩ := rep.data l member d a atBox j valid
    simp only [List.getElem?_eq_getElem (lt_min_iff.mp (bound j)).1,Option.some.injEq] at hr
    simp only [word,List.getElem?_eq_getElem valid,Option.getD_some]
    simpa only [←hr] using eq)
  have list : (List.range a.words.length).map word=a.words := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [word,h2]
  simpa only [←words_length,list] using read

end CatalanHashing.Dynamic.BackupContents

namespace CatalanHashing.Dynamic.PrimaryCopies
open PhysicalPrimary PrimaryVersions BufferAction BufferWords BufferImage BackupContents
open LowLoadTrace LowLoadReads LowLoadAccess BufferPass PrimaryRanks
open scoped Classical

def input {w : ℕ} (cls : ℕ) (xs : List (Word w)) (i : Fin (dim cls)) : Word w := xs[i.val]?.getD 0

def symbols {w : ℕ} (code : Codebook w) (cls : ℕ) (xs : List (Word w)) := List.ofFn (code.encode _ (input cls xs))

theorem padded {w : ℕ} (c : ℕ) (a : Item w) (fits : a.words.length ≤ dim c) :
    (List.ofFn (input c a.words)).take a.head.keyLength=a.key.val ∧
    (((List.ofFn (input c a.words)).drop a.head.keyLength).take a.head.valueLength)=a.value := by
  have pref : a.words <+: List.ofFn (input c a.words) := by
    apply List.prefix_iff_getElem.mpr
    refine ⟨by simpa using fits,?_⟩
    intro i hi; simp [input,hi]
  obtain ⟨extra,eq⟩ := pref
  rw [←eq]
  simp [Item.words,Item.head,List.append_assoc]

/-- Each permanent copy has its own last-placement mask. The latest payload
and the number of monitored physical groups survive deletion and resurrection. -/
def Certified {G w : ℕ} (code : Codebook w) (s : Fields G w) (v : Version G (Word w)) (t : Fin G)
    (id cls : ℕ) (words : List (Word w)) : Prop :=
  Stored (abstract s) v ∧ v.home=t ∧ v.key=rank G cls id ∧ v.size=2*dim cls ∧
    ∀ j, v.data j=(symbols code cls words)[j]?.getD 0

theorem primary_read {G w : ℕ} (Q : ℕ) (s : Fields G w) (p : Fin G) (id cls j : ℕ) (a : Word w)
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    visible Q id cls (row Q s p)=some (j,a) ↔ s.primary p=some (⟨id,cls,j⟩,a) := by
  unfold visible
  rw [read_header _ _ _ pos space small,row0]
  cases h : s.primary p with
  | none => simp [hdr,h]
  | some b =>
    obtain ⟨⟨o,c,x⟩,y⟩ := b
    simp [hdr,h]
    aesop

theorem decode_ok {G w : ℕ} (Q : ℕ) (code : Codebook w) (s : Fields G w) (v : Version G (Word w))
    (home start : Fin G) (id cls extent : ℕ) (words : List (Word w)) (within : extent≤G)
    (cert : Certified code s v home id cls words) (good : GoodCode code) (dimOK : 2*dim cls≤2^w)
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    result code Q id cls extent (rows Q s start) =
      if (Finset.univ.filter (fun j => (sample Q id cls extent (rows Q s start) j).isSome)).card < dim cls
        then none else some (List.ofFn (input cls words)) := by
  apply exact_decode _ _ _ _ _ _ good dimOK
  intro j hj r hr i a observed
  let p := shift start j
  rw [optrow Q s start (hj.trans_le within),Option.some.injEq] at hr
  subst r
  have cell := (primary_read Q s _ id cls i.val a pos space small).1 observed
  let tag : CellData (Word w) := ⟨rank G cls id,i.val,a⟩
  have live : abstract s p=some tag := by simp [abstract,p,cell,tag]
  have idx := cert.1.correct p tag live cert.2.2.1.symm
  calc
    a = v.data i.val := idx.2
    _ = (symbols code cls words)[i.val]?.getD 0 := cert.2.2.2.2 _
    _ = _ := by simp [symbols,i.isLt]

theorem build {G w : ℕ} (Q : ℕ) (code : Codebook w) (s : Fields G w) (home : Fin G) (id cls : ℕ)
    (words : List (Word w)) (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) (ids : ownersFit s)
    (idOK : id<G) (room : 2*dim cls ≤ count (mask s home id cls) G)
    (prior : (∀ p b, abstract s p=some b → b.owner≠rank G cls id) ∨
      ∃ oldWords v, Certified code s v home id cls oldWords) :
    ∃ en ≤ G, let s' := install s home id cls en (symbols code cls words)
      Runs (inflate code Q G id cls words) (rows Q s home) (some en) (rows Q s' home) en ∧
      Certified code s' (version s home id cls en (symbols code cls words)) home id cls words ∧
      (∀ v, Stored (abstract s) v → v.key≠rank G cls id → Stored (abstract s') v) := by
  let sy := symbols code cls words
  have sl : sy.length=2*dim cls := by simp [sy,symbols]
  obtain ⟨en,le,run,counted,minimal⟩ := place_complete Q s home id cls sy pos space small (sl ▸ room)
  let v := version s home id cls en sy
  have oldGone : ∀ p b, abstract s p=some b → b.owner=v.key → cdist v.home p<v.finish := by
    intro p b hb own
    rcases prior with fresh|⟨oldWords,old,cert⟩
    · exact (fresh p b hb own).elim
    · change cdist home p<en
      have cm : count (fun d => Eligible (abstract s) old.key (shift old.home d)) en=old.size := by
        rw [cert.2.1,cert.2.2.1,cert.2.2.2.1]
        have masks : (fun d => Eligible (abstract s) (rank G cls id) (shift home d))=mask s home id cls := by
          funext d; exact propext (isEligible s id cls _ ids idOK).symm
        rw [masks,counted,sl]
      simpa only [cert.2.1] using retire_old _ old cert.1 en le cm p b hb (own.trans cert.2.2.1.symm)
  have installed := PrimaryVersions.installed (abstract s) v le (fun d _ => isEligible s id cls _ ids idOK) counted minimal oldGone
  have mapped := installed_model s home id cls en sy ids idOK
  refine ⟨en,le,run,⟨mapped.symm ▸ installed,rfl,rfl,sl,fun _ => rfl⟩,?_⟩
  intro other h ne
  rw [mapped]; exact preserve _ _ _ ne h

end CatalanHashing.Dynamic.PrimaryCopies

namespace CatalanHashing.Dynamic.BackupFunding
open BackupLevels
open scoped BigOperators

/-- Half the number of chunks in the initial level. -/
def firstHalf (K : ℕ) (base : ℕ → ℕ) (i : ℕ) :=
  2^(K-(i+3)-depthAt K base i 0)

/-- Number of distinct copies in all preceding filled levels. -/
def preceding (K : ℕ) (base : ℕ → ℕ) (i L : ℕ) :=
  firstHalf K base i * (2^L-1)

noncomputable def virtualDensity (K : ℕ) (base : ℕ → ℕ) (i j : ℕ) : ℝ :=
  2^j/2^(depthAt K base i 0)

private theorem initial {K i : ℕ} (base : ℕ → ℕ) (size : i+3≤K) :
    2^K/(2:ℝ)^(depthAt K base i 0) = 8*2^i*(firstHalf K base i : ℝ) ∧
    2^K/(2:ℝ)^(depthAt K base i 0) ≤ 2^K/2^(base i)+8*2^i := by
  let d := depthAt K base i 0
  have dl : d ≤ K-(i+3) := by simp [d,depthAt]
  have natural : K = (i+3)+(K-(i+3)-d)+d := by omega
  have h : 2^K/(2:ℝ)^d = 8*2^i*(firstHalf K base i : ℝ) := by
    unfold firstHalf; push_cast
    conv_lhs => rw [natural,pow_add,pow_add,pow_add]
    dsimp only [d]; field_simp; ring
  refine ⟨h,?_⟩
  by_cases lt : base i ≤ K-(i+3)
  · simpa [depthAt,min_eq_left lt] using (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 8*2^i) :
        2^K/(2:ℝ)^(base i) ≤ _)
  · have equal : firstHalf K base i=1 := by simp [firstHalf,depthAt,min_eq_right (by omega : K-(i+3) ≤ base i)]
    rw [h,equal,Nat.cast_one,mul_one]; exact le_add_of_nonneg_left (by positivity)

private theorem geometric (L : ℕ) :
    (∑ j ∈ Finset.range (L+1), (2:ℝ)^j)=1+2*((2:ℝ)^L-1) := by
  induction L with
  | zero => norm_num
  | succ L ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

theorem class_charge {K i L n : ℕ} (base : ℕ → ℕ) (size : i+3≤K)
    (hasCopies : preceding K base i L<n) :
    2^K*(∑ j ∈ Finset.range (L+1), virtualDensity K base i j) ≤
      2^K/(2:ℝ)^(base i)+24*2^i*n := by
  have hp : 1≤n := by omega
  have f := firstHalf K base i
  have paidNat : firstHalf K base i*(2^L-1) ≤ n := hasCopies.le
  have one : 1≤2^L := Nat.succ_le_of_lt (by positivity)
  have paid : (firstHalf K base i:ℝ)*((2:ℝ)^L-1) ≤ n := by exact_mod_cast paidNat
  have h := initial base size
  simp only [virtualDensity,←Finset.sum_div,geometric]
  rw [show (2:ℝ)^K * ((1+2*(2^L-1))/2^(depthAt K base i 0)) =
      2^K/2^(depthAt K base i 0) + 2*(2^K/2^(depthAt K base i 0))*(2^L-1) by ring]
  have e : 2*(2^K/(2:ℝ)^(depthAt K base i 0))*(2^L-1) ≤ 16*2^i*n := by
    rw [h.1]; nlinarith [mul_le_mul_of_nonneg_left paid (by positivity : (0:ℝ) ≤ 16*2^i)]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 8*2^i)]

/-- Any set of completed levels, including a proposed newly opened level with
its first entry, occupies at most half the array. Initial rounding is charged to
the first copy of a class. Geometric growth is charged to the preceding copies. -/
theorem total_density (K : ℕ) (base : ℕ → ℕ)
    (reserve : ∀ I : Finset ℕ, ∑ i ∈ I,(1:ℝ)/2^(base i) ≤ 1/8)
    (classes : Finset ℕ) (latest count : ℕ → ℕ)
    (exist : ∀ i ∈ classes, preceding K base i (latest i) < count i)
    (mass : 64*(∑ i ∈ classes, count i * 2^i) ≤ 2^K) :
    (∑ i ∈ classes, ∑ j ∈ Finset.range (latest i+1), virtualDensity K base i j) ≤ 1/2 := by
  let G := (2:ℝ)^K
  have hG : 0<G := by dsimp [G]; positivity
  have m : 64*(∑ i ∈ classes, (count i:ℝ)*(2:ℝ)^i) ≤ G := by dsimp only [G]; exact_mod_cast mass
  have per (i : ℕ) (hi : i ∈ classes) : i+3≤K := by
    have cnt : 1≤count i := (Nat.zero_le _).trans_lt (exist i hi)
    have h := Finset.single_le_sum (f:=fun j => count j*2^j) (fun _ _ => Nat.zero_le _) hi
    have a : 2^i ≤ count i*2^i := by simpa using Nat.mul_le_mul_right (2^i) cnt
    have b : (2:ℕ)^(i+3) ≤ 2^K := by rw [pow_add]; norm_num; omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  have charges := Finset.sum_le_sum (fun i hi => class_charge base (per i hi) (exist i hi))
  change (∑ i ∈ classes,G*(∑ j ∈ Finset.range (latest i+1),virtualDensity K base i j)) ≤ _ at charges
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at charges
  have sum1 : ∑ i ∈ classes,G/2^(base i) = G*(∑ i ∈ classes,(1:ℝ)/2^(base i)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have sum2 : ∑ i ∈ classes,24*(2:ℝ)^i*count i = 24*(∑ i ∈ classes,(count i:ℝ)*(2:ℝ)^i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [sum1,sum2] at charges
  have cap := mul_le_mul_of_nonneg_left (reserve classes) hG.le
  nlinarith

end CatalanHashing.Dynamic.BackupFunding

namespace CatalanHashing.Dynamic.BackupBudget
open BackupLevels BackupFunding LowLoadTrace BufferWords BufferAction
open scoped BigOperators Classical

theorem width_room {N w : ℕ} (large : 64≤N) (hw : N^64 ≤ 2^w) :
    fieldRadix N ^ 11 ≤ 2^w := by
  have two : 2≤N := by omega
  have monotone (a b : ℕ) (h : a≤b) : N^a ≤ N^b := Nat.pow_le_pow_right (by omega) h
  have q : fieldRadix N ≤ N^5 := by
    have lower := monotone 1 4 (by decide)
    simp only [pow_one] at lower
    unfold fieldRadix
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (N^4) large]
  calc
    _ ≤ (N^5)^11 := Nat.pow_le_pow_left q 11
    _ = N^55 := by rw [←pow_mul]
    _ ≤ N^64 := monotone 55 64 (by decide)
    _ ≤ _ := hw

theorem window_trace {w : ℕ} (T : ℕ) (σ : List (Op w)) :
    ∃ hist : ℕ → List (Op w), hist 0=[] ∧
      (∀ i (hi : i<σ.length), hist (i+1) =
        if rebuildEpoch T σ i=rebuildEpoch T σ (i+1) then hist i++[σ[i]] else []) ∧
      ∀ i≤σ.length, ((hist i).map Op.rebuildWords).sum ≤ rebuildPrefix σ i % T := by
  let hist : ℕ → List (Op w) := Nat.rec [] (fun i xs => match σ[i]? with
    | none => xs | some op => if rebuildEpoch T σ i=rebuildEpoch T σ (i+1) then xs++[op] else [])
  have next (i : ℕ) (hi : i<σ.length) : hist (i+1) =
      if rebuildEpoch T σ i=rebuildEpoch T σ (i+1) then hist i++[σ[i]] else [] := by
    simp [hist,List.getElem?_eq_getElem hi]
  refine ⟨hist,rfl,next,?_⟩
  intro i le
  induction i with
  | zero => simp [hist,rebuildPrefix]
  | succ i ih =>
    have hi : i<σ.length := by omega
    rw [next i hi]; split
    next h =>
      have add : rebuildPrefix σ (i+1) = rebuildPrefix σ i+σ[i].rebuildWords := by
        simp [rebuildPrefix,Finset.sum_range_succ,List.getElem?_eq_getElem hi]
      have quo := Nat.mod_add_div (rebuildPrefix σ i) T
      have nquo := Nat.mod_add_div (rebuildPrefix σ (i+1)) T
      unfold rebuildEpoch at h
      rw [←h] at nquo
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      have prior := ih hi.le
      omega
    next => simp

theorem depth0_le (K : ℕ) (base : ℕ → ℕ) (i : ℕ) :
    depthAt K base i 0 ≤ K-(i+3) := by simp [depthAt]

theorem half_capacity {K i j : ℕ} (base : ℕ → ℕ) (size : i+3≤K) (live : j ≤ depthAt K base i 0)
    (l : Level) (hc : l.cls=i) (hd : l.depth=depthAt K base i j) :
    l.chunks K / 2 = firstHalf K base i * 2^j := by
  have le := depth0_le K base i
  have e : l.depth=depthAt K base i 0-j := by simp [hd,depthAt]
  have exp : K-l.depth-(l.cls+2)=(K-(i+3)-depthAt K base i 0+j)+1 := by omega
  rw [Level.chunks,exp,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),pow_add]
  rfl

theorem virtual_real {K i j : ℕ} (base : ℕ → ℕ) (live : j ≤ depthAt K base i 0) :
    (1/2:ℝ)^(depthAt K base i j) = virtualDensity K base i j := by
  have sum : depthAt K base i j+j = depthAt K base i 0 := by simp [depthAt] at *; omega
  unfold virtualDensity
  rw [one_div_pow,←sum,pow_add]
  field_simp

theorem eligible_level {K i j n : ℕ} (base : ℕ → ℕ) (size : i+3≤K)
    (paid : preceding K base i j<n) (small : 64*(n*2^i) ≤ 2^K) :
    j ≤ depthAt K base i 0 := by
  by_contra! tooBig
  have exp : K-(i+3)-depthAt K base i 0 + depthAt K base i 0 + (i+3)=K := by
    have := depth0_le K base i; omega
  have total : firstHalf K base i * 2^(depthAt K base i 0) * (8*2^i) = 2^K := by
    unfold firstHalf
    rw [show 8*2^i=2^(i+3) by rw [pow_add]; ring,←pow_add,←pow_add,exp]
  have p : 2^(depthAt K base i 0) ≤ 2^j-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) tooBig
    rw [pow_succ] at h
    have pos : 0<2^(depthAt K base i 0) := by positivity
    omega
  have used := Nat.mul_le_mul_left (firstHalf K base i) p
  change firstHalf K base i*(2^j-1)<n at paid
  have below := Nat.mul_lt_mul_of_pos_right (used.trans_lt paid) (show 0<8*2^i by positivity)
  rw [total] at below; nlinarith

theorem level_slots {K N w : ℕ} (fits : 2^K≤N) (width : N^64≤2^w) (large : 64≤N)
    (levels : List Level) (nodup : (levels.map (fun l => (l.cls,l.level))).Nodup)
    (bounds : ∀ l ∈ levels, l.cls≤K ∧ l.level≤K) :
    (serialize (w:=w) levels).length ≤ globalAllowance N 8 := by
  let domain := (Finset.range (K+1)) ×ˢ (Finset.range (K+1))
  have sub : (levels.map (fun l => (l.cls,l.level))).toFinset ⊆ domain := by
    intro x hx
    obtain ⟨l,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have ⟨c,j⟩ := bounds l mem
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  have card := Finset.card_le_card sub
  simp only [List.toFinset_card_of_nodup nodup,List.length_map,domain,Finset.card_product,Finset.card_range] at card
  have kk : K ≤ Nat.clog 2 N := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (fits.trans (Nat.le_pow_clog (by decide : 1<2) N))
  rw [serialize_length,globalAllowance,pow_two]
  have b := Nat.mul_le_mul (Nat.succ_le_succ kk) (Nat.succ_le_succ kk)
  simp only [Nat.succ_eq_add_one] at b
  omega

end CatalanHashing.Dynamic.BackupBudget

namespace CatalanHashing.Dynamic.ClassPlan
open BackupLevels BackupBudget BackupFunding
open scoped BigOperators Classical

def nextNo (ls : List Level) := (ls.head?.map (fun l => l.level+1)).getD 0

def newLevel (K : ℕ) (base : ℕ → ℕ) (c phase : ℕ) (ls : List Level) : Level :=
  ⟨c,nextNo ls,depthAt K base c (nextNo ls),phase,1⟩

def bump (l : Level) : Level := {l with used:=l.used+1}

structure Shape (K : ℕ) (base : ℕ → ℕ) (c n : ℕ) (ls : List Level) : Prop where
  indices : ls.map Level.level = (List.range ls.length).reverse
  fields : ∀ l∈ls, l.cls=c ∧ l.depth=depthAt K base c l.level ∧ l.level≤depthAt K base c 0 ∧ 1≤l.used ∧ l.used≤l.chunks K/2
  account : match ls with
    | [] => n=0
    | l::_ => n=preceding K base c l.level+l.used

theorem empty (K : ℕ) (base : ℕ→ℕ) (c : ℕ) : Shape K base c 0 [] := ⟨rfl,by simp,rfl⟩

theorem newest {K c n : ℕ} {base : ℕ → ℕ} {l : Level} {ls : List Level} (h : Shape K base c n (l::ls)) :
    l.level=ls.length := by
  have := h.indices
  simp only [List.length_cons,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.map_cons,List.cons.injEq] at this
  exact this.1

theorem next_no {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls) :
    nextNo ls=ls.length := by
  cases ls with
  | nil => rfl
  | cons l ls => simpa [nextNo] using congrArg Nat.succ (newest h)

theorem indices_nodup {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls) :
    (ls.map Level.level).Nodup := by rw [h.indices]; simpa using (List.nodup_range (n:=ls.length))

theorem bump_head {K c n : ℕ} {base : ℕ → ℕ} {l : Level} {ls : List Level} (h : Shape K base c n (l::ls))
    (space : l.used<l.chunks K/2) : Shape K base c (n+1) (bump l::ls) := by
  refine ⟨h.indices,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · have ⟨cls,dep,idx,_,_⟩ := h.fields l (by simp)
      exact ⟨cls,dep,idx,Nat.succ_pos _,space⟩
    · exact h.fields _ (List.mem_cons_of_mem _ mem)
  · have eq := h.account
    change n=preceding K base c l.level+l.used at eq
    change n+1=preceding K base c l.level+(l.used+1); omega

theorem prev_succ (K : ℕ) (base : ℕ → ℕ) (c i : ℕ) :
    preceding K base c (i+1) = preceding K base c i + firstHalf K base c*2^i := by
  unfold preceding
  rw [pow_succ,←Nat.mul_add]
  congr 1
  have pp : 0<2^i := by positivity
  omega

theorem birth_paid {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls)
    (fit : c+3≤K) (filled : ∀ l, ls.head?=some l → l.chunks K/2 ≤ l.used) :
    preceding K base c (nextNo ls)=n := by
  cases ls with
  | nil => simpa [nextNo,preceding] using h.account.symm
  | cons l ls =>
    have ⟨hc,hd,hj,_,used⟩ := h.fields l (by simp)
    have eq : n=preceding K base c l.level+l.used := h.account
    change preceding K base c (l.level+1)=n
    rw [prev_succ,←half_capacity base fit hj l hc hd,←Nat.le_antisymm used (filled l rfl),eq]

theorem birth {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls)
    (fit : c+3≤K) (filled : ∀ l, ls.head?=some l → l.chunks K/2 ≤ l.used)
    (mass : 64*((n+1)*2^c) ≤ 2^K) (phase : ℕ) :
    Shape K base c (n+1) (newLevel K base c phase ls :: ls) := by
  have paid := birth_paid h fit filled
  have live := eligible_level base fit (paid.trans_lt (Nat.lt_succ_self n)) mass
  let new := newLevel K base c phase ls
  have room := half_capacity base fit live new rfl rfl
  refine ⟨?_,?_,?_⟩
  · simp only [List.map_cons,List.length_cons,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rw [h.indices]; exact congrArg (fun j => j::_) (next_no h)
  · intro l mem
    rcases List.mem_cons.mp mem with rfl|old
    · refine ⟨rfl,rfl,live,le_rfl,?_⟩
      change 1≤new.chunks K/2
      rw [room]; apply Nat.succ_le_of_lt; unfold firstHalf; positivity
    · exact h.fields l old
  · change n+1=preceding K base c (nextNo ls)+1; rw [paid]

theorem sum_densities {K c n : ℕ} {base : ℕ→ℕ} {ls : List Level} (h : Shape K base c n ls) :
    (ls.map (fun l => (1/2:ℝ)^l.depth)).sum = ∑ j ∈ Finset.range ls.length, virtualDensity K base c j := by
  have same : ls.map (fun l => (1/2:ℝ)^l.depth) = (ls.map Level.level).map (virtualDensity K base c) := by
    rw [List.map_map]; apply List.map_congr_left; intro l hl
    obtain ⟨_,hd,active,_,_⟩ := h.fields l hl
    rw [hd]; exact virtual_real base active
  rw [same,h.indices,List.map_reverse,List.sum_reverse]
  generalize ls.length = n
  induction n with
  | zero => simp
  | succ i ih => simp [List.range_succ,Finset.sum_range_succ,ih]

end CatalanHashing.Dynamic.ClassPlan

namespace CatalanHashing.Dynamic.AllocationPlan
open BackupLevels BackupBudget BackupFunding ClassPlan
open scoped Classical BigOperators

def project (i : ℕ) (ls : List Level) := ls.filter (fun l => l.cls==i)
def classes (ls : List Level) := (ls.map Level.cls).toFinset

def mass (n : ℕ→ℕ) (ls : List Level) := ∑ i ∈ classes ls,n i*2^i

def ShapeAll (K : ℕ) (base n : ℕ→ℕ) (ls : List Level) : Prop :=
  ∀ i, Shape K base i (n i) (project i ls)

private theorem regroup {α : Type} [AddCommMonoid α] (ls : List Level) (I : Finset ℕ) (f : Level → α)
    (inc : ∀ l∈ls,l.cls∈I) : (ls.map f).sum = ∑ i ∈ I, ((project i ls).map f).sum := by
  induction ls with
  | nil => simp [project]
  | cons l ls ih =>
    have h := ih (fun z hz => inc z (by simp [hz]))
    have hc := inc l (by simp)
    have split (i : ℕ) : ((project i (l::ls)).map f).sum =
      (if i=l.cls then f l else 0) + ((project i ls).map f).sum := by
      by_cases eq : i=l.cls <;> simp [project,eq,Ne.symm]
    simp only [List.map_cons,List.sum_cons,split,Finset.sum_add_distrib,h,Finset.sum_ite_eq',hc,if_true]

theorem density {K : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    (allow : ∀ I : Finset ℕ, ∑ i ∈ I, (1:ℝ)/2^(base i) ≤ 1/8) (small : 64*mass n ls ≤ 2^K) :
    (ls.map (fun l => (1/2:ℝ)^l.depth)).sum ≤ 1/2 := by
  let I := classes ls
  let latest (c : ℕ) := (project c ls).length-1
  have nonempty (c : ℕ) (hc : c∈I) : (project c ls) ≠ [] := by
    obtain ⟨l,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    intro hz
    have inProj : l∈project c ls := List.mem_filter.mpr ⟨mem,by simp [eq]⟩
    simpa [hz] using inProj
  have pay (c : ℕ) (hc : c∈I) : preceding K base c (latest c) < n c := by
    have h := shape c
    cases eq : project c ls with
    | nil => exact (nonempty c hc eq).elim
    | cons l xs =>
      rw [eq] at h
      have k : latest c=l.level := by simp [latest,eq,newest h]
      have p : n c=preceding K base c l.level+l.used := h.account
      have u := (h.fields l (by simp)).2.2.2.1
      rw [k]; omega
  have est := total_density K base allow I latest n pay small
  rw [regroup ls I _ (fun l h => List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,h,rfl⟩))]
  apply le_trans _ est
  apply Finset.sum_le_sum
  intro i hi
  rw [sum_densities (shape i)]
  have len := List.length_pos_iff.mpr (nonempty i hi)
  have hlen : latest i+1=(project i ls).length := by dsimp only [latest]; omega
  rw [hlen]

theorem find_eq_head (c : ℕ) (ls : List Level) :
    ls.find? (fun l => decide (l.cls=c))=(project c ls).head? := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases eq : l.cls=c <;> simp [project,eq,ih]

def incLevels (c : ℕ) (l : Level) (ls : List Level) :=
  ls.map (fun z => if z.cls=c ∧ z.level=l.level then bump l else z)

private theorem inc_filter (c i : ℕ) (l : Level) (ls : List Level) (hl : l.cls=c) :
    project i (incLevels c l ls) =
      (project i ls).map (fun z => if z.cls=c ∧ z.level=l.level then bump l else z) := by
  unfold project incLevels
  rw [List.filter_map]
  congr 2
  funext a
  by_cases same : a.cls=c ∧ a.level=l.level
  · simp [Function.comp_def,same,bump,hl,same.1]
  · simp [Function.comp_def,same]

private theorem map_identity {α : Type} (l : List α) (f : α→α) (h : ∀ a∈l,f a=a) : l.map f=l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,h x (by simp),ih (fun a ha => h a (by simp [ha]))]

theorem inc_other {c i : ℕ} (ne : i≠c) (l : Level) (ls : List Level) (hl : l.cls=c) :
    project i (incLevels c l ls)=project i ls := by
  rw [inc_filter _ _ _ _ hl]
  apply map_identity
  intro a ha
  have cls : a.cls=i := by simpa [project] using (List.mem_filter.mp ha).2
  simp [cls,ne]

theorem inc_match {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    {l : Level} {tail : List Level} (eq : project c ls=l::tail) :
    project c (incLevels c l ls)=bump l::tail := by
  have sh := shape c
  rw [eq] at sh
  have hc := (sh.fields l (by simp)).1
  have nodup := List.nodup_cons.mp (indices_nodup sh)
  rw [inc_filter _ _ _ _ hc,eq,List.map_cons,if_pos ⟨hc,rfl⟩]
  congr 1
  apply map_identity
  intro a ha
  have ne : a.level≠l.level := fun same => nodup.1 (List.mem_map.mpr ⟨a,ha,same⟩)
  simp [ne]

def increment (n : ℕ → ℕ) (c : ℕ) : ℕ → ℕ := Function.update n c (n c+1)

theorem bump_shapes {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    {l : Level} {tail : List Level} (eq : project c ls=l::tail) (space : l.used<l.chunks K/2) :
    ShapeAll K base (increment n c) (incLevels c l ls) := by
  intro i
  have sh := shape c; rw [eq] at sh
  by_cases same : i=c
  · subst i; rw [inc_match shape eq]; simpa [increment] using bump_head sh space
  · rw [inc_other same l ls (sh.fields l (by simp)).1]
    simpa [increment,same] using shape i

theorem birth_shapes {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    (fit : c+3≤K) (full : ∀ l, (project c ls).head?=some l → l.chunks K/2≤l.used)
    (small : 64*((n c+1)*2^c) ≤ 2^K) (phase : ℕ) :
    ShapeAll K base (increment n c) (newLevel K base c phase (project c ls)::ls) := by
  intro i
  by_cases eq : i=c
  · subst i
    have h := birth (shape c) fit full small phase
    simpa [project,newLevel,increment] using h
  · simpa [project,newLevel,increment,Ne.symm eq,eq] using shape i

end CatalanHashing.Dynamic.AllocationPlan

namespace CatalanHashing.Dynamic.CopyPool
open BufferImage BufferAction PrimaryCopies PhysicalPrimary PrimaryVersions PrimaryRanks
open scoped BigOperators Classical

abbrev Name (w : ℕ) := Key w × ℕ
def mass {w : ℕ} (S : Finset (Name w)) := ∑ x ∈ S,2^x.2
def count {w : ℕ} (S : Finset (Name w)) (c : ℕ) := (S.filter (fun x => x.2=c)).card
def keys {w : ℕ} (S : Finset (Name w)) := S.image Prod.fst

theorem paid_by_class {w : ℕ} (S : Finset (Name w)) (I : Finset ℕ) :
    ∑ c ∈ I,count S c*2^c  ≤  mass S := by
  classical
  have per (c : ℕ) : count S c*2^c = ∑ x ∈ S, if x.2=c then 2^x.2 else 0 := by
    rw [←Finset.sum_filter]; unfold count
    calc
      _ = ∑ _x ∈ S.filter (fun x => x.2=c), 2^c := by simp
      _ = _ := Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  simp only [per]; rw [Finset.sum_comm]; unfold mass
  apply Finset.sum_le_sum; intro x _
  rw [Finset.sum_ite_eq]; split <;> simp

theorem fresh_counts {w : ℕ} (S : Finset (Name w)) (k : Key w) (c : ℕ) (new : (k,c)∉S) :
    count (insert (k,c) S)=AllocationPlan.increment (count S) c := by
  funext i
  by_cases eq : i=c
  · subst i; simp [count,Finset.filter_insert,new,AllocationPlan.increment]
  · simp [count,Finset.filter_insert,eq,Ne.symm eq,AllocationPlan.increment]

theorem card_le {w : ℕ} (S : Finset (Name w)) : S.card  ≤  mass S := by
  calc
    S.card = ∑ _x ∈ S, 1 := by simp
    _  ≤  _ := Finset.sum_le_sum (fun x _ => Nat.succ_le_of_lt (by positivity))

theorem key_card {w : ℕ} (S : Finset (Name w)) : (keys S).card ≤ mass S :=
  Finset.card_image_le.trans (card_le S)

theorem insert_paid {w : ℕ} (S : Finset (Name w)) (k : Key w) (v : Value w) :
    mass (insert (k,Nat.log 2 (itemLength k v)) S)  ≤  mass S+itemLength k v := by
  have hp : 0 < itemLength k v := by
    have := List.length_pos_iff.mpr k.property; unfold itemLength; omega
  by_cases member : (k,Nat.log 2 (itemLength k v)) ∈ S
  · rw [Finset.insert_eq_of_mem member]; omega
  · unfold mass; rw [Finset.sum_insert member]; dsimp only
    change 2^Nat.log 2 (itemLength k v)+mass S ≤ mass S+itemLength k v
    rw [Nat.add_comm _ (mass S)]; exact Nat.add_le_add_left (Nat.pow_log_le_self 2 hp.ne') _

theorem physical_load {G w : ℕ} (s : Fields G w) (S : Finset (Name w)) (slot : Name w → ℕ)
    (every : ∀ p b, abstract s p=some b → ∃ x ∈ S,b.owner=rank G x.2 (slot x))
    (copies : ∀ x∈S, ∃ v : Version G (Word w), Stored (abstract s) v ∧ v.key=rank G x.2 (slot x) ∧ v.size=2*dim x.2) :
    (Finset.univ.filter (fun p => (abstract s p).isSome)).card  ≤  4*mass S := by
  classical
  let atKey (x : Name w) := Finset.univ.filter (fun p => ∃ b, abstract s p=some b ∧ b.owner=rank G x.2 (slot x))
  have subset : Finset.univ.filter (fun p => (abstract s p).isSome) ⊆ S.biUnion atKey := by
    intro p hp
    obtain ⟨b,atp⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2
    obtain ⟨x,hx,own⟩ := every p b atp
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,atp,own⟩⟩
  have per (x : Name w) (hx : x∈S) : (atKey x).card  ≤  4*2^x.2 := by
    obtain ⟨v,h,k,m⟩ := copies x hx
    have bound := occupancy h
    rw [k,m] at bound
    change (atKey x).card ≤ 2*dim x.2 at bound
    exact bound.trans_eq (by unfold dim; rw [pow_succ]; ring)
  calc
    _  ≤  _ := Finset.card_le_card subset
    _  ≤  ∑ x ∈ S,(atKey x).card := Finset.card_biUnion_le
    _  ≤  ∑ x ∈ S,4*2^x.2 := Finset.sum_le_sum per
    _ = _ := (Finset.mul_sum ..).symm

theorem availability {G w : ℕ} (s : Fields G w) (t : Fin G) (id cls : ℕ) :
    G  ≤  PrimaryRanks.count (mask s t id cls) G + (Finset.univ.filter (fun p => (abstract s p).isSome)).card := by
  classical
  let A := mask s t id cls
  let L := (Finset.range G).filter (fun j => ¬A j)
  let R := Finset.univ.filter (fun p => (abstract s p).isSome)
  have occupied (j : L) : shift t j.val ∈ R := by
    have able := (Finset.mem_filter.mp j.property).2
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    cases hp : s.primary (shift t j.val) with
    | none => exact (able (by simp [A,mask,avail,hp])).elim
    | some a => simp [abstract,hp]
  let send (j : L) : R := ⟨shift t j.val,occupied j⟩
  have inj : Function.Injective send := by
    intro a b eq; apply Subtype.ext
    exact (shifted_eq t (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp b.property).1)).1 (congrArg Subtype.val eq)
  have le : L.card ≤ R.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective send inj
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.range G) A
  change G  ≤  PrimaryRanks.count A G+R.card
  change ((Finset.range G).filter A).card + L.card = _ at total
  simp only [Finset.card_range] at total
  unfold PrimaryRanks.count; omega

end CatalanHashing.Dynamic.CopyPool

namespace CatalanHashing.Dynamic.BuddyPartition

/-- The physical cell n belongs to the indicated residue class. -/
def hit (n : ℕ) (b : Subarray) : Bool := n % 2^b.1 == b.2

private theorem reduction (n d e : ℕ) (le : d≤e) : n % 2^e % 2^d = n%2^d :=
  Nat.mod_mod_of_dvd n (pow_dvd_pow 2 le)

private theorem split_count (n a d : ℕ) :
    ((hit n (d+1,a%2^(d+1))).toNat + (hit n (d+1,siblingOffset d (a%2^(d+1)))).toNat)
     = (hit n (d,a%2^d)).toNat := by
  let p := 2^d
  let x := n % (p*2)
  let y := a % (p*2)
  have hp : 0<p := by dsimp [p]; positivity
  have hx : x<p*2 := Nat.mod_lt _ (by positivity)
  have hy : y<p*2 := Nat.mod_lt _ (by positivity)
  have hm1 : n%p=x%p := (reduction n d (d+1) (by omega)).symm
  have hm2 : a%p=y%p := (reduction a d (d+1) (by omega)).symm
  change (x==y).toNat + (x==(if y<p then y+p else y-p)).toNat = (n%p==a%p).toNat
  rw [hm1,hm2]
  have residue (z : ℕ) (hz : z<p*2) : z%p=if z<p then z else z-p := by
    split
    next lo => exact Nat.mod_eq_of_lt lo
    next hi => rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : z-p<p)]
  rw [residue x hx,residue y hy]
  have bit (a b : ℕ) : (a==b).toNat = if a=b then 1 else 0 := by by_cases h : a=b <;> simp [h]
  simp only [bit]
  split_ifs <;> omega

private theorem remnants_succ (d r a : ℕ) :
    remainderSubarrays d (d+r+1) a = remainderSubarrays d (d+r) a ++
      [(d+r+1,siblingOffset (d+r) (a%2^(d+r+1)))] := by
  simp [remainderSubarrays,show d+r+1-d=r+1 by omega,List.range_succ]

theorem replace_count (n d r a : ℕ) :
    (hit n (d+r,a%2^(d+r))).toNat + (remainderSubarrays d (d+r) a).countP (hit n) =
      (hit n (d,a%2^d)).toNat := by
  induction r with
  | zero => simp [remainderSubarrays]
  | succ r ih =>
    have s := split_count n a (d+r)
    rw [Nat.add_succ,remnants_succ,List.countP_append]
    have aux (b : Subarray) : [b].countP (hit n) = (hit n b).toNat := by cases hb : hit n b <;> simp [hb]
    rw [aux]
    simp only [Nat.succ_eq_add_one] at *
    omega

def multiplicity (s : BuddyState) (n : ℕ) := s.free.countP (hit n) + s.allocated.countP (hit n)

theorem conserve {K k : ℕ} {s s' : BuddyState} (step : AllocStep K s k s') (n : ℕ) :
    multiplicity s' n = multiplicity s n := by
  rcases step with ⟨_,q,hq,le,_,a,ha,inside,rfl⟩
  have eq := replace_count n q.1 (k-q.1) a
  rw [Nat.add_sub_of_le le,Nat.mod_eq_of_lt ha,inside.2] at eq
  obtain ⟨j,ph⟩ := q
  have perm := List.perm_cons_erase hq
  have counted := perm.countP_eq (p:=hit n)
  have cons (b : Subarray) (bs : List Subarray) : (b::bs).countP (hit n) = (hit n b).toNat + bs.countP (hit n) := by
    cases hb : hit n b <;> simp [hb,Nat.add_comm]
  rw [cons] at counted
  simp only [multiplicity,List.countP_append,cons]
  dsimp only at eq
  omega

theorem partition {K : ℕ} {s : BuddyState} (reach : BuddyReachable K s) (n : ℕ) :
    multiplicity s n=1 := by
  induction reach with
  | refl => simp [multiplicity,BuddyState.init,hit,Nat.mod_one]
  | tail h a ih => obtain ⟨k,step⟩ := a; exact (conserve step n).trans ih

end CatalanHashing.Dynamic.BuddyPartition

namespace CatalanHashing.Dynamic.VerifiedReserve
open BackupLevels BackupFunding BackupBudget AllocationPlan ClassPlan
open scoped BigOperators Classical

def block (l : Level) : Subarray := (l.depth,l.phase)

structure Tree (K : ℕ) (ls : List Level) : Prop where
  reachable : BuddyReachable K (allocator K ls)
  allocated : (allocator K ls).allocated = ls.map block
  phases : ∀ l∈ls, l.phase < l.stride

theorem tree_empty (K : ℕ) : Tree K [] := ⟨.refl,rfl,by simp⟩

theorem allocator_equal (K : ℕ) (xs ys : List Level) (eq : xs.map Level.depth=ys.map Level.depth) :
    allocator K xs=allocator K ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => simp at eq
  | cons l xs ih =>
    cases ys with
    | nil => simp at eq
    | cons m ys =>
      obtain ⟨dep,rest⟩ := List.cons.inj eq
      simp only [allocator,ih _ rest,dep]

theorem bump_geometry {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} {l : Level} {tail : List Level}
    (sh : ShapeAll K base n ls) (matchClass : project c ls=l::tail) (a : Level) (mem : a∈ls)
    (same : a.cls=c ∧ a.level=l.level) : a=l := by
  have ch := sh c; rw [matchClass] at ch
  have occurs : a∈project c ls := List.mem_filter.mpr ⟨mem,by simp [same.1]⟩
  rw [matchClass] at occurs
  rcases List.mem_cons.mp occurs with eq|later
  · exact eq
  · exact ((List.nodup_cons.mp (indices_nodup ch)).1 (List.mem_map.mpr ⟨_,later,same.2⟩)).elim

theorem after_bump {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} {l : Level} {tail : List Level}
    (sh : ShapeAll K base n ls) (heads : project c ls=l::tail) (tree : Tree K ls) : Tree K (incLevels c l ls) := by
  have keep {α : Type} (f : Level→α) (stable : f (bump l)=f l) :
      (incLevels c l ls).map f=ls.map f := by
    rw [incLevels,List.map_map]; apply List.map_congr_left
    intro a mem; by_cases same : a.cls=c ∧ a.level=l.level
    · have eq := bump_geometry sh heads a mem same
      change f (if a.cls=c ∧ a.level=l.level then bump l else a)=f a
      rw [if_pos same,eq,stable]
    · simp [Function.comp_def,same]
  have eq := allocator_equal K _ _ (keep Level.depth rfl)
  refine ⟨eq ▸ tree.reachable,?_,?_⟩
  · rw [eq,tree.allocated,keep block rfl]
  · intro a ha
    obtain ⟨z,mem,same⟩ := List.mem_map.mp ha
    by_cases changed : z.cls=c ∧ z.level=l.level
    · rw [if_pos changed] at same
      subst a
      change l.phase<l.stride
      exact tree.phases l ((bump_geometry sh heads z mem changed) ▸ mem)
    · rw [if_neg changed] at same
      subst a; exact tree.phases _ mem

inductive Kind (K c : ℕ) (base : ℕ→ℕ) (ls : List Level) : List Level → Level → Prop where
  | bump {l : Level} {tail : List Level} (head : project c ls=l::tail) (room : l.used<l.chunks K/2) :
      Kind K c base ls (incLevels c l ls) (ClassPlan.bump l)
  | birth (phase : ℕ) (pos : phase<2^(depthAt K base c (nextNo (project c ls)))) :
      Kind K c base ls (newLevel K base c phase (project c ls)::ls) (newLevel K base c phase (project c ls))

theorem allocate {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (sh : ShapeAll K base n ls) (tree : Tree K ls)
    (allow : ∀ I : Finset ℕ, ∑ i ∈ I,(1:ℝ)/2^(base i) ≤ 1/8)
    (paid : 64*(∑ i ∈ insert c (classes ls),increment n c i*2^i) ≤ 2^K) :
    ∃ more l, reserve K base c ls = some (more,l) ∧ Tree K more ∧
       ShapeAll K base (increment n c) more ∧ Kind K c base ls more l := by
  classical
  have amount : 64*((n c+1)*2^c) ≤ 2^K := by
    have a := Finset.single_le_sum (s:=insert c (classes ls)) (f:=fun i => increment n c i*2^i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self ..)
    simp [increment] at a
    exact (Nat.mul_le_mul_left 64 a).trans paid
  have fit : c+3≤K := by
    have lower := Nat.mul_le_mul_right (2^c) (Nat.succ_pos (n c))
    simp only [Nat.succ_eq_add_one,Nat.one_mul] at lower
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]; norm_num; omega
  have create (full : ∀ l, (project c ls).head?=some l → l.chunks K/2≤l.used) :
      ∃ more l, (do
        let dep := depthAt K base c (nextNo (project c ls))
        let alloc ← pick K (allocator K ls) dep
        let (_,phase) ← alloc.allocated.head?
        let l := newLevel K base c phase (project c ls)
        pure (l::ls,l) : Option (List Level × Level)) = some (more,l) ∧ Tree K more ∧
        ShapeAll K base (increment n c) more ∧ Kind K c base ls more l := by
    let d := depthAt K base c (nextNo (project c ls))
    let test := newLevel K base c 0 (project c ls)
    have shape := birth_shapes sh fit full amount 0
    have massEq : mass (increment n c) (test::ls) =
        ∑ i ∈ insert c (classes ls),increment n c i*2^i := by simp [mass,classes,test,newLevel]
    have dense := density shape allow (massEq.symm ▸ paid)
    have same : (allocator K ls).allocatedDensity = (ls.map (fun l => (1/2:ℝ)^l.depth)).sum := by
      simp [BuddyState.allocatedDensity,tree.allocated,block,List.map_map,Function.comp_def]
    have total : (allocator K ls).allocatedDensity + (1/2:ℝ)^d ≤ 1 := by
      rw [same]; simp only [List.map_cons,List.sum_cons] at dense
      change (1/2:ℝ)^d+_ ≤ 1/2 at dense; linarith
    have le : d≤K := by dsimp [d,depthAt]; omega
    have possible := lemma_6_3 K (allocator K ls) tree.reachable d le total
    let next := possible.choose
    have step : AllocStep K (allocator K ls) d next := possible.choose_spec
    have picked : pick K (allocator K ls) d=some next := by simp [pick,possible,next]
    rcases step with ⟨dk,q,hq,_,_,a,ha,_,spec⟩
    let l := newLevel K base c a (project c ls)
    have de : l.depth=d := rfl
    have ah : next.allocated=(d,a)::(allocator K ls).allocated := by rw [spec]
    have state : allocator K (l::ls)=next := by simp [allocator,de,picked]
    refine ⟨l::ls,l,?_,⟨?_,?_,?_⟩,birth_shapes sh fit full amount a,.birth a ha⟩
    · change (pick K (allocator K ls) d).bind _=_
      simp only [picked,Option.bind_some,ah,List.head?_cons]; rfl
    · rw [state]
      exact tree.reachable.tail ⟨d,possible.choose_spec⟩
    · rw [state,ah,tree.allocated]; rfl
    · intro z hz; rcases List.mem_cons.mp hz with rfl|old
      · exact ha
      · exact tree.phases _ old
  have dir := find_eq_head c ls
  cases eq : project c ls with
  | nil =>
    specialize create (by simp [eq])
    simpa [reserve,dir,eq,nextNo,newLevel] using create
  | cons l tail =>
    have hc := sh c
    rw [eq] at hc
    by_cases room : l.used<l.chunks K/2
    · refine ⟨incLevels c l ls,ClassPlan.bump l,?_,after_bump sh eq tree,bump_shapes sh eq room,.bump eq room⟩
      simp [reserve,dir,eq,room,incLevels,ClassPlan.bump]
    · specialize create (by
        intro m h
        have eql : l=m := by simpa [eq] using h
        subst m
        exact Nat.le_of_not_gt room)
      simpa [reserve,dir,eq,room,nextNo,newLevel] using create

end CatalanHashing.Dynamic.VerifiedReserve

namespace CatalanHashing.Dynamic.BackupWrites
open BackupLevels BackupAddresses BackupContents BufferImage BackupFunding VerifiedReserve
open LowLoadAccess BufferAction BufferPass

private theorem singleton_members {α : Type} (xs : List α) (len : xs.length≤1) (x y : α) (hx : x∈xs) (hy : y∈xs) : x=y := by
  cases xs with
  | nil => contradiction
  | cons a xs => cases xs with
    | nil => simp_all
    | cons => simp at len

theorem separated {K : ℕ} {ls : List Level} (tree : Tree K ls) {a b : Level} (ha : a∈ls) (hb : b∈ls)
    (x : ℕ) (aPhase : x%a.stride=a.phase) (bPhase : x%b.stride=b.phase) : a=b := by
  let H (l : Level) := BuddyPartition.hit x (block l)
  have count := BuddyPartition.partition tree.reachable x
  unfold BuddyPartition.multiplicity at count
  rw [tree.allocated] at count
  have bound : (ls.filter H).length≤1 := by
    rw [←List.countP_eq_length_filter]
    rw [List.countP_map] at count
    change ls.countP (BuddyPartition.hit x ∘ block) ≤ 1
    omega
  apply singleton_members _ bound
  · exact List.mem_filter.mpr ⟨ha,by simpa [H,BuddyPartition.hit,block,Level.stride] using aPhase⟩
  · exact List.mem_filter.mpr ⟨hb,by simpa [H,BuddyPartition.hit,block,Level.stride] using bPhase⟩

theorem different_levels {K : ℕ} {ls : List Level} (tree : Tree K ls) {a b : Level} (ha : a∈ls) (hb : b∈ls) (ne : a≠b)
    {z z' j j' : ℕ} (fa : a.depth+a.cls+2≤K) (fb : b.depth+b.cls+2≤K) (ja : j<a.width) (jb : j'<b.width) :
    memIndex a (2^K) z j≠memIndex b (2^K) z' j' := by
  intro eq
  apply ne
  apply separated tree ha hb (memIndex a (2^K) z j)
  · exact address_phase fa (tree.phases _ ha) ja
  · rw [eq]; exact address_phase fb (tree.phases _ hb) jb

def storeTail {G w : ℕ} (t : Fin G) (l : Level) (d : ℕ) (s : Fields G w) (pairs : List (Word w × ℕ)) :=
  pairs.foldl (fun mem pair => putBackup mem (shift t (l.offset G t.val d (pair.2+1))) (pair.1,0)) s

def writes {G w : ℕ} (Q : ℕ) (t : Fin G) (d : ℕ) (l : Level) (a : Item w) (s : Fields G w) :=
  storeTail t l d (putBackup s (shift t (l.offset G t.val d 0)) (a.head.encode Q)) a.words.zipIdx

private theorem loop {G w : ℕ} (Q : ℕ) (t : Fin G) (d : ℕ) (l : Level) (xs : List (Word w × ℕ)) (s : Fields G w)
    (limit : ℕ) (within : ∀ pair∈xs,l.offset G t.val d (pair.2+1)<limit) :
    Runs (for pair in xs do putWord (l.offset G t.val d (pair.2+1)) 2 (pair.1,0))
      (rows Q s t) () (rows Q (storeTail t l d s xs) t) limit := by
  induction xs generalizing s with
  | nil => exact pure_ok _ _ _
  | cons x xs ih =>
    have pos : 0<G := (Nat.zero_le _).trans_lt t.isLt
    have off : l.offset G t.val d (x.2+1)<G := Nat.mod_lt _ pos
    have hd : l.offset G t.val d (x.2+1)<(rows Q s t).length := by rwa [len]
    have hn := within x (by simp)
    simp only [List.forIn_cons,storeTail,List.foldl_cons]
    simp only [bind_assoc,pure_bind]
    apply bind_ok (put_ok _ hd hn 2 (x.1,0))
    rw [backup_patch Q s t _ off]
    exact ih _ (fun p hp => within p (by simp [hp]))

theorem execute {G w : ℕ} (Q : ℕ) (t : Fin G) (d : ℕ) (l : Level) (a : Item w) (s : Fields G w)
    (limit : ℕ) (within : ∀ j ≤ a.words.length,l.offset G t.val d j < limit) :
    Runs (writeCopy Q G t.val d l a.head a.words) (rows Q s t) () (rows Q (writes Q t d l a s) t) limit := by
  have pos : 0<G := (Nat.zero_le _).trans_lt t.isLt
  have off : l.offset G t.val d 0<G := Nat.mod_lt _ pos
  have hd : l.offset G t.val d 0<(rows Q s t).length := by rwa [len]
  unfold writeCopy writes
  apply bind_ok (put_ok _ hd (within 0 (Nat.zero_le _)) 2 _)
  rw [backup_patch Q s t _ off]
  apply loop
  intro pair hp
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hp
  have atIx : pair.2=i := by simpa using congrArg Prod.snd eq.symm
  rw [atIx]
  exact within (i+1) (by simpa using hi)

theorem tail_unmodified {G w : ℕ} (t : Fin G) (l : Level) (d : ℕ) (pairs : List (Word w × ℕ)) (s : Fields G w)
    (p : Fin G) (other : ∀ pair∈pairs,p≠shift t (l.offset G t.val d (pair.2+1))) :
    (storeTail t l d s pairs).backing p=s.backing p := by
  induction pairs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (storeTail t l d (putBackup s _ _) xs).backing p=_
    rw [ih _ (fun v hv => other v (by simp [hv]))]
    exact Function.update_of_ne (other x (by simp)) _ _

theorem tail_fields {G w : ℕ} (t : Fin G) (l : Level) (d : ℕ) (pairs : List (Word w × ℕ)) (s : Fields G w) :
    (storeTail t l d s pairs).primary=s.primary ∧ (storeTail t l d s pairs).entries=s.entries := by
  induction pairs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ih _

theorem tail_written {G w : ℕ} (t : Fin G) (l : Level) (d : ℕ) (pairs : List (Word w × ℕ)) (s : Fields G w)
    (p : Fin G) (v : Word w) (occurs : ∃ u∈pairs, p=shift t (l.offset G t.val d (u.2+1)))
    (only : ∀ u∈pairs, p=shift t (l.offset G t.val d (u.2+1)) → u.1=v) :
    (storeTail t l d s pairs).backing p=(v,0) := by
  classical
  induction pairs generalizing s with
  | nil => simp at occurs
  | cons x xs ih =>
    change (storeTail t l d (putBackup s _ _) xs).backing p=_
    by_cases late : ∃ u∈xs, p=shift t (l.offset G t.val d (u.2+1))
    · exact ih _ late (fun u hu => only u (by simp [hu]))
    · push Not at late
      rw [tail_unmodified _ _ _ _ _ _ late]
      obtain ⟨u,mem,eq⟩ := occurs
      rcases List.mem_cons.mp mem with rfl|later
      · simp only [eq,putBackup,Function.update_self,only u (by simp) eq]
      · exact (late u later eq).elim

def address (K : ℕ) (l : Level) (z j : ℕ) : Fin (2^K) :=
  ⟨memIndex l (2^K) z j,Nat.mod_lt _ (by positivity)⟩

theorem shifted_word (K : ℕ) (l : Level) (t : Fin (2^K)) (d j : ℕ) :
    shift t (l.offset (2^K) t.val d j) = address K l (t.val/l.span+d) j :=
  Fin.ext (physical_index ..)

theorem same_address {K : ℕ} {l : Level} {z z' j j' : ℕ}
    (fit : l.depth+l.cls+2≤K) (phase : l.phase<l.stride) (fitWord : j<l.width) (fitWord' : j'<l.width) :
    address K l z j=address K l z' j' ↔ z%l.chunks K=z'%l.chunks K ∧ j=j' := by
  rw [Fin.ext_iff]; exact address_pair fit phase fitWord fitWord'

theorem write_header {K w : ℕ} (Q : ℕ) (t : Fin (2^K)) (d : ℕ) (l : Level) (a : Item w) (s : Fields (2^K) w)
    (fit : l.depth+l.cls+2≤K) (phase : l.phase<l.stride) (cap : a.words.length<l.width) :
    (writes Q t d l a s).backing (address K l (t.val/l.span+d) 0)=a.head.encode Q := by
  unfold writes
  have pos : 0<l.width := by unfold Level.width; positivity
  rw [tail_unmodified]
  · simp [putBackup,shifted_word]
  · intro u hu
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hu
    have idx : u.2=i := by simpa using congrArg Prod.snd e.symm
    have lt : i<a.words.length := by simpa using hi
    rw [idx,shifted_word]
    exact fun eq => by have := ((same_address fit phase pos (by omega)).mp eq).2; omega

theorem write_word {K w : ℕ} (Q : ℕ) (t : Fin (2^K)) (d : ℕ) (l : Level) (a : Item w) (s : Fields (2^K) w)
    (fit : l.depth+l.cls+2≤K) (phase : l.phase<l.stride) (cap : a.words.length<l.width)
    (j : ℕ) (hj : j<a.words.length) :
    (writes Q t d l a s).backing (address K l (t.val/l.span+d) (j+1))=(a.words[j],0) := by
  unfold writes
  apply tail_written
  · refine ⟨(a.words[j],j),List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj),?_⟩
    exact (shifted_word ..).symm
  · intro u hu eq
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hu
    have idx : u.2=i := by simpa using congrArg Prod.snd he.symm
    have lt : i<a.words.length := by simpa using hi
    rw [idx,shifted_word] at eq
    have same := ((same_address fit phase (show j+1<l.width by omega) (show i+1<l.width by omega)).mp eq).2
    have ji : j=i := by omega
    have word : u.1=a.words[i] := by simpa using congrArg Prod.fst he.symm
    simpa only [ji] using word

theorem write_frame {K w : ℕ} (Q : ℕ) (t : Fin (2^K)) (d : ℕ) (l : Level) (a : Item w) (s : Fields (2^K) w)
    (p : Fin (2^K)) (outside : ∀ j≤a.words.length, p≠address K l (t.val/l.span+d) j) :
    (writes Q t d l a s).backing p=s.backing p := by
  unfold writes
  rw [tail_unmodified]
  · simp [putBackup,shifted_word,Function.update_of_ne (outside 0 (Nat.zero_le _))]
  · intro u hu
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hu
    have idx : u.2=i := by simpa using congrArg Prod.snd he.symm
    rw [idx,shifted_word]
    exact outside _ (by simpa using hi)

end CatalanHashing.Dynamic.BackupWrites

namespace CatalanHashing.Dynamic.BackupParking
open BackupLevels BackupAddresses BackupContents LowLoadReads LowLoadAccess BufferAction
open DeletionLane WindowCharges

def chunkHome (l : Level) (K t : ℕ) : Fin (l.chunks K) := ⟨(t/l.span)%l.chunks K,Nat.mod_lt _ (chunks_pos ..)⟩

theorem coord (l : Level) (K t d : ℕ) :
    (shift (chunkHome l K t) d).val=(t/l.span+d)%l.chunks K := Nat.mod_add_mod ..

def occupants {w : ℕ} (K : ℕ) (boxes : Boxes w) (l : Level) (z : Fin (l.chunks K)) : Option (Key w) :=
  (boxes l.cls l.level z.val).map Item.key

theorem probe_to {w : ℕ} (Q G t id : ℕ) (rows : Rows w) (l : Level) (d range n : ℕ)
    (fit : range<n) (last : ∃ a, backCell Q rows (l.offset G t (d+range) 0)=some a ∧ a.owner=id)
    (path : ∀ j<range, (backCell Q rows (l.offset G t (d+j) 0)).isSome) :
    ∃ off c, probeResult Q G t id rows l n d=.found off c := by
  induction range generalizing n d with
  | zero =>
    obtain ⟨a,ha,own⟩ := last
    simp only [Nat.add_zero] at ha
    cases n with
    | zero => omega
    | succ n => exact ⟨d,a,by simp [probeResult,finishProbe,ha,own]⟩
  | succ range ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (path 0 (by omega))
      simp only [Nat.add_zero] at ha
      by_cases own : a.owner=id
      · exact ⟨d,a,by simp [probeResult,finishProbe,ha,own]⟩
      · obtain ⟨off,c,found⟩ := ih (d+1) n (by omega)
          (by simpa only [Nat.add_assoc,Nat.add_comm 1 range] using last)
          (fun j hj => by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using path (j+1) (by omega))
        exact ⟨off,c,by simpa [probeResult,finishProbe,ha,own] using found⟩

/-- No search starting at a true key's home encounters a hole before its own
backup chunk. This holds in every intermediate level occupancy. -/
theorem reaches {G w K : ℕ} (Q : ℕ) (home : Key w→Fin G) (rows : Rows w) (ls : List Level) (boxes : Boxes w)
    (k : Key w) (img : ImageOK Q G K (home k).val rows ls boxes) {l : Level} (member : l∈ls)
    (pop : Finset (Key w)) (placed : Placed (fun y => chunkHome l K (home y).val) pop (occupants K boxes l))
    (z : Fin (l.chunks K)) (a : Item w) (ok : boxes l.cls l.level z.val=some a) (key : a.key=k) :
    ∃ d c, probeResult Q G (home k).val a.owner rows l (l.chunks K) 0=.found d c := by
  let t := chunkHome l K (home k).val
  let r := cdist t z
  have occ : occupants K boxes l z=some k := by simp [occupants,ok,key]
  have atOffset (d : ℕ) : backCell Q rows (l.offset G (home k).val d 0)=
      (boxes l.cls l.level (shift t d).val).map Item.head := by rw [img.header _ member,coord]
  apply probe_to _ _ _ _ _ _ 0 r _ (distance_lt ..)
  · refine ⟨a.head,?_,rfl⟩
    rw [Nat.zero_add,atOffset,shift_distance,ok]; rfl
  · intro d hd
    rw [Nat.zero_add,atOffset,Option.isSome_map]
    have hp := placed.path k z occ d hd.le
    change ((boxes l.cls l.level (shift t d).val).map Item.key)≠none at hp
    apply Option.isSome_iff_ne_none.mpr; simpa using hp

theorem hole {G w K : ℕ} (Q : ℕ) (home : Key w→Fin G) (rows : Rows w) (ls : List Level) (boxes : Boxes w)
    (k : Key w) (img : ImageOK Q G K (home k).val rows ls boxes) {l : Level} (member : l∈ls)
    (pop : Finset (Key w)) (placed : Placed (fun y => chunkHome l K (home y).val) pop (occupants K boxes l))
    (space : pop.card<l.chunks K) :
    let t := chunkHome l K (home k).val
    let d := gap (fun p => occupants K boxes l p≠none) t
    d<l.chunks K ∧ backCell Q rows (l.offset G (home k).val d 0)=none ∧
      ∀ j<d, (backCell Q rows (l.offset G (home k).val j 0)).isSome := by
  let t := chunkHome l K (home k).val
  obtain ⟨h,hole,prev⟩ := first_empty placed space t
  refine ⟨h,?_,?_⟩
  · rw [img.header l member,←coord]
    change ((boxes l.cls l.level _).map Item.key)=none at hole
    simpa using hole
  · intro j hj
    rw [img.header l member,←coord,Option.isSome_map]
    have prior := prev j hj
    change ((boxes l.cls l.level _).map Item.key)≠none at prior
    apply Option.isSome_iff_ne_none.mpr; simpa using prior

theorem stop_before {w : ℕ} (Q G t id : ℕ) (rows : Rows w) (l : Level) (d fuel limit : ℕ)
    (first : d<fuel) (empty : backCell Q rows (l.offset G t d 0)=none) (size : rows.length=G)
    (pos : 0<G) (bounded : ∀ j≤d,l.offset G t j 0<limit) :
    Runs (probe Q G t id l fuel 0) rows (probeResult Q G t id rows l fuel 0) rows limit := by
  classical
  let check (j : ℕ) := finishProbe id j (backCell Q rows (l.offset G t j 0))
  have has : ∃ j, (check j).isSome := ⟨d,by simp [check,empty,finishProbe]⟩
  let j := Nat.find has
  have le : j≤d := Nat.find_min' _ (by simp [check,empty,finishProbe])
  obtain ⟨a,atJ⟩ := Option.isSome_iff_exists.mp (Nat.find_spec has)
  have run := probe_ok Q G t id l rows 0 j fuel limit (le.trans_lt first) (by
    intro i hi
    simp only [Nat.zero_add,lt_min_iff,size]
    exact ⟨Nat.mod_lt _ pos,bounded i (hi.trans le)⟩)
    (by
      intro i hi; simp only [Nat.zero_add]; change check i=none
      cases eq : check i with
      | none => rfl
      | some x => exact (Nat.find_min has hi (by simp [eq])).elim)
    a (by simpa only [Nat.zero_add] using atJ)
  have eq := (single_valued run (probe_run Q G t id rows l fuel 0 pos size)).1
  exact eq ▸ run

end CatalanHashing.Dynamic.BackupParking

namespace CatalanHashing.Dynamic.BackupInvariant
open BufferImage BufferAction BackupLevels BackupContents BackupWrites BackupAddresses LowLoadAccess
open VerifiedReserve AllocationPlan ClassPlan

structure Physical {w : ℕ} (Q K : ℕ) (s : Fields (2^K) w) (ls : List Level) (boxes : Boxes w) : Prop where
  header : ∀ l∈ls,∀ z < l.chunks K, Chunk.decode Q (s.backing (address K l z 0))=(boxes l.cls l.level z).map Item.head
  room : ∀ l∈ls,∀ z < l.chunks K,∀ a,boxes l.cls l.level z=some a → a.words.length < l.width
  data : ∀ l∈ls,∀ z < l.chunks K,∀ a,boxes l.cls l.level z=some a → ∀ j (hj : j < a.words.length),
    (s.backing (address K l z (j+1))).1=a.words[j]
  unused : ∀ p, (∀ l∈ls, p.val%l.stride≠l.phase) → Chunk.decode Q (s.backing p)=none

theorem initial (w Q K : ℕ) :
    Physical (w:=w) Q K (BufferImage.initial (2^K) w) [] (fun _ _ _ => none) := by
  constructor <;> simp [BufferImage.initial,Chunk.decode]

theorem congr_image {w Q K : ℕ} {ls : List Level} {boxes : Boxes w} {s s' : Fields (2^K) w}
    (h : Physical Q K s ls boxes) (eq : s'.backing=s.backing) : Physical Q K s' ls boxes :=
  ⟨by simpa [eq] using h.header,h.room,by simpa [eq] using h.data,by simpa [eq] using h.unused⟩

def key (l : Level) := (l.cls,l.level)
def label (l : Level) (z : ℕ) := (key l,z)

theorem unique_labels {K : ℕ} {base n : ℕ→ℕ} {ls : List Level} (sh : ShapeAll K base n ls)
    {a b : Level} (ha : a∈ls) (hb : b∈ls) (k : key a=key b) : a=b := by
  have c := congrArg Prod.fst k
  have j := congrArg Prod.snd k
  apply List.inj_on_of_nodup_map (indices_nodup (sh a.cls)) _ _ j
  · exact List.mem_filter.mpr ⟨ha,by simp⟩
  · exact List.mem_filter.mpr ⟨hb,by change (b.cls==a.cls)=true; simp [show a.cls=b.cls from c]⟩

theorem normalize {K : ℕ} (l : Level) (z j : ℕ) (fit : l.depth+l.cls+2 ≤ K) (phase : l.phase < l.stride) (word : j < l.width) :
    address K l (z%l.chunks K) j=address K l z j :=
  (same_address fit phase word word).2 ⟨Nat.mod_mod ..,rfl⟩

theorem scanned {w Q K : ℕ} {s : Fields (2^K) w} {ls : List Level} {boxes : Boxes w}
    (h : Physical Q K s ls boxes) (fit : ∀ l∈ls,l.depth+l.cls+2 ≤ K) (ph : ∀ l∈ls,l.phase < l.stride) (t : Fin (2^K)) :
    ImageOK Q (2^K) K t.val (rows Q s t) ls boxes := by
  refine ⟨by positivity,len ..,?_,?_⟩
  · intro l mem d
    have off : l.offset (2^K) t.val d 0 < 2^K := Nat.mod_lt _ (by positivity)
    rw [backCell,optrow _ _ _ off,Option.bind_some,row2,shifted_word,←normalize l _ _ (fit _ mem) (ph _ mem) (by unfold Level.width; positivity)]
    exact h.header _ mem _ (Nat.mod_lt _ (chunks_pos ..))
  · intro l mem d a cell j hj
    have off : l.offset (2^K) t.val d (j+1) < 2^K := Nat.mod_lt _ (by positivity)
    have within := h.room _ mem _ (Nat.mod_lt _ (chunks_pos ..)) a cell
    refine ⟨_,optrow Q s t off,?_⟩
    rw [row2,shifted_word,←normalize l _ _ (fit _ mem) (ph _ mem) (by omega)]
    exact h.data _ mem _ (Nat.mod_lt _ (chunks_pos ..)) _ cell j hj

def set {w : ℕ} (boxes : Boxes w) (l : Level) (z : ℕ) (a : Item w) : Boxes w :=
  fun i j n => if ((i,j),n)=label l z then some a else boxes i j n

theorem write {w Q K : ℕ} {s : Fields (2^K) w} {ls : List Level} {boxes : Boxes w}
    (h : Physical Q K s ls boxes) (tree : Tree K ls)
    (fit : ∀ l∈ls,l.depth+l.cls+2 ≤ K) (unique : ∀ l∈ls,∀ m∈ls,key l=key m → l=m)
    (l : Level) (member : l∈ls) (t : Fin (2^K)) (d : ℕ) (a : Item w) (room : a.words.length < l.width)
    (pos : 0 < Q) (bits : Q^3 ≤ 2^w) (digits : ∀ x∈[a.owner,a.key.val.length,a.value.length],x < Q) :
    let z := (t.val/l.span+d)%l.chunks K
    Physical Q K (writes Q t d l a s) ls (set boxes l z a) := by
  let z := (t.val/l.span+d)%l.chunks K
  let new := writes Q t d l a s
  let bx := set boxes l z a
  have zlt : z < l.chunks K := Nat.mod_lt _ (chunks_pos ..)
  have code := chunk_roundtrip (w:=w) pos bits a.head digits
  have head : Chunk.decode Q (new.backing (address K l z 0))=some a.head := by
    rw [normalize _ _ _ (fit _ member) (tree.phases _ member) (by unfold Level.width; positivity)]
    change Chunk.decode Q ((writes ..).backing _)=_
    rw [write_header Q t d l a s (fit _ member) (tree.phases _ member) room]; exact code
  have data (j : ℕ) (hj : j < a.words.length) : (new.backing (address K l z (j+1))).1=a.words[j] := by
    rw [normalize _ _ _ (fit _ member) (tree.phases _ member) (by omega : j+1 < l.width)]
    exact congrArg Prod.fst (write_word Q t d l a s (fit _ member) (tree.phases _ member) room j hj)
  have different (m : Level) (mem : m∈ls) (u : ℕ) (hu : u < m.chunks K) (j : ℕ) (hj : j < m.width)
      (ne : label m u≠label l z) : new.backing (address K m u j)=s.backing (address K m u j) := by
    apply write_frame
    intro q hq eq
    have hq' : q < l.width := hq.trans_lt room
    by_cases same : m=l
    · subst m
      have resid := ((same_address (fit _ member) (tree.phases _ member) hj hq').mp eq).1
      rw [Nat.mod_eq_of_lt hu] at resid
      exact ne (congrArg (label l) resid)
    · exact different_levels tree mem member same (fit _ mem) (fit _ member) hj hq' (congrArg Fin.val eq)
  have match_id (m : Level) (mem : m∈ls) (u : ℕ) (matched : label m u=label l z) : m=l ∧ u=z :=
    ⟨unique m mem l member (congrArg Prod.fst matched),congrArg Prod.snd matched⟩
  change Physical Q K new ls bx
  constructor
  · intro m mem u hu
    by_cases eq : label m u=label l z
    · obtain ⟨rfl,rfl⟩ := match_id m mem u eq; simpa [bx,set,label,key] using head
    · rw [different m mem u hu 0 (by unfold Level.width; positivity) eq]
      simpa only [bx,set,show ((m.cls,m.level),u)≠label l z from eq,if_false] using h.header m mem u hu
  · intro m mem u hu item atBox
    by_cases eq : label m u=label l z
    · obtain ⟨rfl,rfl⟩ := match_id m mem u eq; simp [bx,set,label,key] at atBox; simpa [←atBox] using room
    · have old : boxes m.cls m.level u=some item := by simpa only [bx,set,show ((m.cls,m.level),u)≠label l z from eq,if_false] using atBox
      exact h.room m mem u hu _ old
  · intro m mem u hu item atBox j hj
    by_cases eq : label m u=label l z
    · obtain ⟨rfl,rfl⟩ := match_id m mem u eq; simp [bx,set,label,key] at atBox; subst item; exact data j hj
    · have old : boxes m.cls m.level u=some item := by simpa only [bx,set,show ((m.cls,m.level),u)≠label l z from eq,if_false] using atBox
      rw [different m mem u hu (j+1) (by have := h.room m mem u hu item old; omega) eq]
      exact h.data m mem u hu item old j hj
  · intro p idle
    have unchanged : new.backing p=s.backing p := by
      apply write_frame
      intro j hj eq
      have phase := address_phase (z:=t.val/l.span+d) (fit _ member) (tree.phases _ member) (hj.trans_lt room)
      exact idle l member (eq ▸ phase)
    rw [unchanged]; exact h.unused _ idle

end CatalanHashing.Dynamic.BackupInvariant

namespace CatalanHashing.Dynamic.DirectoryAccess
open BufferImage BufferWords BufferAction LowLoadAccess DeletionLane WindowCharges

theorem entries {G w : ℕ} (Q : ℕ) (s : Fields G w) (t : Fin G) (d : ℕ) (hd : d<G)
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    entryAt Q (rows Q s t) d=s.entries (shift t d) := by
  rw [entryAt,optrow Q s t hd,Option.bind_some,read_header _ _ _ pos space small]; rfl

theorem appears {w : ℕ} (Q f : ℕ) (rs : Rows w) (d k z : ℕ) (r : Record) :
    (z,r)∈candidates Q f rs d k ↔ d≤z ∧ z<d+k ∧ entryAt Q rs z=some r ∧ r.fingerprint=f := by
  induction k generalizing d with
  | zero => simp [candidates]; omega
  | succ k ih =>
    cases atHead : entryAt Q rs d with
    | none =>
      simp only [candidates,atHead,ih]
      constructor
      · rintro ⟨lo,hi,rec,fp⟩; exact ⟨by omega,by omega,rec,fp⟩
      · rintro ⟨lo,hi,rec,fp⟩
        have ne : z≠d := by rintro rfl; rw [atHead] at rec; contradiction
        exact ⟨by omega,by omega,rec,fp⟩
    | some a =>
      by_cases fp : a.fingerprint=f
      · simp only [candidates,atHead,fp,if_true,List.mem_cons,Prod.mk.injEq,ih]
        constructor
        · rintro (⟨rfl,rfl⟩|⟨lo,hi,rec,e⟩)
          · exact ⟨le_rfl,by omega,atHead,fp⟩
          · exact ⟨by omega,by omega,rec,e⟩
        · rintro ⟨lo,hi,rec,e⟩
          by_cases same : z=d
          · subst z; exact Or.inl ⟨rfl,Option.some.inj (rec.symm.trans atHead)⟩
          · exact Or.inr ⟨by omega,by omega,rec,e⟩
      · simp only [candidates,atHead,fp,if_false,ih]
        constructor
        · rintro ⟨lo,hi,rec,e⟩; exact ⟨by omega,by omega,rec,e⟩
        · rintro ⟨lo,hi,rec,e⟩
          have ne : z≠d := by
            rintro rfl; have := Option.some.inj (rec.symm.trans atHead); subst a; contradiction
          exact ⟨by omega,by omega,rec,e⟩

structure Good {w G : ℕ} (home : Key w → Fin G) (fp : Key w → ℕ) (s : Fields G w)
    (pop : Finset (Key w)) (tab : Fin G → Option (Key w)) : Prop where
  placed : Placed home pop tab
  paired : ∀ p, (tab p).isSome=(s.entries p).isSome
  tag : ∀ p k, tab p=some k → ∀ r, s.entries p=some r → r.fingerprint=fp k

noncomputable def first {G w : ℕ} (tab : Fin G → Option (Key w)) (t : Fin G) := gap (fun p => tab p≠none) t

theorem scan_dir {G w : ℕ} (Q : ℕ) (home : Key w→Fin G) (fp : Key w→ℕ) (s : Fields G w) (pop : Finset (Key w))
    (tab : Fin G→Option (Key w)) (good : Good home fp s pop tab) (room : pop.card<G)
    (key : Key w) (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    let t := home key
    let finish := first tab t
    let rs := rows Q s t
    Runs (directory Q (fp key) G 0) rs ⟨candidates Q (fp key) rs 0 finish,some finish⟩ rs (finish+1) := by
  let t := home key
  let j := first tab t
  obtain ⟨lt,hole,prior⟩ := first_empty good.placed room t
  change j<G at lt
  change tab (shift t j)=none at hole
  have empty : s.entries (shift t j)=none := by
    have p := good.paired (shift t j)
    rw [hole] at p
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp p.symm)
  have h := directory_ok Q (fp key) (rows Q s t) 0 j G lt (by simpa only [len,Nat.zero_add] using lt)
    (by simpa only [Nat.zero_add,entries Q s t j lt pos space small] using empty)
    (by
      intro i hi
      change i<j at hi
      rw [Nat.zero_add,entries Q s t i (hi.trans lt) pos space small,←good.paired]
      exact Option.isSome_iff_ne_none.mpr (prior i hi))
  simpa only [Nat.zero_add] using h

theorem actual_candidate {G w : ℕ} (Q : ℕ) (home : Key w→Fin G) (fp : Key w→ℕ) (s : Fields G w) (pop : Finset (Key w))
    (tab : Fin G→Option (Key w)) (good : Good home fp s pop tab) (room : pop.card<G)
    (key : Key w) {p : Fin G} (keySlot : tab p=some key) {r : Record} (rec : s.entries p=some r)
    (pos : 0<Q) (space : Q^11≤2^w) (small : Small Q s) :
    (cdist (home key) p,r)∈candidates Q (fp key) (rows Q s (home key)) 0 (first tab (home key)) := by
  let t := home key
  let d := cdist t p
  obtain ⟨lt,hole,_⟩ := first_empty good.placed room t
  have before : d<first tab t := by
    by_contra! late
    exact good.placed.path key p keySlot _ late hole
  apply (appears ..).2
  refine ⟨Nat.zero_le _,by simpa using before,?_,good.tag _ _ keySlot _ rec⟩
  rw [entries _ _ _ _ (distance_lt ..) pos space small,shift_distance]; exact rec

end CatalanHashing.Dynamic.DirectoryAccess

namespace CatalanHashing.Dynamic.LayoutState
open BufferImage BufferWords BufferAction BufferPass LowLoadTrace PrimaryVersions PrimaryCopies PhysicalPrimary
open BackupInvariant BackupParking BackupContents BackupLevels VerifiedReserve AllocationPlan CopyPool DeletionLane
open scoped Classical

structure State (K w : ℕ) where
  fields : Fields (2^K) w
  levels : List Level
  pool : Finset (Name w)
  tab : Fin (2^K) → Option (Key w)
  slot : Key w → Fin (2^K)
  value : Name w → Value w
  levelOf : Name w → ℕ
  ver : Name w → Version (2^K) (Word w)
  boxes : Boxes w

def levelKeys {w : ℕ} (pool : Finset (Name w)) (levelOf : Name w → ℕ) (l : Level) :=
  ((pool.filter (fun x => x.2=l.cls ∧ levelOf x=l.level)).image Prod.fst)

def logical {K w : ℕ} (s : State K w) (k : Key w) : Answer w :=
  if k∈CopyPool.keys s.pool then (s.fields.entries (s.slot k)).bind (fun r =>
    if r.live then some (s.value (k,r.cls)) else none) else none

def item {K w : ℕ} (s : State K w) (x : Name w) : Item w := ⟨(s.slot x.1).val,x.1,s.value x⟩

structure Good {K w : ℕ} (Q : ℕ) (code : Codebook w) (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ)
    (s : State K w) : Prop where
  shape : ShapeAll K base (CopyPool.count s.pool) s.levels
  tree : Tree K s.levels
  fit : ∀ l∈s.levels,l.depth+l.cls+3 ≤ K
  headers : Small Q s.fields
  ids : ownersFit s.fields
  directory : DirectoryAccess.Good home fp s.fields (CopyPool.keys s.pool) s.tab
  atSlot : ∀ k∈CopyPool.keys s.pool,s.tab (s.slot k)=some k
  current : ∀ p k,s.tab p=some k → ∀ r,s.fields.entries p=some r →
    (k,r.cls)∈s.pool ∧ r.keyLength=k.val.length ∧ r.valueLength=(s.value (k,r.cls)).length ∧ r.extent=(s.ver (k,r.cls)).finish
  certified : ∀ x∈s.pool, Certified code s.fields (s.ver x) (home x.1) (s.slot x.1).val x.2 (item s x).words
  owns : ∀ p b, abstract s.fields p=some b → ∃ x∈s.pool,b.owner=rank (2^K) x.2 (s.slot x.1).val
  sizes : ∀ x∈s.pool,Nat.log 2 (item s x).words.length=x.2
  physical : Physical Q K s.fields s.levels s.boxes
  parking : ∀ l∈s.levels, Placed (fun k => chunkHome l K (home k).val) (levelKeys s.pool s.levelOf l) (occupants K s.boxes l)
  counts : ∀ l∈s.levels,(levelKeys s.pool s.levelOf l).card=l.used
  membership : ∀ x∈s.pool,∃ l∈s.levels,l.cls=x.2 ∧ l.level=s.levelOf x
  contents : ∀ l∈s.levels,∀ z < l.chunks K,∀ a,s.boxes l.cls l.level z=some a →
    (a.key,l.cls)∈s.pool ∧ s.levelOf (a.key,l.cls)=l.level ∧ a=item s (a.key,l.cls)
  outside : ∀ c j, (∀ l∈s.levels, l.cls≠c ∨ l.level≠j) → ∀ z,s.boxes c j z=none

def initial (K w : ℕ) : State K w :=
  ⟨BufferImage.initial _ _,[],∅,fun _ => none,fun _ => 0,fun _ => [],fun _ => 0,
    fun _ => ⟨0,0,0,(fun _ => False),(fun _ => 0),0⟩,fun _ _ _ => none⟩

theorem empty {K w : ℕ} (Q : ℕ) (code : Codebook w) (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ)
    (pos : 0 < Q) : Good Q code base home fp (initial K w) := by
  constructor
  · intro i; exact ClassPlan.empty ..
  · exact tree_empty _
  · simp [initial]
  · intro p a ha
    have eq : a=0 := by simpa [initial,BufferImage.initial,hdr,Headers.fields] using ha
    rwa [eq]
  · simp [ownersFit,initial,BufferImage.initial]
  · exact ⟨by simpa [initial,CopyPool.keys] using empty_placed home,by simp [initial,BufferImage.initial],by simp [initial]⟩
  · simp [initial,CopyPool.keys]
  · simp [initial]
  · simp [initial]
  · simp [initial,abstract,BufferImage.initial]
  · simp [initial]
  · exact BackupInvariant.initial .. 
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · simp [initial]

theorem same_slot {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {s : State K w} (h : Good Q code base home fp s) {k : Key w} {p : Fin (2^K)} (atp : s.tab p=some k) :
    s.slot k=p := h.directory.placed.unique k _ p (h.atSlot k ((h.directory.placed.support _).2 ⟨p,atp⟩)) atp

theorem parameter_room {K w : ℕ} (s : State K w) (T : ℕ) (charged : mass s.pool ≤ T) (size : 64*T ≤ 2^K) :
    (CopyPool.keys s.pool).card < 2^K := by
  have bound := key_card s.pool
  have z : 0 < 2^K := by positivity
  omega

theorem primary_room {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {s : State K w} (h : Good Q code base home fp s) (id cls T : ℕ) (t : Fin (2^K))
    (past : mass s.pool ≤ T) (cost : 2^cls ≤ T) (size : 64*T ≤ 2^K) :
    2*dim cls ≤ PrimaryRanks.count (mask s.fields t id cls) (2^K) := by
  have occ := physical_load s.fields s.pool (fun x => (s.slot x.1).val) h.owns (fun x hx => by
    have s0 := h.certified x hx
    exact ⟨s.ver x,s0.1,s0.2.2.1,s0.2.2.2.1⟩)
  have able := availability s.fields t id cls
  unfold dim; rw [pow_succ]; omega

theorem copy_cap {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {s : State K w} (h : Good Q code base home fp s) (x : Name w) (mem : x∈s.pool) :
    (item s x).words.length < dim x.2 := by
  unfold dim; rw [←h.sizes x mem]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

end CatalanHashing.Dynamic.LayoutState

namespace CatalanHashing.Dynamic.LayoutLookup
open LayoutState BufferImage BufferWords BufferAction BufferPass LowLoadAccess LowLoadReads BackupContents
open BackupLevels BackupParking CopyPool PrimaryCopies DeletionLane

variable {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
  {s : State K w}

theorem typed_rows (h : Good Q code base home fp s) (t : Fin (2^K)) :
    ImageOK Q (2^K) K t.val (rows Q s.fields t) s.levels s.boxes :=
  BackupInvariant.scanned h.physical (fun l hl => by have := h.fit l hl; omega) h.tree.phases t

theorem key_mem {k : Key w} {c : ℕ} (hx : (k,c)∈s.pool) : k∈CopyPool.keys s.pool :=
  Finset.mem_image.mpr ⟨(k,c),hx,rfl⟩

theorem level_key {k : Key w} {c : ℕ} {l : Level}
    (hx : (k,c)∈s.pool) (cls : l.cls=c) (lev : l.level=s.levelOf (k,c)) :
    k∈levelKeys s.pool s.levelOf l :=
  Finset.mem_image.mpr ⟨(k,c),Finset.mem_filter.mpr ⟨hx,cls.symm,lev.symm⟩,rfl⟩

theorem locate_real (h : Good Q code base home fp s) (k : Key w) (cls : ℕ) (has : (k,cls)∈s.pool) :
    (locate Q (2^K) K (home k).val (s.slot k).val cls (rows Q s.fields (home k)) s.levels).isSome := by
  obtain ⟨l,mem,lc,lj⟩ := h.membership (k,cls) has
  obtain ⟨z,occ⟩ := ((h.parking l mem).support k).1 (level_key has lc lj)
  obtain ⟨a,ok,ak⟩ := Option.map_eq_some_iff.mp occ
  obtain ⟨_,_,contents⟩ := h.contents l mem z.val z.isLt a ok
  have owner : a.owner=(s.slot k).val := by simpa only [item,ak] using congrArg Item.owner contents
  apply location_exists _ _ _ _ _ _ _ _ mem lc
  simpa only [owner] using reaches Q home _ s.levels s.boxes k (typed_rows h _) mem _ (h.parking l mem) z a ok ak

theorem missing (h : Good Q code base home fp s) (t p : Fin (2^K)) (cl : ℕ)
    (no : ∀ y, (y,cl)∈s.pool → s.slot y≠p) :
    locate Q (2^K) K t.val p.val cl (rows Q s.fields t) s.levels=none := by
  cases atBox : locate Q (2^K) K t.val p.val cl (rows Q s.fields t) s.levels with
  | none => rfl
  | some loc =>
    obtain ⟨a,own,cls,_,box,_⟩ := read_location Q _ _ _ _ _ _ _ _ (typed_rows h t) loc atBox
    have mem := (location_found Q (2^K) K t.val p.val cl _ _ atBox).1
    have ⟨member,_,contents⟩ := h.contents loc.1 mem _ (Nat.mod_lt _ (BackupAddresses.chunks_pos ..)) _ box
    rw [cls] at member
    have eq : (s.slot a.key).val=p.val := (congrArg Item.owner contents).symm.trans own
    exact (no _ member (Fin.ext eq)).elim

theorem find_read (h : Good Q code base home fp s) (t p : Fin (2^K)) (k : Key w) (cls : ℕ)
    (known : s.tab p=some k) (loc : Location)
    (ok : locate Q (2^K) K t.val p.val cls (rows Q s.fields t) s.levels=some loc) :
    loc.2.2=(item s (k,cls)).head ∧
      Runs (getCopy (2^K) t.val loc) (rows Q s.fields t) (item s (k,cls)).words (rows Q s.fields t) (2^K) := by
  obtain ⟨a,own,cl,header,box,reads⟩ := read_location Q _ _ _ _ _ _ _ _ (typed_rows h t) loc ok
  have mem := (location_found Q (2^K) K t.val p.val cls _ _ ok).1
  obtain ⟨name,_,content⟩ := h.contents loc.1 mem _ (Nat.mod_lt _ (BackupAddresses.chunks_pos ..)) _ box
  have place : s.slot a.key=p := Fin.ext ((congrArg Item.owner content).symm.trans own)
  have eq : a.key=k := Option.some.inj ((h.atSlot a.key (key_mem name)).symm.trans (place ▸ known))
  rw [cl,eq] at content
  exact ⟨header.trans (congrArg Item.head content),content ▸ reads⟩

def hint {K w : ℕ} (s : State K w) (t : Fin (2^K)) (k : Key w) : List (ℕ × Record) → Option ℕ
  | [] => none
  | (d,r)::tail => if s.tab (shift t d)=some k then some d else hint s t k tail

theorem identify_entries (h : Good Q code base home fp s) (k : Key w) (cand : List (ℕ × Record))
    (valid : ∀ d r, (d,r)∈cand → s.fields.entries (shift (home k) d)=some r) :
    let t := home k
    let rs := rows Q s.fields t
    Runs (identify Q (2^K) K t.val s.levels k cand) rs (hint s t k cand) rs (2^K) := by
  let t := home k
  let rs := rows Q s.fields t
  induction cand with
  | nil => exact pure_ok _ _ _
  | cons v cand ih =>
    obtain ⟨d,r⟩ := v
    let p := shift t d
    have entry : s.fields.entries p=some r := valid d r (by simp)
    have has := h.directory.paired p
    rw [entry] at has
    obtain ⟨y,atp⟩ := Option.isSome_iff_exists.mp has
    obtain ⟨member,_,_,_⟩ := h.current p y atp r entry
    have tail := ih (fun i z mem => valid i z (by simp [mem]))
    change Runs (identify _ _ _ _ _ _ (_::_)) rs _ rs _
    unfold identify
    have id : ((t.val+d)%(2^K))=p.val := rfl
    rw [id]
    apply bind_ok (find_run Q _ K t.val p.val r.cls rs s.levels (by positivity) (len ..))
    cases loc : locate Q (2^K) K t.val p.val r.cls rs s.levels with
    | none =>
      have different : y≠k := by
        rintro rfl
        have real := locate_real h y r.cls member
        rw [LayoutState.same_slot h atp] at real
        change (locate Q (2^K) K t.val p.val r.cls rs s.levels).isSome at real
        rw [loc] at real; contradiction
      simpa [hint,show s.tab (shift (home k) d)≠some k from fun he => different (Option.some.inj (atp.symm.trans he))] using tail
    | some location =>
      obtain ⟨head,read⟩ := find_read h t p y r.cls atp location loc
      apply bind_ok read
      by_cases eq : y=k
      · subst k
        have ys : s.tab (shift (home y) d)=some y := atp
        simp only [head,words_key,item,hint,ys,if_true,reduceCtorEq,decide_true]
        exact pure_ok _ _ _
      · have ne : y.val≠k.val := fun e => eq (Subtype.ext e)
        have ns : s.tab (shift (home k) d)≠some k := fun e => eq (Option.some.inj (atp.symm.trans e))
        simpa [head,words_key,item,hint,ne,ns] using tail

theorem hint_some (s : State K w) (t : Fin (2^K)) (k : Key w) (cand : List (ℕ×Record)) (d : ℕ) :
    hint s t k cand=some d → ∃ r,(d,r)∈cand ∧ s.tab (shift t d)=some k := by
  induction cand with
  | nil => simp [hint]
  | cons x xs ih =>
    obtain ⟨i,r⟩ := x
    by_cases yes : s.tab (shift t i)=some k
    · intro h; simp [hint,yes] at h; subst d; exact ⟨r,by simp,yes⟩
    · intro h
      obtain ⟨a,mem,slot⟩ := ih (by simpa [hint,yes] using h)
      exact ⟨a,by simp [mem],slot⟩

theorem hint_exists (s : State K w) (t : Fin (2^K)) (k : Key w) (cand : List (ℕ×Record))
    (yes : ∃ d r,(d,r)∈cand ∧ s.tab (shift t d)=some k) : (hint s t k cand).isSome := by
  induction cand with
  | nil => simp at yes
  | cons a xs ih =>
    obtain ⟨i,r⟩ := a
    by_cases found : s.tab (shift t i)=some k
    · simp [hint,found]
    · simp only [hint,if_neg found]; apply ih
      obtain ⟨j,v,mem,ok⟩ := yes
      rcases List.mem_cons.mp mem with eq|rest
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; contradiction
      · exact ⟨_,_,rest,ok⟩

theorem require_slot (h : Good Q code base home fp s) (k : Key w) (space : (CopyPool.keys s.pool).card < 2^K)
    (pos : 0 < Q) (bits : Q^11 ≤ 2^w) :
    let t := home k
    let gap := DirectoryAccess.first s.tab t
    let cand := candidates Q (fp k) (rows Q s.fields t) 0 gap
    let off := if k∈CopyPool.keys s.pool then cdist t (s.slot k) else gap
    (hint s t k cand).or (some gap)=some off ∧ off < 2^K ∧
      (k∈CopyPool.keys s.pool → shift t off=s.slot k) ∧ (k∉CopyPool.keys s.pool → s.tab (shift t off)=none) := by
  let t := home k
  let g := DirectoryAccess.first s.tab t
  let cand := candidates Q (fp k) (rows Q s.fields t) 0 g
  obtain ⟨lt,hole,_⟩ := first_empty h.directory.placed space t
  change g < 2^K at lt
  change s.tab (shift t g)=none at hole
  dsimp only
  by_cases present : k∈CopyPool.keys s.pool
  · simp only [if_pos present]
    have atp := h.atSlot k present
    have someR := h.directory.paired (s.slot k)
    rw [atp] at someR
    obtain ⟨r,rec⟩ := Option.isSome_iff_exists.mp someR.symm
    have hit := DirectoryAccess.actual_candidate Q home fp s.fields _ _ h.directory space k atp rec pos bits h.headers
    obtain ⟨d,yes⟩ := Option.isSome_iff_exists.mp (hint_exists s t k cand ⟨_,r,hit,by simpa only [t,shift_distance] using atp⟩)
    obtain ⟨v,member,atd⟩ := hint_some s t k cand d yes
    have hd := (DirectoryAccess.appears _ _ _ _ _ _ _).1 member
    have bound : d < 2^K := (by simpa only [Nat.zero_add] using hd.2.1 : d < g).trans lt
    have where_ := h.directory.placed.unique k _ _ atd atp
    have dist : d=cdist t (s.slot k) := by simpa only [distance_shift t d bound] using congrArg (cdist t) where_
    exact ⟨by change (hint s t k cand).or _=_; rw [yes,dist]; rfl,distance_lt ..,fun _ => shift_distance ..,fun neg => (neg present).elim⟩
  · simp only [if_neg present]
    have none : hint s t k cand=none := by
      cases r : hint s t k cand with
      | none => rfl
      | some d => obtain ⟨v,_,slot⟩ := hint_some _ _ _ _ _ r; exact (present ((h.directory.placed.support k).2 ⟨_,slot⟩)).elim
    exact ⟨by change (hint s t k cand).or _=_; rw [none]; rfl,lt,fun yes => (present yes).elim,fun _ => hole⟩

end CatalanHashing.Dynamic.LayoutLookup

namespace CatalanHashing.Dynamic.LayoutBounds
open BufferImage BufferWords LayoutState BufferAction BackupBudget LowLoadTrace PhysicalPrimary PrimaryRanks
open PrimaryVersions CopyPool BackupContents

def SymbolOK (Q : ℕ) (x : Symbol) : Prop := x.owner < Q ∧ x.cls < Q ∧ x.index < Q
def RecordOK (Q : ℕ) (r : Record) : Prop := r.fingerprint < Q ∧ r.cls < Q ∧ r.keyLength < Q ∧ r.valueLength < Q ∧ r.extent < Q

theorem fields_ok {Q : ℕ} (h : Headers) (pos : 1 < Q) :
    (∀ a∈h.fields,a < Q) ↔ (∀ x,h.symbol=some x → SymbolOK Q x) ∧ (∀ r,h.entry=some r → RecordOK Q r) := by
  obtain ⟨s,r⟩ := h
  have z : 0 < Q := by omega
  cases s <;> cases r <;> simp [Headers.fields,SymbolOK,RecordOK,pos,z]
  all_goals grind [Bool.toNat_le]

theorem entry_small {K w Q : ℕ} (s : Fields (2^K) w) (old : Small Q s) (one : 1 < Q)
    (p : Fin (2^K)) (r : Record) (ok : RecordOK Q r) : Small Q (putEntry s p (some r)) := by
  intro z
  apply (fields_ok _ one).2
  have split := (fields_ok _ one).1 (old z)
  refine ⟨split.1,?_⟩
  intro a ha
  by_cases eq : z=p
  · subst z; simp [hdr,putEntry] at ha; simpa [←ha] using ok
  · exact split.2 a (by simpa [hdr,putEntry,Function.update_of_ne eq] using ha)

theorem install_small {K w Q : ℕ} (s : Fields (2^K) w) (old : Small Q s) (one : 1 < Q)
    (t : Fin (2^K)) (id c en : ℕ) (xs : List (Word w)) (hi : id < Q) (hc : c < Q) (fit : xs.length ≤ Q)
    (stop : ∀ j < en,count (mask s t id c) j < xs.length) : Small Q (install s t id c en xs) := by
  intro z
  apply (fields_ok _ one).2
  have split := (fields_ok _ one).1 (old z)
  refine ⟨?_,split.2⟩
  intro sym has
  by_cases yes : cdist t z < en ∧ avail s id c z=true
  · simp [hdr,install,yes] at has
    subst sym; exact ⟨hi,hc,(stop _ yes.1).trans_le fit⟩
  · exact split.1 sym (by simpa [hdr,install,yes] using has)

theorem installed_ids {G w : ℕ} (s : Fields G w) (old : ownersFit s) (t : Fin G) (id c en : ℕ)
    (xs : List (Word w)) (hi : id < G) : ownersFit (install s t id c en xs) := by
  intro p y a h
  by_cases yes : cdist t p < en ∧ avail s id c p=true
  · simp [install,yes] at h; obtain ⟨rfl,_⟩ := h; exact hi
  · exact old _ _ _ (by simpa [install,yes] using h)

structure Setup (N K T w : ℕ) : Prop where
  threshold : 0 < T
  groups : 64*T ≤ 2^K
  fits : 2^K ≤ N
  wide : N^64 ≤ 2^w

theorem large {N K T w : ℕ} (p : Setup N K T w) : 64 ≤ N := by have := p.threshold; have := p.groups; have := p.fits; omega
theorem radix {N K T w : ℕ} (p : Setup N K T w) : 1 < fieldRadix N ∧ N < fieldRadix N ∧ fieldRadix N^11 ≤ 2^w := by
  exact ⟨by unfold fieldRadix; omega,by unfold fieldRadix; omega,width_room (large p) p.wide⟩
theorem dim_field {N K T w : ℕ} (p : Setup N K T w) (c : ℕ) (afford : 2^c ≤ T) : 2*dim c ≤ 2^w := by
  have h := p.groups; have hf := p.fits; have hw := p.wide
  have ne : 0 < N := by have := large p; omega
  have grow : N ≤ N^64 := by simpa using Nat.pow_le_pow_right ne (by decide : 1 ≤ 64)
  unfold dim; rw [pow_succ]; omega

theorem afford {w : ℕ} (S : Finset (Name w)) (x : Name w) (mem : x∈S) : 2^x.2 ≤ mass S :=
  Finset.single_le_sum (f:=fun z : Name w => 2^z.2) (fun _ _ => Nat.zero_le _) mem

theorem serialization {N K T w : ℕ} (setup : Setup N K T w) {Q : ℕ} {s : State K w}
    {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    (h : Good Q code base home fp s) :
    (BackupLevels.serialize (w:=w) s.levels).length ≤ globalAllowance N 8 ∧
      BackupLevels.parse (BackupLevels.serialize (w:=w) s.levels)=s.levels := by
  have idx (l : BackupLevels.Level) (mem : l∈s.levels) : l.cls ≤ K ∧ l.level ≤ K := by
    have f := h.fit l mem
    have sub := (h.shape l.cls).fields l (List.mem_filter.mpr ⟨mem,by simp⟩)
    have bnd := depth0_le K base l.cls
    omega
  have uniq : (s.levels.map (fun l => (l.cls,l.level))).Nodup := by
    have nd : s.levels.Nodup := by
      apply List.nodup_iff_count_le_one.mpr
      intro a
      have ch := ClassPlan.indices_nodup (h.shape a.cls)
      have cc := List.nodup_iff_count_le_one.mp ch a.level
      have incr := List.count_le_count_map (f:=BackupLevels.Level.level) (x:=a) (l:=AllocationPlan.project a.cls s.levels)
      exact (by simpa [AllocationPlan.project] using incr : s.levels.count a ≤ _).trans cc
    exact nd.map_on (fun a ha b hb eq => BackupInvariant.unique_labels h.shape ha hb eq)
  have g : 2^K < 2^w := by
    have lg := large setup
    have grow : N^2 ≤ N^64 := Nat.pow_le_pow_right (by omega) (by decide)
    have fits := setup.fits; have hw := setup.wide; nlinarith
  refine ⟨level_slots setup.fits setup.wide (large setup) _ uniq idx,BackupLevels.parse_serialize _ ?_⟩
  intro l mem a ha
  have ix := idx l mem
  have depth := h.fit l mem
  have hi := h.tree.phases l mem
  have levelUsed := (h.shape l.cls).fields l (List.mem_filter.mpr ⟨mem,by simp⟩)
  have ksmall : K < 2^K := Nat.lt_pow_self (by decide : 1 < 2)
  have st : l.stride ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
  have chunks : l.chunks K ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> omega

end CatalanHashing.Dynamic.LayoutBounds

namespace CatalanHashing.Dynamic.PayloadRead
open LayoutState LayoutBounds LayoutLookup BufferImage BufferWords BufferAction BufferPass LowLoadAccess LowLoadReads
open BackupLevels BackupContents PrimaryCopies LowLoadTrace

def extra {w : ℕ} (Q G K t id cls : ℕ) (ls : List Level) (fromPrimary : Option (List (Word w))) : M w (Option (List (Word w))) :=
  match fromPrimary with
  | some xs => pure (some xs)
  | none => do
    let loc ← findCopy Q G K t id cls ls
    match loc with
    | none => pure none
    | some c => return some (←getCopy G t c)

theorem read {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (goodCode : GoodCode code)
    (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s : State K w)
    (h : Good (fieldRadix N) code base home fp s) (volume : CopyPool.mass s.pool ≤ T)
    (k y : Key w) (p : Fin (2^K)) (r : Record) (owns : s.tab p=some y) (rec : s.fields.entries p=some r) :
    let Q := fieldRadix N
    let t := home k
    let rs := rows Q s.fields t
    ∃ primary found : Option (List (Word w)),
      Runs (recoverPrimary code Q p.val r.cls r.extent) rs primary rs (2^K) ∧
      Runs (extra Q (2^K) K t.val p.val r.cls s.levels primary) rs found rs (2^K) ∧
      (∀ xs,found=some xs → xs.take r.keyLength=y.val ∧ (xs.drop r.keyLength).take r.valueLength=s.value (y,r.cls)) ∧
      (y=k → found.isSome) ∧ (primary=none → ∀ xs,found=some xs → xs=(item s (y,r.cls)).words) := by
  let Q := fieldRadix N
  let t := home k
  let rs := rows Q s.fields t
  let x := (y,r.cls)
  have rad := radix setup
  obtain ⟨stored,kl,vl,ex⟩ := h.current p y owns r rec
  have cert := h.certified x stored
  have id := same_slot h owns
  have extent : r.extent ≤ 2^K := ex ▸ cert.1.bounded
  let prim := result code Q p.val r.cls r.extent rs
  have getp : Runs (recoverPrimary code Q p.val r.cls r.extent) rs prim rs (2^K) :=
    weaken (recover code Q p.val r.cls r.extent rs (by simpa [rs,len] using extent)) extent
  have dimOK := dim_field setup r.cls ((afford s.pool x stored).trans volume)
  have typed := decode_ok Q code s.fields (s.ver x) (home y) t (s.slot y).val r.cls r.extent (item s x).words extent cert
    goodCode dimOK (by omega : 0 < Q) rad.2.2 h.headers
  rw [id] at typed
  have paddedData := padded r.cls (item s x) (copy_cap h x stored).le
  have rawData (xs : List (Word w)) (eq : xs=(item s x).words) :
      xs.take r.keyLength=y.val ∧ (xs.drop r.keyLength).take r.valueLength=s.value (y,r.cls) := by
    subst xs; rw [kl,vl]; exact ⟨words_key (item s x),words_value (item s x)⟩
  cases eq : prim with
  | some xs =>
    have exactWords : xs=List.ofFn (input r.cls (item s x).words) := by
      change prim= _ at typed
      rw [eq] at typed
      split at typed
      next => contradiction
      next => exact Option.some.inj typed
    refine ⟨some xs,some xs,eq ▸ getp,pure_ok _ _ _,?_,by simp,by simp⟩
    rintro v hv; cases hv
    rw [exactWords,kl,vl]; exact paddedData
  | none =>
    have search := find_run Q (2^K) K t.val p.val r.cls rs s.levels (by positivity) (len ..)
    cases loc : locate Q (2^K) K t.val p.val r.cls rs s.levels with
    | none =>
      have different : y≠k := by
        rintro rfl
        have complete := locate_real h y r.cls stored
        rw [id] at complete
        change (locate Q (2^K) K t.val p.val r.cls rs s.levels).isSome at complete
        rw [loc] at complete; contradiction
      refine ⟨none,none,eq ▸ getp,?_,by simp,fun same => (different same).elim,by simp⟩
      exact bind_ok (loc ▸ search) (pure_ok _ _ _)
    | some location =>
      have read := (find_read h t p y r.cls owns location loc).2
      refine ⟨none,some (item s x).words,eq ▸ getp,?_,?_,by simp,by simp [x]⟩
      · unfold extra
        apply bind_ok (loc ▸ search)
        exact bind_ok read (pure_ok (some (item s x).words) rs _)
      · intro xs same; exact rawData xs (Option.some.inj same).symm

end CatalanHashing.Dynamic.PayloadRead

namespace CatalanHashing.Dynamic.LayoutMaintenance
open LayoutState LayoutLookup LayoutBounds BufferImage BufferWords BufferAction BufferPass LowLoadAccess PrimaryCopies PhysicalPrimary
open PrimaryVersions LowLoadTrace BackupContents CopyPool

variable {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ} {s : State K w}

def edit (s : State K w) (f : Fields (2^K) w) (vs : Name w → Version (2^K) (Word w)) : State K w :=
  {s with fields:=f,ver:=vs}

def number (s : State K w) (x : Name w) := rank (2^K) x.2 (s.slot x.1).val

theorem id_unique (h : Good Q code base home fp s) {k y : Key w} (a : k∈CopyPool.keys s.pool)
    (b : y∈CopyPool.keys s.pool) (eq : s.slot k=s.slot y) : k=y :=
  Option.some.inj ((h.atSlot k a).symm.trans (eq ▸ h.atSlot y b))

theorem number_unique (h : Good Q code base home fp s) {x y : Name w} (a : x∈s.pool) (b : y∈s.pool)
    (eq : number s x=number s y) : x=y := by
  obtain ⟨cl,sl⟩ := (rank_unique (s.slot x.1).isLt (s.slot y.1).isLt).1 eq
  have same := id_unique h (key_mem (k:=x.1) (c:=x.2) a) (key_mem (k:=y.1) (c:=y.2) b) (Fin.ext sl)
  exact Prod.ext same cl

theorem retag (h : Good Q code base home fp s) (p : Fin (2^K)) (old new : Record)
    (atp : s.fields.entries p=some old) (tag : new.fingerprint=old.fingerprint) (f : Fields (2^K) w)
    (eq : f.entries=Function.update s.fields.entries p (some new)) :
    DirectoryAccess.Good home fp f (CopyPool.keys s.pool) s.tab := by
  refine ⟨h.directory.placed,?_,?_⟩
  · intro z
    by_cases same : z=p
    · subst z; simpa only [eq,Function.update_self,atp,Option.isSome_some] using h.directory.paired p
    · simpa only [eq,Function.update_of_ne same] using h.directory.paired z
  · intro z k owner r record
    by_cases same : z=p
    · subst z; rw [eq,Function.update_self,Option.some.injEq] at record
      exact record ▸ tag.trans (h.directory.tag _ _ owner _ atp)
    · exact h.directory.tag z k owner r (by simpa only [eq,Function.update_of_ne same] using record)

theorem image_valid (h : Good Q code base home fp s) (f : Fields (2^K) w) (vs : Name w → Version (2^K) (Word w))
    (headers : Small Q f) (ids : ownersFit f) (dir : DirectoryAccess.Good home fp f (CopyPool.keys s.pool) s.tab)
    (current : ∀ p k,s.tab p=some k → ∀ r,f.entries p=some r →
      (k,r.cls)∈s.pool ∧ r.keyLength=k.val.length ∧ r.valueLength=(s.value (k,r.cls)).length ∧ r.extent=(vs (k,r.cls)).finish)
    (cert : ∀ x∈s.pool,Certified code f (vs x) (home x.1) (s.slot x.1).val x.2 (item s x).words)
    (owns : ∀ p b,abstract f p=some b → ∃ x∈s.pool,b.owner=number s x) (back : f.backing=s.fields.backing) :
    Good Q code base home fp (edit s f vs) :=
  ⟨h.shape,h.tree,h.fit,headers,ids,dir,h.atSlot,current,cert,owns,h.sizes,BackupInvariant.congr_image h.physical back,
    h.parking,h.counts,h.membership,h.contents,h.outside⟩

theorem erased (h : Good Q code base home fp s) (one : 1 < Q) (space : Q^11 ≤ 2^w)
    (k : Key w) (d : ℕ) (hd : d < 2^K) (r : Record) (owner : s.tab (shift (home k) d)=some k)
    (atp : s.fields.entries (shift (home k) d)=some r) :
    let p := shift (home k) d
    let v := {r with live:=false}
    let f := putEntry s.fields p (some v)
    let s' := edit s f s.ver
    Runs (setHeaders Q d (fun h => {h with entry:=some v})) (rows Q s.fields (home k)) () (rows Q f (home k)) (2^K) ∧
      Good Q code base home fp s' ∧ logical s'=Function.update (logical s) k none := by
  let p := shift (home k) d
  let v := {r with live:=false}
  let f := putEntry s.fields p (some v)
  have num := (fields_ok _ one).1 (h.headers p) |>.2 r atp
  have valid := image_valid h f s.ver (entry_small s.fields h.headers one p v num) h.ids
    (retag h p r v atp rfl f rfl) (by
      intro z y oz rec read
      by_cases eq : z=p
      · subst z
        change (Function.update s.fields.entries p (some v)) p=some rec at read
        rw [Function.update_self,Option.some.injEq] at read
        subst rec; exact h.current p y oz r atp
      · exact h.current z y oz rec (by simpa only [f,putEntry,Function.update_of_ne eq] using read))
    h.certified h.owns rfl
  refine ⟨change_entry Q s.fields _ d _ hd hd v (by omega) space h.headers,valid,?_⟩
  funext y
  have present := (h.directory.placed.support k).2 ⟨p,owner⟩
  by_cases eq : y=k
  · subst y; simp [logical,edit,f,putEntry,LayoutState.same_slot h owner,present,v]
  · by_cases py : y∈CopyPool.keys s.pool
    · have ne : s.slot y≠p := fun same => eq (id_unique h py present (same.trans (LayoutState.same_slot h owner).symm))
      change s.slot y≠shift (home k) d at ne
      simp [logical,edit,f,putEntry,py,eq,ne,Function.update_of_ne]
    · simp [logical,edit,py,eq,Function.update_of_ne]

end CatalanHashing.Dynamic.LayoutMaintenance

namespace CatalanHashing.Dynamic.LayoutRefresh
open LayoutState LayoutLookup LayoutBounds LayoutMaintenance BufferImage BufferWords BufferAction BufferPass LowLoadAccess
open PrimaryCopies PhysicalPrimary PrimaryVersions LowLoadTrace BackupContents CopyPool

theorem paint_owner {G w : ℕ} (s : Fields G w) (t : Fin G) (p : Fin G) (c en : ℕ) (xs : List (Word w))
    (ids : ownersFit s) (z : Fin G) (b : CellData (Word w))
    (seen : abstract (install s t p.val c en xs) z=some b) : b.owner=rank G c p.val ∨ abstract s z=some b := by
  rw [installed_model s t p.val c en xs ids p.isLt] at seen
  unfold paint at seen
  split at seen
  next yes => exact Or.inl (congrArg CellData.owner (Option.some.inj seen)).symm
  next no => exact Or.inr seen

theorem refreshed {N K T w : ℕ} (setup : Setup N K T w) {code : Codebook w} {base : ℕ→ℕ}
    {home : Key w→Fin (2^K)} {fp : Key w→ℕ} {s : State K w} (h : Good (fieldRadix N) code base home fp s)
    (volume : mass s.pool ≤ T) (k : Key w) (d : ℕ) (hd : d < 2^K) (r : Record)
    (owner : s.tab (shift (home k) d)=some k) (record : s.fields.entries (shift (home k) d)=some r) :
    let Q := fieldRadix N
    let t := home k
    let p := shift t d
    let x := (k,r.cls)
    ∃ en ≤ 2^K, let sy := symbols code r.cls (item s x).words
      let painted := install s.fields t p.val r.cls en sy
      let f := putEntry painted p (some {r with extent:=en})
      let vs := Function.update s.ver x (version s.fields t p.val r.cls en sy)
      let after := edit s f vs
      Runs (inflate code Q (2^K) p.val r.cls (item s x).words) (rows Q s.fields t) (some en) (rows Q painted t) en ∧
      Runs (setHeaders Q d (fun z => {z with entry:=some {r with extent:=en}})) (rows Q painted t) ()
        (rows Q f t) (d+1) ∧ Good Q code base home fp after ∧ logical after=logical s := by
  let Q := fieldRadix N
  let t := home k
  let p := shift t d
  let x := (k,r.cls)
  let sy := symbols code r.cls (item s x).words
  obtain ⟨stored,kl,vl,ex⟩ := h.current _ k owner r record
  have id : s.slot k=p := same_slot h owner
  have before := h.certified x stored
  change Certified code _ _ t (s.slot k).val r.cls _ at before
  rw [id] at before
  have pay : 2^r.cls ≤ T := (afford s.pool x stored).trans volume
  obtain ⟨one,nb,space⟩ := radix setup
  have room := primary_room h p.val r.cls T t volume pay setup.groups
  have pos : 0 < Q := by omega
  obtain ⟨en,le,run,cert,others⟩ := build Q code s.fields t p.val r.cls (item s x).words pos space
    h.headers h.ids p.isLt room (Or.inr ⟨_,_,before⟩)
  let painted := install s.fields t p.val r.cls en sy
  let v := version s.fields t p.val r.cls en sy
  let updated := {r with extent:=en}
  let f := putEntry painted p (some updated)
  let vs := Function.update s.ver x v
  have sizeSy : sy.length=2*dim r.cls := by simp [sy,symbols]
  have bounds := (fields_ok _ one).1 (h.headers p) |>.2 r record
  have group_bound : 2^K < Q := setup.fits.trans_lt nb
  have lenSy : sy.length ≤ Q := by
    rw [sizeSy]; unfold dim; rw [pow_succ]; have := setup.groups; omega
  have headFit : Small Q painted := install_small s.fields h.headers one _ _ _ _ sy
    (p.isLt.trans group_bound) bounds.2.1 lenSy cert.1.oldStart
  have recFit : RecordOK Q updated := ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,le.trans_lt group_bound⟩
  have headers := entry_small painted headFit one p updated recFit
  have ownId : LayoutMaintenance.number s x=rank (2^K) r.cls p.val := by simp only [LayoutMaintenance.number,x,id]
  refine ⟨en,le,run,change_entry Q painted t d _ hd (by omega) updated pos space headFit,?_,?_⟩
  · apply image_valid h f vs headers (installed_ids s.fields h.ids t p.val r.cls en sy p.isLt)
      (retag h p r updated record rfl f rfl)
    · intro z y oz a read
      by_cases where_ : z=p
      · subst z
        have ys : y=k := Option.some.inj (oz.symm.trans owner)
        change Function.update s.fields.entries p (some updated) p=some a at read
        rw [Function.update_self,Option.some.injEq] at read
        subst y a
        exact ⟨stored,kl,vl,by change en=(Function.update s.ver x v x).finish; rw [Function.update_self]; rfl⟩
      · change Function.update s.fields.entries p (some updated) z=some a at read
        rw [Function.update_of_ne where_] at read
        obtain ⟨mem,key,val,ends⟩ := h.current _ _ oz _ read
        have ne : (y,a.cls)≠x := by
          intro eq
          have yk : y=k := congrArg Prod.fst eq
          subst y
          exact where_ ((same_slot h oz).symm.trans id)
        exact ⟨mem,key,val,by simpa only [vs,Function.update_of_ne ne] using ends⟩
    · intro y mem
      by_cases eq : y=x
      · subst y
        change Certified code f (Function.update s.ver x v x) t (s.slot k).val r.cls _
        rw [Function.update_self,id]; exact cert
      · rw [show vs y=s.ver y from Function.update_of_ne eq ..]
        have saved := h.certified y mem
        have ne : (s.ver y).key≠rank (2^K) r.cls p.val := by
          rw [saved.2.2.1,← ownId]; exact fun e => eq (number_unique h mem stored e)
        exact ⟨others _ saved.1 ne,saved.2⟩
    · intro z b read
      rcases paint_owner s.fields t p r.cls en sy h.ids z b read with own|old
      · exact ⟨x,stored,own.trans ownId.symm⟩
      · exact h.owns z b old
    · rfl
  · funext y
    by_cases py : y∈CopyPool.keys s.pool
    · by_cases eq : s.slot y=p
      · change (if y∈CopyPool.keys s.pool then _ else _)=_
        simp [logical,edit,f,putEntry,painted,install,py,eq,record,updated,p,t] 
      · simp only [logical,edit,py,if_true]
        change (Function.update s.fields.entries p (some updated) (s.slot y)).bind _=_
        rw [Function.update_of_ne eq]
    · simp [logical,edit,py]

end CatalanHashing.Dynamic.LayoutRefresh

namespace CatalanHashing.Dynamic.QueryKernel
open LayoutState LayoutLookup LayoutBounds LayoutMaintenance BufferImage BufferWords BufferAction BufferPass LowLoadAccess
open ExactLookup LayoutRefresh PrimaryCopies PhysicalPrimary LowLoadTrace BackupContents CopyPool

def answerOn {K w : ℕ} (s : State K w) (k : Key w) (t : Fin (2^K)) : List (ℕ×Record) → Answer w
  | [] => none
  | (d,r)::tail => if r.live ∧ s.tab (shift t d)=some k then some (s.value (k,r.cls)) else answerOn s k t tail

def afterRead {w : ℕ} (f : Key w→Answer w) (k : Key w) (del : Bool) (v : Answer w) :=
  if del && v.isSome then Function.update f k none else f

theorem answer_of_owner {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)}
    {fp : Key w→ℕ} {s : State K w} (h : Good Q code base home fp s) (k : Key w) (cand : List (ℕ×Record))
    (records : ∀ d r,(d,r)∈cand → s.fields.entries (shift (home k) d)=some r)
    (includes : ∀ r,s.fields.entries (s.slot k)=some r → k∈keys s.pool → ∃ d,(d,r)∈cand ∧ shift (home k) d=s.slot k) :
    answerOn s k (home k) cand=logical s k := by
  have characterize (xs : List (ℕ×Record)) (v : Value w)
      (valid : ∀ d r,(d,r)∈xs → s.fields.entries (shift (home k) d)=some r) :
      answerOn s k (home k) xs=some v ↔ ∃ d r,(d,r)∈xs ∧ r.live ∧ s.tab (shift (home k) d)=some k ∧ s.value (k,r.cls)=v := by
    induction xs with
    | nil => simp [answerOn]
    | cons a tail ih =>
      obtain ⟨d,r⟩ := a
      specialize ih (fun j b hb => valid j b (by simp [hb]))
      by_cases yes : r.live ∧ s.tab (shift (home k) d)=some k
      · simp only [answerOn,if_pos yes,Option.some.injEq]
        refine ⟨fun eq => ⟨d,r,by simp,yes.1,yes.2,eq⟩,?_⟩
        rintro ⟨j,b,mem,_,own,val⟩
        have pr := valid d r (by simp)
        have pb := valid j b mem
        rw [←same_slot h yes.2] at pr
        rw [←same_slot h own] at pb
        have eq := Option.some.inj (pr.symm.trans pb)
        simpa [eq] using val
      · rw [answerOn,if_neg yes,ih]
        constructor
        · rintro ⟨j,b,mem,live,own,val⟩; exact ⟨_,_,List.mem_cons_of_mem _ mem,live,own,val⟩
        · rintro ⟨j,b,mem,live,own,val⟩
          rcases List.mem_cons.mp mem with eq|old
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact (yes ⟨live,own⟩).elim
          · exact ⟨_,_,old,live,own,val⟩
  apply Option.ext
  intro v
  change answerOn s k (home k) cand=some v ↔ logical s k=some v
  rw [characterize cand v records]
  constructor
  · rintro ⟨d,r,mem,live,own,val⟩
    have present := (h.directory.placed.support k).2 ⟨_,own⟩
    simp [logical,present,same_slot h own,records _ _ mem,live,val]
  · intro hit
    by_cases yes : k∈keys s.pool
    · cases rec : s.fields.entries (s.slot k) with
      | none => simp [logical,yes,rec] at hit
      | some r =>
        obtain ⟨d,mem,where_⟩ := includes r rec yes
        by_cases live : r.live
        · exact ⟨d,r,mem,live,where_ ▸ h.atSlot k yes,by simpa [logical,yes,rec,live] using hit⟩
        · simp [logical,yes,rec,live] at hit
    · simp [logical,yes] at hit

theorem complete {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code)
    (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s : State K w)
    (h : Good (fieldRadix N) code base home fp s) (volume : mass s.pool ≤ T) (k : Key w) (del : Bool)
    (ls : List (ℕ×Record))
    (valid : ∀ d r,(d,r)∈ls → d < 2^K ∧ s.fields.entries (shift (home k) d)=some r) :
    let Q := fieldRadix N
    let t := home k
    let ans := answerOn s k t ls
    ∃ f vs, let next := edit s f vs
      Runs (checkedLookup code Q (2^K) K t.val s.levels k del ls) (rows Q s.fields t) ans (rows Q f t) (2^K) ∧
      Good Q code base home fp next ∧ logical next=afterRead (logical s) k del ans := by
  let Q := fieldRadix N
  let t := home k
  let rs := rows Q s.fields t
  obtain ⟨one,_,space⟩ := radix setup
  induction ls with
  | nil => exact ⟨s.fields,s.ver,pure_ok _ _ _,h,by simp [answerOn,afterRead,edit]⟩
  | cons a tail ih =>
    obtain ⟨d,r⟩ := a
    let p := shift t d
    have ⟨hd,rec⟩ := valid d r (by simp)
    have tailProof := ih (fun j b mem => valid _ _ (by simp [mem]))
    obtain ⟨f,vs,tailRun,tailGood,tailAnswer⟩ := tailProof
    have owner := h.directory.paired p
    rw [show s.fields.entries p=some r from rec] at owner
    obtain ⟨y,oy⟩ := Option.isSome_iff_exists.mp owner
    by_cases live : r.live
    · obtain ⟨prim,found,reads,more,content,real,raw⟩ := PayloadRead.read setup code good base home fp s h volume k y p r oy rec
      have off : ((t.val+d)%2^K)=p.val := rfl
      by_cases eq : y=k
      · subst y
        have yes : r.live ∧ s.tab (shift (home k) d)=some k := ⟨live,oy⟩
        obtain ⟨xs,foundData⟩ := Option.isSome_iff_exists.mp (real rfl)
        obtain ⟨matchKey,matchVal⟩ := content xs foundData
        rw [foundData] at more
        simp only [answerOn,if_pos yes]
        cases del with
        | true =>
          obtain ⟨run,good',update⟩ := erased h one space k d hd r oy rec
          refine ⟨_,_,?_,good',update⟩
          unfold checkedLookup
          simp only [if_pos live,off]
          apply bind_ok reads
          apply bind_ok more
          simp only [matchKey,if_true]
          rw [matchVal]; exact bind_ok run (pure_ok _ _ _)
        | false =>
          cases hp : prim with
          | some decoded =>
            refine ⟨s.fields,s.ver,?_,h,rfl⟩
            unfold checkedLookup; simp only [if_pos live,off]
            apply bind_ok (hp ▸ reads)
            apply bind_ok (hp ▸ more)
            simp only [matchKey,if_true,Bool.false_eq_true,if_false,Option.isNone_some,matchVal]
            exact pure_ok _ _ _
          | none =>
            have correctWords := raw hp xs foundData
            obtain ⟨en,le,place,record,good',update⟩ := refreshed setup h volume k d hd r oy rec
            refine ⟨_,_,?_,good',update⟩
            unfold checkedLookup; simp only [if_pos live,off]
            apply bind_ok (hp ▸ reads)
            apply bind_ok (hp ▸ more)
            simp only [matchKey,if_true,Bool.false_eq_true,if_false,Option.isNone_none]
            rw [correctWords]
            apply bind_ok (weaken place le)
            apply bind_ok (pure_ok en _ _)
            apply bind_ok (weaken record (by omega))
            rw [correctWords] at matchVal
            rw [matchVal]; exact pure_ok _ _ _
      · have ne : y.val≠k.val := fun he => eq (Subtype.ext he)
        have no : ¬(r.live ∧ s.tab (shift (home k) d)=some k) := fun hh => eq (Option.some.inj (oy.symm.trans hh.2))
        simp only [answerOn,if_neg no]
        refine ⟨f,vs,?_,tailGood,tailAnswer⟩
        unfold checkedLookup; simp only [if_pos live,off]
        apply bind_ok reads; apply bind_ok more
        cases hh : found with
        | none => exact tailRun
        | some xs =>
          have mismatch : xs.take r.keyLength≠k.val := fun e => ne ((content xs hh).1.symm.trans e)
          simpa only [if_neg mismatch] using tailRun
    · have no : ¬(r.live ∧ s.tab (shift (home k) d)=some k) := fun hh => live hh.1
      refine ⟨f,vs,?_,tailGood,?_⟩
      · rw [checkedLookup,if_neg live,answerOn,if_neg no]; exact tailRun
      · simpa only [answerOn,if_neg no] using tailAnswer

end CatalanHashing.Dynamic.QueryKernel

namespace CatalanHashing.Dynamic.RunQuery
open LayoutState LayoutLookup LayoutBounds LayoutMaintenance BufferImage BufferWords BufferAction BufferPass LowLoadAccess
open QueryKernel ExactLookup LowLoadTrace BackupContents BackupLevels CopyPool WindowRouting BufferExecution ThreeLaneBuffer

def queryOp {w : ℕ} (k : Key w) (del : Bool) : Op w := if del then .delete k else .query k

theorem checked {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code)
    (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s : State K w)
    (h : Good (fieldRadix N) code base home fp s) (volume : mass s.pool ≤ T) (k : Key w) (del : Bool) :
    let Q := fieldRadix N
    let t := home k
    ∃ f vs, let s' := edit s f vs
      Runs (checkedInstructions code Q (2^K) K base (queryOp k del) (serialize s.levels) t.val (fp k))
        (rows Q s.fields t) (logical s k,s.levels) (rows Q f t) (2^K) ∧
      Good Q code base home fp s' ∧
        logical s'=(if del then Function.update (logical s) k none else logical s) := by
  let Q := fieldRadix N
  let t := home k
  let rs := rows Q s.fields t
  let gap := DirectoryAccess.first s.tab t
  let cand := candidates Q (fp k) rs 0 gap
  have ⟨one,_,space⟩ := radix setup
  have pos : 0 < Q := by omega
  have room := parameter_room s T volume setup.groups
  have lt : gap < 2^K := (DeletionLane.first_empty h.directory.placed room t).1
  have scan := weaken (DirectoryAccess.scan_dir Q home fp s.fields _ _ h.directory room k pos space h.headers)
    (show gap+1 ≤ 2^K by omega)
  have valid (d : ℕ) (r : Record) (mem : (d,r)∈cand) : d < 2^K ∧ s.fields.entries (shift t d)=some r := by
    obtain ⟨_,le,atd,_⟩ := (DirectoryAccess.appears Q (fp k) rs 0 gap d r).1 mem
    have bound : d < 2^K := (by simpa using le : d < gap).trans lt
    exact ⟨bound,(DirectoryAccess.entries Q s.fields t d bound pos space h.headers).symm.trans atd⟩
  have ans := answer_of_owner h k cand (fun d r mem => (valid _ _ mem).2) (by
    intro r rec was
    have id := h.atSlot k was
    exact ⟨_,DirectoryAccess.actual_candidate Q home fp s.fields _ _ h.directory room k id rec pos space h.headers,shift_distance ..⟩)
  obtain ⟨f,vs,run,ok,eq⟩ := complete setup code good base home fp s h volume k del cand valid
  rw [ans] at run eq
  refine ⟨f,vs,?_,ok,?_⟩
  · unfold checkedInstructions
    rw [(serialization setup h).2]
    cases del <;> apply bind_ok scan <;> exact bind_ok run (pure_ok _ _ _)
  · rw [eq]
    cases del with
    | false => rfl
    | true =>
      cases e : logical s k with
      | some x => rfl
      | none =>
        change logical s=Function.update (logical s) k none
        rw [←e,Function.update_eq_self]

end CatalanHashing.Dynamic.RunQuery

namespace CatalanHashing.Dynamic.ReserveGeometry
open BackupLevels ClassPlan VerifiedReserve AllocationPlan BackupInvariant
open LayoutState CopyPool

def grow (chosen a : Level) := if key a=key chosen then bump a else a

structure Change (K c : ℕ) (old more : List Level) (chosen : Level) : Prop where
  class_eq : chosen.cls=c
  chosen_mem : chosen∈more
  forward : ∀ a∈old,grow chosen a∈more
  backward : ∀ b∈more,(∃ a∈old,b=grow chosen a) ∨ (b=chosen ∧ b.used=1 ∧ ∀ a∈old,key a≠key chosen)

theorem planned {K c : ℕ} {base n : ℕ→ℕ} {ls more : List Level} {chosen : Level} (sh : ShapeAll K base n ls)
    (kind : Kind K c base ls more chosen) : Change K c ls more chosen := by
  cases kind with
  | @bump l tail head room =>
    have hl : l∈project c ls := by simp [head]
    have inList := (List.mem_filter.mp hl).1
    have cl := ((sh c).fields l hl).1
    have eq (a : Level) (ha : a∈ls) :
        (if a.cls=c ∧ a.level=l.level then ClassPlan.bump l else a)=grow (ClassPlan.bump l) a := by
      by_cases yes : a.cls=c ∧ a.level=l.level
      · have al := bump_geometry sh head a ha yes
        subst a; simp [grow,key,ClassPlan.bump,cl]
      · have no : key a≠key (ClassPlan.bump l) := by
          intro same; exact yes ⟨(congrArg Prod.fst same).trans cl,congrArg Prod.snd same⟩
        simp [grow,no,yes]
    have forward (a : Level) (ha : a∈ls) : grow (ClassPlan.bump l) a∈incLevels c l ls :=
      List.mem_map.mpr ⟨a,ha,eq a ha⟩
    refine ⟨cl,by simpa [grow,key,bump] using forward l inList,forward,?_⟩
    intro b hb
    obtain ⟨a,ha,atb⟩ := List.mem_map.mp hb
    exact Or.inl ⟨a,ha,atb.symm.trans (eq a ha)⟩
  | birth phase _ =>
    let new := newLevel K base c phase (project c ls)
    have fresh (a : Level) (ha : a∈ls) : key a≠key new := by
      intro eq
      have ac : a.cls=c := congrArg Prod.fst eq
      have al : a.level=nextNo (project c ls) := congrArg Prod.snd eq
      have member : a.level∈(project c ls).map Level.level :=
        List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,by simp [ac]⟩,rfl⟩
      rw [(sh c).indices,List.mem_reverse,List.mem_range,al,next_no (sh c)] at member
      omega
    change Change K c ls (new::ls) new
    refine ⟨rfl,List.mem_cons_self,?_,?_⟩
    · intro a ha; simpa [grow,fresh a ha] using List.mem_cons_of_mem new ha
    · intro b hb; rcases List.mem_cons.mp hb with eq|old
      · exact Or.inr ⟨eq,eq ▸ rfl,fresh⟩
      · exact Or.inl ⟨b,old,by simp [grow,fresh b old]⟩

theorem fit {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (sh : ShapeAll K base n ls)
    (budget : ∀ l∈ls,l.cls+3 ≤ K) (a : Level) (mem : a∈ls) : a.depth+a.cls+3 ≤ K := by
  have fields := (sh a.cls).fields a (List.mem_filter.mpr ⟨mem,by simp⟩)
  have b := budget a mem
  rw [fields.2.1]; unfold depthAt; omega

end CatalanHashing.Dynamic.ReserveGeometry

namespace CatalanHashing.Dynamic.ReserveFrame
open ReserveGeometry LayoutState CopyPool BackupLevels BackupContents BackupParking BackupInvariant
open BackupWrites BackupAddresses VerifiedReserve AllocationPlan ClassPlan DeletionLane

variable {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
  {code : BufferAction.Codebook w} {base : ℕ→ℕ}

structure Local (Q : ℕ) (home : Key w→Fin (2^K)) (s : State K w) (l : Level) : Prop where
  header : ∀ z < l.chunks K, BufferAction.Chunk.decode Q (s.fields.backing (address K l z 0))=(s.boxes l.cls l.level z).map Item.head
  room : ∀ z < l.chunks K,∀ a,s.boxes l.cls l.level z=some a → a.words.length < l.width
  data : ∀ z < l.chunks K,∀ a,s.boxes l.cls l.level z=some a → ∀ j (hj : j < a.words.length),
    (s.fields.backing (address K l z (j+1))).1=a.words[j]
  parking : Placed (fun k => chunkHome l K (home k).val) (levelKeys s.pool s.levelOf l) (occupants K s.boxes l)
  contents : ∀ z < l.chunks K,∀ a,s.boxes l.cls l.level z=some a →
    (a.key,l.cls)∈s.pool ∧ s.levelOf (a.key,l.cls)=l.level ∧ a=item s (a.key,l.cls)

theorem at_old (h : Good Q code base home fp s) (l : Level) (mem : l∈s.levels) : Local Q home s l :=
  ⟨h.physical.header l mem,h.physical.room l mem,h.physical.data l mem,h.parking l mem,h.contents l mem⟩

theorem transfer (l sel : Level) (ok : Local Q home s l) : Local Q home s (grow sel l) := by
  unfold grow; split
  · exact ⟨ok.header,ok.room,ok.data,ok.parking,ok.contents⟩
  · exact ok

theorem grow_id (l sel : Level) : key (grow sel l)=key l := by unfold grow; split <;> rfl
theorem grow_fields (l sel : Level) :
    (grow sel l).phase=l.phase ∧ (grow sel l).depth=l.depth ∧ (grow sel l).stride=l.stride := by
  unfold grow; split <;> exact ⟨rfl,rfl,rfl⟩
theorem grow_count (s : State K w) (l sel : Level) :
    levelKeys s.pool s.levelOf (grow sel l)=levelKeys s.pool s.levelOf l := by unfold grow; split <;> rfl

structure Prepared (Q : ℕ) (home : Key w→Fin (2^K)) (s : State K w) (ls : List Level) : Prop where
  physical : Physical Q K s.fields ls s.boxes
  local_data : ∀ l∈ls,Local Q home s l
  member : ∀ x∈s.pool,∃ l∈ls,l.cls=x.2 ∧ l.level=s.levelOf x
  outside : ∀ c j, (∀ l∈ls,l.cls≠c ∨ l.level≠j) → ∀ z,s.boxes c j z=none

theorem before (h : Good Q code base home fp s) : Prepared Q home s s.levels :=
  ⟨h.physical,at_old h,h.membership,h.outside⟩

theorem acquire (h : Good Q code base home fp s) {c : ℕ} {ls : List Level} {sel : Level}
    (step : Change K c s.levels ls sel) (tree : Tree K ls) (fit : ∀ l∈ls,l.depth+l.cls+3 ≤ K) :
    Prepared Q home s ls ∧ ∀ l∈ls,l.used=(levelKeys s.pool s.levelOf l).card+(if key l=key sel then 1 else 0) := by
  classical
  have absent {l : Level} (new : ∀ a∈s.levels,key a≠key l) : ∀ z,s.boxes l.cls l.level z=none := by
    apply h.outside
    intro a mem
    by_cases eq : a.cls=l.cls
    · exact Or.inr (fun same => new a mem (Prod.ext eq same))
    · exact Or.inl eq
  have noKeys {l : Level} (new : ∀ a∈s.levels,key a≠key l) : levelKeys s.pool s.levelOf l=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk; obtain ⟨x,member,_⟩ := Finset.mem_image.mp hk
    obtain ⟨hx,cx,jx⟩ := Finset.mem_filter.mp member
    obtain ⟨m,hm,mc,mj⟩ := h.membership x hx
    exact new m hm (Prod.ext (mc.trans cx) (mj.trans jx))
  have per (l : Level) (mem : l∈ls) : Local Q home s l := by
    rcases step.backward l mem with ⟨a,ha,rfl⟩|⟨rfl,_,new⟩
    · exact transfer _ _ (at_old h a ha)
    have clear := absent new
    constructor
    · intro z hz
      rw [clear,Option.map_none]
      apply h.physical.unused
      intro a ha phase
      let b := grow l a
      have inB : b∈ls := step.forward a ha
      have sh := grow_fields a l
      have ph : (address K l z 0).val%b.stride=b.phase := by simpa only [b,sh] using phase
      have addressIn := address_phase (z:=z) (j:=0) (by have := fit l mem; omega : l.depth+l.cls+2 ≤ K)
        (tree.phases _ mem) (by unfold Level.width; positivity)
      have equal := separated tree inB mem _ ph addressIn
      exact new a ha ((grow_id a l).symm.trans (congrArg key equal))
    · simp [clear]
    · simp [clear]
    · rw [noKeys new]
      have noOcc : occupants K s.boxes l=fun _ => none := by funext z; simp [occupants,clear]
      rw [noOcc]; exact empty_placed _
    · simp [clear]
  refine ⟨⟨⟨fun l hl => (per l hl).header,fun l hl => (per l hl).room,fun l hl => (per l hl).data,?_⟩,per,?_,?_⟩,?_⟩
  · intro p idle
    apply h.physical.unused; intro a ha
    have missed := idle _ (step.forward a ha)
    simpa only [(grow_fields a sel).2.2,(grow_fields a sel).1] using missed
  · intro x hx
    obtain ⟨a,ha,ac,aj⟩ := h.membership x hx
    refine ⟨_,step.forward a ha,((congrArg Prod.fst (grow_id a sel)).trans ac),((congrArg Prod.snd (grow_id a sel)).trans aj)⟩
  · intro c j absent z
    apply h.outside c j _ z; intro a ha
    have ne := absent _ (step.forward a ha)
    have cl : (grow sel a).cls=a.cls := congrArg Prod.fst (grow_id a sel)
    have jl : (grow sel a).level=a.level := congrArg Prod.snd (grow_id a sel)
    simpa only [cl,jl] using ne
  · intro l mem
    rcases step.backward l mem with ⟨a,ha,rfl⟩|⟨rfl,used,new⟩
    · rw [grow_count,grow_id,h.counts a ha]
      unfold grow; split <;> simp_all [bump]
    · rw [used,noKeys new]; simp

end CatalanHashing.Dynamic.ReserveFrame

namespace CatalanHashing.Dynamic.ChooseBackup
open ReserveGeometry ReserveFrame LayoutState LayoutMaintenance LayoutBounds LayoutLookup CopyPool
open BackupLevels BackupContents BackupParking BackupInvariant BackupWrites BackupAddresses VerifiedReserve AllocationPlan ClassPlan
open DeletionLane BufferAction BufferPass LowLoadAccess LowLoadReads BufferImage WindowCharges

variable {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
  {code : Codebook w} {base : ℕ→ℕ}

def Slot (s : State K w) (k : Key w) (p : Fin (2^K)) :=
  ∀ y∈keys s.pool,s.slot y=p ↔ y=k

theorem slot_ok (h : Good Q code base home fp s) (k : Key w) (p : Fin (2^K))
    (old : k∈keys s.pool → p=s.slot k) (new : k∉keys s.pool → s.tab p=none) : Slot s k p := by
  intro y hy
  constructor
  · intro eq
    by_cases has : k∈keys s.pool
    · exact id_unique h hy has (eq.trans (old has))
    · have atp := h.atSlot y hy
      rw [eq,new has] at atp; contradiction
  · rintro rfl; exact (old hy).symm

noncomputable def firstGap (home : Key w→Fin (2^K)) (s : State K w) (k : Key w) (l : Level) :=
  gap (fun u => occupants K s.boxes l u≠none) (chunkHome l K (home k).val)

def chunk (t : Fin (2^K)) (l : Level) (j : ℕ) := (t.val/l.span+j)%l.chunks K

noncomputable def select {w : ℕ} (Q G K t id c : ℕ) (base : ℕ→ℕ) (ls : List Level) (prev : Option Location) :
    M w (List Level × Level × ℕ) :=
  match prev with
  | some (l,j,_) => pure (ls,l,j)
  | none => do
    let (more,l) ← required (reserve K base c ls)
    match ←probe Q G t id l (l.chunks K) 0 with
    | .free j => pure (more,l,j)
    | _ => required none

structure Selection (Q : ℕ) (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (s : State K w) (k : Key w) (c : ℕ)
    (more : List Level) (l : Level) (j : ℕ) : Prop where
  class_eq : l.cls=c
  exists_level : l∈more
  tree : Tree K more
  shape : ShapeAll K base (CopyPool.count (insert (k,c) s.pool)) more
  fits : ∀ a∈more,a.depth+a.cls+3 ≤ K
  prepared : Prepared Q home s more
  counts : ∀ a∈more,a.used=(levelKeys s.pool s.levelOf a).card+(if (k,c)∉s.pool ∧ key a=key l then 1 else 0)
  reuse : (k,c)∈s.pool → s.levelOf (k,c)=l.level ∧
    occupants K s.boxes l (shift (chunkHome l K (home k).val) j)=some k
  fresh : (k,c)∉s.pool → j=firstGap home s k l

theorem free_probe (h : Good Q code base home fp s) {more : List Level} {sel : Level} (prep : Prepared Q home s more)
    (fit : ∀ l∈more,l.depth+l.cls+3 ≤ K) (tree : Tree K more) (member : sel∈more)
    (k : Key w) (p : Fin (2^K)) (slot : Slot s k p) (fresh : (k,sel.cls)∉s.pool)
    (space : (levelKeys s.pool s.levelOf sel).card < sel.chunks K) :
    let t := home k
    let rs := rows Q s.fields t
    Runs (probe Q (2^K) t.val p.val sel (sel.chunks K) 0) rs (.free (firstGap home s k sel)) rs (2^K) := by
  let t := home k
  let xs := rows Q s.fields t
  let gap := firstGap home s k sel
  have img := scanned prep.physical (fun l hm => by have := fit l hm; omega) tree.phases t
  obtain ⟨bound,empty,prior⟩ := hole Q home xs more s.boxes k img member _ (prep.local_data sel member).parking space
  change gap < sel.chunks K at bound
  apply probe_ok Q (2^K) t.val p.val sel xs 0 gap (sel.chunks K) (2^K) bound
  · intro i hi; rw [len,min_self]; apply Nat.mod_lt; positivity
  · intro i hi; rw [Nat.zero_add]
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (prior i hi)
    have loc := ha
    rw [img.header sel member i] at loc
    obtain ⟨b,box,e⟩ := Option.map_eq_some_iff.mp loc
    obtain ⟨inc,_,eq⟩ := (prep.local_data sel member).contents _ (Nat.mod_lt _ (chunks_pos ..)) b box
    have ne : a.owner≠p.val := by
      intro same
      have atp : s.slot b.key=p := Fin.ext (by
        change (item s (b.key,sel.cls)).owner=p.val
        rw [←eq]; exact (congrArg Chunk.owner e).trans same)
      exact fresh ((slot b.key (key_mem inc)).1 atp ▸ inc)
    change backCell Q xs (sel.offset (2^K) t.val i 0)=some a at ha
    rw [ha]; simp [finishProbe,ne]
  · change backCell Q xs (sel.offset (2^K) t.val gap 0)=none at empty
    rw [Nat.zero_add,empty]; rfl

theorem choose {N T : ℕ} (setup : Setup N K T w) (h : Good (LowLoadTrace.fieldRadix N) code base home fp s)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (k : Key w) (c : ℕ) (p : Fin (2^K))
    (slot : Slot s k p) (paid : CopyPool.mass (insert (k,c) s.pool) ≤ T) :
    let Q := LowLoadTrace.fieldRadix N
    let t := home k
    let rs := rows Q s.fields t
    let prev := locate Q (2^K) K t.val p.val c rs s.levels
    ∃ more l j,Selection Q base home s k c more l j ∧
      Runs (select Q (2^K) K t.val p.val c base s.levels prev) rs (more,l,j) rs (2^K) := by
  let Q := LowLoadTrace.fieldRadix N
  let t := home k
  let rs := rows Q s.fields t
  let S := insert (k,c) s.pool
  let P := locate Q (2^K) K t.val p.val c rs s.levels
  by_cases has : (k,c)∈s.pool
  · have id := (slot k (key_mem has)).2 rfl
    have seen := locate_real h k c has
    rw [id] at seen
    obtain ⟨⟨l,j,head⟩,loc⟩ := Option.isSome_iff_exists.mp seen
    have present := location_found Q (2^K) K t.val p.val c rs s.levels loc
    obtain ⟨a,own,cl,header,box,_⟩ := read_location Q (2^K) K t.val p.val c rs s.levels s.boxes (typed_rows h t) _ loc
    obtain ⟨inS,where_,con⟩ := h.contents l present.1 _ (Nat.mod_lt _ (chunks_pos ..)) a box
    change l.cls=c at cl
    have ak := (slot a.key (key_mem inS)).1 (Fin.ext ((congrArg Item.owner con).symm.trans own))
    have occ : occupants K s.boxes l (shift (chunkHome l K t.val) j)=some k := by
      simp [occupants,coord,box,ak]
    refine ⟨s.levels,l,j,⟨cl,present.1,h.tree,by simpa [Finset.insert_eq_of_mem has] using h.shape,h.fit,before h,?_,?_,?_⟩,?_⟩
    · intro b hb; simp [has,h.counts b hb]
    · intro _; exact ⟨by simpa only [ak,cl] using where_,occ⟩
    · intro no; contradiction
    · change Runs (select Q _ K t.val p.val c base s.levels P) rs _ rs _
      have eq : P=some (l,j,head) := loc; rw [eq]; exact pure_ok _ _ _
  · have absent := missing h t p c (fun y hy eq => has ((slot y (key_mem hy)).1 eq ▸ hy))
    have cnt := fresh_counts s.pool k c has
    have total : 64*(∑ i∈insert c (classes s.levels),increment (CopyPool.count s.pool) c i*2^i) ≤ 2^K := by
      rw [←cnt]
      exact (Nat.mul_le_mul_left 64 ((paid_by_class S _).trans paid)).trans setup.groups
    obtain ⟨more,l,res,tree,shape,kind⟩ := allocate h.shape h.tree density total
    have step := planned h.shape kind
    have cfit : c+3 ≤ K := by
      have cost := (afford S (k,c) (Finset.mem_insert_self ..)).trans paid
      have g := setup.groups
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_add]; norm_num; change 2^c ≤ T at cost; omega
    have fits : ∀ a∈more,a.depth+a.cls+3 ≤ K := fit (c:=c) shape (fun a ha => by
      rcases step.backward a ha with ⟨b,hb,rfl⟩|⟨rfl,_,_⟩
      · have eq : (grow l b).cls=b.cls := congrArg Prod.fst (grow_id b l)
        rw [eq]; have := h.fit b hb; omega
      · simpa only [step.class_eq] using cfit)
    obtain ⟨ready,counts⟩ := acquire h step tree fits
    have use := ((shape l.cls).fields l (List.mem_filter.mpr ⟨step.chosen_mem,by simp⟩)).2.2.2.2
    have ct := counts l step.chosen_mem
    simp only [if_true] at ct
    have room : (levelKeys s.pool s.levelOf l).card < l.chunks K := by omega
    let j := firstGap home s k l
    have probe := free_probe h ready fits tree step.chosen_mem k p slot (by simpa [step.class_eq] using has) room
    refine ⟨more,l,j,⟨step.class_eq,step.chosen_mem,tree,by simpa only [cnt] using shape,fits,ready,?_,?_,?_⟩,?_⟩
    · intro a ha; simpa [has] using counts a ha
    · intro yes; contradiction
    · intro _; rfl
    · change Runs (select Q _ K t.val p.val c base s.levels P) rs _ rs _
      have absent' : P=none := absent
      rw [absent']; unfold select
      apply bind_ok (res ▸ opt_ok (more,l) rs _)
      apply bind_ok probe
      exact pure_ok _ _ _

end CatalanHashing.Dynamic.ChooseBackup

namespace CatalanHashing.Dynamic.StoreNames
open ReserveFrame ReserveGeometry ChooseBackup LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferImage BufferWords BackupLevels BackupContents BackupParking BackupInvariant BackupWrites BackupAddresses
open VerifiedReserve AllocationPlan ClassPlan DeletionLane BufferAction BufferPass LowLoadAccess LowLoadReads

variable {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)}
  {fp : Key w→ℕ} {s : State K w} {k : Key w} {c : ℕ} {p : Fin (2^K)} {more : List Level} {l : Level} {j : ℕ}

def members (P : Finset (Name w)) (assn : Name w→ℕ) (l : Level) (y : Key w) :
    y∈levelKeys P assn l ↔ (y,l.cls)∈P ∧ assn (y,l.cls)=l.level := by
  constructor
  · intro yes; obtain ⟨⟨z,d⟩,ha,eq⟩ := Finset.mem_image.mp yes
    obtain ⟨mem,cls,where_⟩ := Finset.mem_filter.mp ha
    change d=l.cls at cls; change z=y at eq; subst d z; exact ⟨mem,where_⟩
  · rintro ⟨mem,on⟩; exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨mem,rfl,on⟩,rfl⟩

theorem keys_changed (sel : Selection Q base home s k c more l j) (a : Level) :
    levelKeys (insert (k,c) s.pool) (Function.update s.levelOf (k,c) l.level) a =
      if key a=key l then insert k (levelKeys s.pool s.levelOf a) else levelKeys s.pool s.levelOf a := by
  classical
  ext y
  by_cases same : key a=key l
  · have ac : a.cls=c := (congrArg Prod.fst same).trans sel.class_eq
    have aj : a.level=l.level := congrArg Prod.snd same
    rw [if_pos same,Finset.mem_insert,members,members,ac,aj]
    by_cases yk : y=k
    · subst y; simp
    · have ne : (y,c)≠(k,c) := fun eq => yk (congrArg Prod.fst eq)
      simp [yk,ne]
  · rw [if_neg same,members,members]
    by_cases pair : (y,a.cls)=(k,c)
    · obtain ⟨yk,ac⟩ := Prod.mk.inj pair
      have aj : a.level≠l.level := fun eq => same (Prod.ext (ac.trans sel.class_eq.symm) eq)
      subst y
      rw [ac,Function.update_self]
      have notBoth : ¬((k,c)∈s.pool ∧ s.levelOf (k,c)=a.level) := fun hh => aj (hh.2.symm.trans (sel.reuse hh.1).1)
      simp [aj.symm,notBoth]
    · simp [Finset.mem_insert,pair,Function.update_of_ne pair]

theorem old_slot (slot : Slot s k p) {y : Key w} (mem : y∈keys s.pool) :
    Function.update s.slot k p y=s.slot y := by
  by_cases eq : y=k
  · subst y; rw [Function.update_self]; exact ((slot k mem).2 rfl).symm
  · exact Function.update_of_ne eq ..

theorem coverage (sel : Selection Q base home s k c more l j) :
    ∀ x∈insert (k,c) s.pool,∃ a∈more,a.cls=x.2 ∧ a.level=(Function.update s.levelOf (k,c) l.level) x := by
  intro x hx
  by_cases eq : x=(k,c)
  · subst x; exact ⟨l,sel.exists_level,sel.class_eq,by rw [Function.update_self]⟩
  · obtain ⟨a,ha,ac,aj⟩ := sel.prepared.member x ((Finset.mem_insert.mp hx).resolve_left eq)
    exact ⟨a,ha,ac,by simpa only [Function.update_of_ne eq] using aj⟩

theorem counting (sel : Selection Q base home s k c more l j) (a : Level) (ha : a∈more) :
    (levelKeys (insert (k,c) s.pool) (Function.update s.levelOf (k,c) l.level) a).card=a.used := by
  rw [keys_changed sel,sel.counts a ha]
  by_cases ids : key a=key l
  · have ac : a.cls=c := (congrArg Prod.fst ids).trans sel.class_eq
    have al : a.level=l.level := congrArg Prod.snd ids
    by_cases old : (k,c)∈s.pool
    · have recorded := (members s.pool s.levelOf a k).2 (by rw [ac,al]; exact ⟨old,(sel.reuse old).1⟩)
      simp [ids,old,recorded]
    · have no : k∉levelKeys s.pool s.levelOf a := fun hz => old (ac ▸ ((members ..).1 hz).1)
      simp [ids,old,no]
  · simp [ids]

theorem box_update (boxes : Boxes w) (l : Level) (z : ℕ) (v : Item w) (a : Level) (i : ℕ)
    (ne : label a i≠label l z) : BackupInvariant.set boxes l z v a.cls a.level i=boxes a.cls a.level i := by
  simp only [BackupInvariant.set,show ((a.cls,a.level),i)≠label l z from ne,if_false]

theorem parked (sel : Selection Q base home s k c more l j) (a : Level) (ha : a∈more)
    (v : Item w) (who : v.key=k) :
    let z := chunk (home k) l j
    Placed (fun y => chunkHome a K (home y).val)
      (levelKeys (insert (k,c) s.pool) (Function.update s.levelOf (k,c) l.level) a)
      (occupants K (BackupInvariant.set s.boxes l z v) a) := by
  let z := chunk (home k) l j
  rw [keys_changed sel]
  by_cases same : key a=key l
  · rw [if_pos same]
    have eq := unique_labels sel.shape ha sel.exists_level same
    subst a
    let hh (y : Key w) := chunkHome l K (home y).val
    let old := occupants K s.boxes l
    let u := shift (hh k) j
    have co : u.val=z := coord ..
    have newOcc : occupants K (BackupInvariant.set s.boxes l z v) l=Function.update old u (some k) := by
      funext n
      by_cases yes : n=u
      · subst n; simp [occupants,BackupInvariant.set,label,key,co,who]
      · have diff : n.val≠z := fun eq => yes (Fin.ext (eq.trans co.symm))
        simp [occupants,BackupInvariant.set,label,key,diff,Function.update_of_ne yes,old]
    dsimp only; rw [newOcc]
    have prev := (sel.prepared.local_data l sel.exists_level).parking
    by_cases existsCopy : (k,c)∈s.pool
    · have occ : old u=some k := (sel.reuse existsCopy).2
      have represented := (prev.support k).2 ⟨u,occ⟩
      rw [Finset.insert_eq_of_mem represented,←occ,Function.update_eq_self]
      exact prev
    · have missing : k∉levelKeys s.pool s.levelOf l := fun yes => existsCopy (sel.class_eq ▸ ((members ..).1 yes).1)
      have oldCount := sel.counts l sel.exists_level
      simp [existsCopy] at oldCount
      have used := ((sel.shape l.cls).fields l (List.mem_filter.mpr ⟨sel.exists_level,by simp⟩)).2.2.2.2
      have room : (levelKeys s.pool s.levelOf l).card < l.chunks K := by omega
      have gap := sel.fresh existsCopy
      have out := put_placed prev room k missing
      change Placed _ _ (Function.update old (shift (hh k) j) (some k))
      rw [gap]; exact out
  · rw [if_neg same]
    have untouched : occupants K (BackupInvariant.set s.boxes l z v) a=occupants K s.boxes a := by
      funext n
      unfold occupants
      rw [box_update _ _ _ _ _ _ (fun eq => same (congrArg Prod.fst eq))]
    dsimp only; rw [untouched]; exact (sel.prepared.local_data a ha).parking

end CatalanHashing.Dynamic.StoreNames

namespace CatalanHashing.Dynamic.StorePaint
open ChooseBackup LayoutState LayoutMaintenance LayoutRefresh LayoutBounds LayoutLookup CopyPool
open BufferWords BufferImage BufferAction LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites PrimaryVersions

variable {K w N T : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
  {code : Codebook w} {base : ℕ→ℕ}

def replaced {w : ℕ} (k : Key w) (v : Value w) (id : ℕ) : Item w := ⟨id,k,v⟩

theorem labels {k : Key w} {c : ℕ} {p : Fin (2^K)} (slot : Slot s k p) {y : Name w} (old : y∈s.pool) :
    LayoutMaintenance.number s y=rank (2^K) c p.val ↔ y=(k,c) := by
  constructor
  · intro same
    obtain ⟨cl,id⟩ := (rank_unique (s.slot y.1).isLt p.isLt).1 same
    exact Prod.ext ((slot y.1 (key_mem (k:=y.1) (c:=y.2) old)).1 (Fin.ext id)) cl
  · rintro rfl
    have id := (slot k (key_mem old)).2 rfl
    simp [LayoutMaintenance.number,id]

theorem primary_same {G w : ℕ} (s f : Fields G w) (eq : f.primary=s.primary) :
    abstract f=abstract s := by unfold abstract; rw [eq]

theorem make {c : ℕ} (setup : Setup N K T w) (h : Good (fieldRadix N) code base home fp s)
    (k : Key w) (v : Value w) (p : Fin (2^K)) (slot : Slot s k p)
    (past : CopyPool.mass s.pool ≤ T) (pay : 2^c ≤ T) (f : Fields (2^K) w)
    (primary : f.primary=s.fields.primary) (entry : f.entries=s.fields.entries) :
    let Q := fieldRadix N
    let t := home k
    let raw := (replaced k v p.val).words
    let sy := symbols code c raw
    ∃ en ≤ 2^K, let painted := install f t p.val c en sy
      let ver := version f t p.val c en sy
      Runs (inflate code Q (2^K) p.val c raw) (rows Q f t) (some en) (rows Q painted t) en ∧
      Certified code painted ver t p.val c raw ∧ Small Q painted ∧ ownersFit painted ∧
      (∀ y∈s.pool,y≠(k,c) → Certified code painted (s.ver y) (home y.1) (s.slot y.1).val y.2 (item s y).words) ∧
      (∀ z b,abstract painted z=some b → b.owner=rank (2^K) c p.val ∨ ∃ y∈s.pool,b.owner=LayoutMaintenance.number s y) := by
  let Q := fieldRadix N
  let t := home k
  let raw := (replaced k v p.val).words
  let sy := symbols code c raw
  have rad := radix setup
  have Gsmall : 2^K < Q := setup.fits.trans_lt rad.2.1
  have sf : Small Q f := by simpa only [BufferImage.Small,hdr,primary,entry] using h.headers
  have ids : ownersFit f := by simpa only [ownersFit,primary] using h.ids
  have oldmodel := primary_same s.fields f primary
  have masks : mask f t p.val c=mask s.fields t p.val c := by unfold mask avail; rw [primary]
  have room := primary_room h p.val c T t past pay setup.groups
  rw [←masks] at room
  have oldCert (y : Name w) (hy : y∈s.pool) :
      Certified code f (s.ver y) (home y.1) (s.slot y.1).val y.2 (item s y).words :=
    ⟨oldmodel ▸ (h.certified _ hy).1,(h.certified _ hy).2⟩
  have prior : (∀ z b,abstract f z=some b → b.owner≠rank (2^K) c p.val) ∨
      ∃ oldWords v,Certified code f v t p.val c oldWords := by
    by_cases has : (k,c)∈s.pool
    · have same := (slot k (key_mem has)).2 rfl
      refine Or.inr ⟨(item s (k,c)).words,s.ver (k,c),?_⟩
      simpa only [←same] using oldCert (k,c) has
    · apply Or.inl; intro z b seen own
      obtain ⟨y,mem,tag⟩ := h.owns z b (oldmodel ▸ seen)
      exact has (((labels slot mem).1 (tag.symm.trans own)) ▸ mem)
  obtain ⟨en,le,run,cert,others⟩ := build Q code f t p.val c raw (by have := rad.1; omega) rad.2.2
    sf ids p.isLt room prior
  have clsBound := Nat.lt_pow_self (n:=c) (by decide : 1 < 2)
  have sizeSy : sy.length=2*dim c := by simp [sy,symbols]
  have groups := setup.groups
  have syBound : sy.length ≤ Q := by rw [sizeSy]; unfold dim; rw [pow_succ]; omega
  refine ⟨en,le,run,cert,install_small f sf rad.1 t p.val c en sy (p.isLt.trans Gsmall) (by omega) syBound cert.1.oldStart,
    installed_ids f ids t p.val c en sy p.isLt,?_,?_⟩
  · intro y hy ne
    have saved := oldCert y hy
    refine ⟨others _ saved.1 ?_,saved.2⟩
    rw [saved.2.2.1]; exact fun eq => ne ((labels slot hy).1 eq)
  · intro z b seen
    rcases paint_owner f t p c en sy ids z b seen with tag|old
    · exact Or.inl tag
    · exact Or.inr (h.owns z b (oldmodel ▸ old))

end CatalanHashing.Dynamic.StorePaint

namespace CatalanHashing.Dynamic.StorePost
open ChooseBackup StoreNames StorePaint LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open PrimaryCopies PhysicalPrimary PrimaryVersions BufferImage BufferWords BackupLevels BackupContents BackupParking BackupInvariant
open BackupWrites BackupAddresses VerifiedReserve AllocationPlan DeletionLane BufferAction BufferPass LowLoadAccess LowLoadReads

def next {K w : ℕ} (s : State K w) (f : Fields (2^K) w) (ls : List Level) (k : Key w) (c : ℕ) (p : Fin (2^K))
    (v : Value w) (l : Level) (z : ℕ) (ver : Version (2^K) (Word w)) : State K w :=
  ⟨f,ls,insert (k,c) s.pool,Function.update s.tab p (some k),Function.update s.slot k p,
    Function.update s.value (k,c) v,Function.update s.levelOf (k,c) l.level,Function.update s.ver (k,c) ver,
    BackupInvariant.set s.boxes l z (replaced k v p.val)⟩

variable {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
  {code : Codebook w} {base : ℕ→ℕ} {k : Key w} {c : ℕ} {p : Fin (2^K)} {more : List Level} {l : Level} {j : ℕ}
  {v : Value w} {ver : Version (2^K) (Word w)} {f : Fields (2^K) w}

theorem item_self (s : State K w) (f : Fields (2^K) w) (ls : List Level) (k : Key w) (c : ℕ) (p : Fin (2^K))
    (v : Value w) (l : Level) (z : ℕ) (ver : Version (2^K) (Word w)) :
    item (next s f ls k c p v l z ver) (k,c)=replaced k v p.val := by simp [item,next,replaced]

theorem item_old (slot : Slot s k p) {x : Name w} (old : x∈s.pool) (ne : x≠(k,c)) (z : ℕ) :
    item (next s f more k c p v l z ver) x=item s x := by
  simp only [item,next,old_slot slot (key_mem (k:=x.1) (c:=x.2) old),Function.update_of_ne ne]

theorem backup_data (sel : Selection Q base home s k c more l j) (slot : Slot s k p) (v : Value w)
    (f : Fields (2^K) w) (ver : Version (2^K) (Word w)) :
    let z := chunk (home k) l j
    let post := next s f more k c p v l z ver
    (∀ a∈more,∀ i < a.chunks K,∀ b,post.boxes a.cls a.level i=some b →
      (b.key,a.cls)∈post.pool ∧ post.levelOf (b.key,a.cls)=a.level ∧ b=item post (b.key,a.cls)) ∧
    (∀ d n,(∀ a∈more,a.cls≠d ∨ a.level≠n) → ∀ u,post.boxes d n u=none) := by
  let z := chunk (home k) l j
  let post := next s f more k c p v l z ver
  constructor
  · intro a ha i hi b read
    by_cases same : label a i=label l z
    · have al := unique_labels sel.shape ha sel.exists_level (congrArg Prod.fst same)
      have iz : i=z := congrArg Prod.snd same
      subst a i
      change BackupInvariant.set s.boxes l z (replaced k v p.val) l.cls l.level z=some b at read
      simp [BackupInvariant.set,label,key] at read
      subst b
      change (k,l.cls)∈insert (k,c) s.pool ∧ Function.update s.levelOf (k,c) l.level (k,l.cls)=l.level ∧ replaced k v p.val=item post (k,l.cls)
      rw [sel.class_eq]
      exact ⟨Finset.mem_insert_self ..,Function.update_self ..,(item_self ..).symm⟩
    · have orig : s.boxes a.cls a.level i=some b :=
        (box_update s.boxes l z (replaced k v p.val) a i same).symm.trans read
      obtain ⟨inPool,lev,content⟩ := (sel.prepared.local_data a ha).contents i hi b orig
      have ne : (b.key,a.cls)≠(k,c) := by
        intro hit
        obtain ⟨bk,ac⟩ := Prod.mk.inj hit
        have mem : (k,c)∈s.pool := hit ▸ inPool
        obtain ⟨idx,occ⟩ := sel.reuse mem
        have al := unique_labels sel.shape ha sel.exists_level (Prod.ext (ac.trans sel.class_eq.symm)
          (lev.symm.trans ((congrArg s.levelOf hit).trans idx)))
        subst a
        have here : occupants K s.boxes l ⟨i,hi⟩=some k := by simp [occupants,orig,bk]
        have axis := (sel.prepared.local_data l sel.exists_level).parking.unique k ⟨i,hi⟩ _ here occ
        have iz : i=z := (congrArg Fin.val axis).trans (coord ..)
        exact same (congrArg (label l) iz)
      exact ⟨Finset.mem_insert_of_mem inPool,by simpa only [next,Function.update_of_ne ne] using lev,
        content.trans (item_old slot inPool ne z).symm⟩
  · intro d n no u
    have ne : ((d,n),u)≠label l z := by
      intro eq
      have labs := congrArg Prod.fst eq
      rcases no l sel.exists_level with cls|idx
      · exact cls (congrArg Prod.fst labs).symm
      · exact idx (congrArg Prod.snd labs).symm
    change (if ((d,n),u)=label l z then some (replaced k v p.val) else s.boxes d n u)=none
    rw [if_neg ne]; exact sel.prepared.outside d n no u

theorem directory (h : Good Q code base home fp s) (slot : Slot s k p)
    (free : k∉keys s.pool → p=shift (home k) (DirectoryAccess.first s.tab (home k))) (room : (keys s.pool).card < 2^K)
    (r : Record) (tag : r.fingerprint=fp k) (f : Fields (2^K) w) (ent : f.entries=Function.update s.fields.entries p (some r)) :
    DirectoryAccess.Good home fp f (keys (insert (k,c) s.pool)) (Function.update s.tab p (some k)) ∧
    ∀ y∈keys (insert (k,c) s.pool),Function.update s.tab p (some k) (Function.update s.slot k p y)=some y := by
  have pop : keys (insert (k,c) s.pool)=insert k (keys s.pool) := by simp [keys]
  have placed : Placed home (insert k (keys s.pool)) (Function.update s.tab p (some k)) := by
    by_cases old : k∈keys s.pool
    · have id := (slot k old).2 rfl
      have atp : s.tab p=some k := id ▸ h.atSlot _ old
      rw [Finset.insert_eq_of_mem old,←atp,Function.update_eq_self]; exact h.directory.placed
    · rw [free old]; exact put_placed h.directory.placed room _ old
  rw [pop]
  refine ⟨⟨placed,?_,?_⟩,?_⟩
  · intro u; by_cases eq : u=p
    · subst u; simp [ent]
    · simpa only [ent,Function.update_of_ne eq] using h.directory.paired u
  · intro u y own a entry
    by_cases eq : u=p
    · subst u; rw [Function.update_self,Option.some.injEq] at own
      rw [ent,Function.update_self,Option.some.injEq] at entry
      simpa only [←own,←entry] using tag
    · exact h.directory.tag _ y (by simpa only [Function.update_of_ne eq] using own) a
        (by simpa only [ent,Function.update_of_ne eq] using entry)
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|old
    · simp
    · by_cases eq : y=k
      · subst y; simp
      · have nep := mt (slot y old).1 eq
        simpa only [Function.update_of_ne eq,Function.update_of_ne nep] using h.atSlot y old

end CatalanHashing.Dynamic.StorePost

namespace CatalanHashing.Dynamic.StoreCommit
open ChooseBackup StoreNames StorePaint StorePost LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites PrimaryVersions BackupInvariant

def record {w : ℕ} (k : Key w) (v : Value w) (fp c en : ℕ) : Record := ⟨fp,c,k.val.length,v.length,en,true⟩

theorem completed {N K T w : ℕ} (setup : Setup N K T w) {s : State K w} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {code : Codebook w} {base : ℕ→ℕ} (h : Good (fieldRadix N) code base home fp s)
    (k : Key w) (v : Value w) (p : Fin (2^K)) (slot : Slot s k p)
    (free : k∉keys s.pool → p=shift (home k) (DirectoryAccess.first s.tab (home k)))
    (c : ℕ) (cls : c=Nat.log 2 (itemLength k v)) (more : List Level) (l : Level) (j : ℕ)
    (sel : Selection (fieldRadix N) base home s k c more l j) (room : (keys s.pool).card < 2^K)
    (f : Fields (2^K) w) (ver : Version (2^K) (Word w)) (en : ℕ) (stop : ver.finish=en)
    (headers : Small (fieldRadix N) f) (ids : ownersFit f)
    (entry : f.entries=Function.update s.fields.entries p (some (record k v (fp k) c en)))
    (own : Certified code f ver (home k) p.val c (replaced k v p.val).words)
    (other : ∀ y∈s.pool,y≠(k,c) → Certified code f (s.ver y) (home y.1) (s.slot y.1).val y.2 (item s y).words)
    (owners : ∀ z b,abstract f z=some b → b.owner=rank (2^K) c p.val ∨ ∃ y∈s.pool,b.owner=LayoutMaintenance.number s y)
    (physical : Physical (fieldRadix N) K f more (BackupInvariant.set s.boxes l (chunk (home k) l j) (replaced k v p.val))) :
    let u := next s f more k c p v l (chunk (home k) l j) ver
    Good (fieldRadix N) code base home fp u ∧ logical u=Function.update (logical s) k (some v) := by
  let z := chunk (home k) l j
  let u := next s f more k c p v l z ver
  let r := record k v (fp k) c en
  have ⟨dir,atp⟩ := StorePost.directory (c:=c) h slot free room r rfl f entry
  have ⟨back,unused⟩ := backup_data sel slot v f ver
  have pop : keys u.pool=insert k (keys s.pool) := by simp [u,next,keys]
  refine ⟨⟨sel.shape,sel.tree,sel.fits,headers,ids,dir,atp,?_,?_,?_,?_,physical,?_,?_,coverage sel,back,unused⟩,?_⟩
  · intro q y atq a rec
    by_cases hit : q=p
    · subst q
      change Function.update s.tab p (some k) p=some y at atq
      change f.entries p=some a at rec
      rw [entry,Function.update_self,Option.some.injEq] at rec
      rw [Function.update_self,Option.some.injEq] at atq
      subst y a
      exact ⟨Finset.mem_insert_self ..,rfl,by simp [next,record],by simp [next,record,stop]⟩
    · change Function.update s.tab p (some k) q=some y at atq
      rw [Function.update_of_ne hit] at atq
      change f.entries q=some a at rec
      rw [entry,Function.update_of_ne hit] at rec
      obtain ⟨old,kl,vl,ex⟩ := h.current q y atq a rec
      have yk : y≠k := by
        intro eq
        exact hit ((same_slot h atq).symm.trans ((slot y (key_mem old)).2 eq))
      have ne : (y,a.cls)≠(k,c) := fun eq => yk (congrArg Prod.fst eq)
      exact ⟨Finset.mem_insert_of_mem old,kl,by simpa only [next,Function.update_of_ne ne] using vl,
        by simpa only [next,Function.update_of_ne ne] using ex⟩
  · intro x hx
    by_cases eq : x=(k,c)
    · subst x
      rw [item_self]
      simpa only [next,Function.update_self] using own
    · have old := (Finset.mem_insert.mp hx).resolve_left eq
      rw [item_old slot old eq z]
      simpa only [next,Function.update_of_ne eq,old_slot slot (key_mem (k:=x.1) (c:=x.2) old)] using other x old eq
  · intro q b seen; rcases owners q b seen with ours|⟨y,old,tag⟩
    · refine ⟨(k,c),Finset.mem_insert_self ..,?_⟩; simpa only [next,Function.update_self] using ours
    · refine ⟨y,Finset.mem_insert_of_mem old,?_⟩
      simpa only [next,LayoutMaintenance.number,old_slot slot (key_mem (k:=y.1) (c:=y.2) old)] using tag
  · intro y hy; by_cases eq : y=(k,c)
    · subst y; rw [item_self]; simpa [replaced,Item.words,itemLength] using cls.symm
    · have old := (Finset.mem_insert.mp hy).resolve_left eq
      rw [item_old slot old eq z]; exact h.sizes y old
  · intro a ha; exact parked sel a ha _ rfl
  · intro a ha; exact counting sel a ha
  · funext y; change logical u y=_
    by_cases eq : y=k
    · subst y; simp [logical,pop,u,next,keys,entry,record]
    · by_cases old : y∈keys s.pool
      · have nep := mt (slot y old).1 eq
        have ne (i : ℕ) : (y,i)≠(k,c) := fun same => eq (congrArg Prod.fst same)
        simp only [logical,pop,Finset.mem_insert,old,or_true,if_true,u,next,Function.update_of_ne eq,
          entry,Function.update_of_ne nep,Function.update_of_ne (ne _)]
        have present : y∈keys (insert (k,c) s.pool) := by change y∈(insert (k,c) s.pool).image Prod.fst; simp [show y∈s.pool.image Prod.fst from old]
        rw [if_pos present]
      · simp only [logical,pop,Finset.mem_insert,eq,old,or_self,if_false,Function.update_of_ne eq]

end CatalanHashing.Dynamic.StoreCommit

namespace CatalanHashing.Dynamic.StoreKernel
open ChooseBackup StoreNames StorePaint StorePost StoreCommit LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites PrimaryVersions BackupInvariant

def writeItem {w : ℕ} (code : Codebook w) (Q G t fp d : ℕ) (k : Key w) (v : Value w)
    (choice : List Level × Level × ℕ) : M w (List Level) := do
  let (ls,l,j) := choice
  let id := (t+d)%G
  let c := Nat.log 2 (itemLength k v)
  let a := replaced k v id
  writeCopy Q G t j l a.head a.words
  let en ← required (←inflate code Q G id c a.words)
  setHeaders Q d (fun h => {h with entry:=some (record k v fp c en)})
  return ls

theorem factor {w : ℕ} (code : Codebook w) (Q G K t fp : ℕ) (base : ℕ→ℕ) (ls : List Level)
    (dir : DirectoryScan) (k : Key w) (v : Value w) :
    store code Q G K t fp base ls dir k v = (do
      let known ← identify Q G K t ls k dir.records
      let d ← required (known.or dir.free)
      let c := Nat.log 2 (itemLength k v)
      let id := (t+d)%G
      let prev ← findCopy Q G K t id c ls
      let chosen ← select Q G K t id c base ls prev
      writeItem code Q G t fp d k v chosen) := by
  unfold store
  congr 1; funext known; congr 1; funext d; dsimp only; congr 1; funext prev
  cases prev with
  | some loc => obtain ⟨l,j,head⟩ := loc; rfl
  | none =>
    simp only [select,bind_assoc]
    congr 1; funext pair
    obtain ⟨more,l⟩ := pair
    congr 1; funext pr
    cases pr <;> rfl

theorem write (N K T w : ℕ) (setup : Setup N K T w) (code : Codebook w) (base : ℕ→ℕ) (home : Key w→Fin (2^K))
    (fp : Key w→ℕ) (s : State K w) (h : Good (fieldRadix N) code base home fp s)
    (k : Key w) (v : Value w) (d : ℕ) (hd : d < 2^K) (slot : Slot s k (shift (home k) d))
    (free : k∉keys s.pool → shift (home k) d=shift (home k) (DirectoryAccess.first s.tab (home k)))
    (volume : CopyPool.mass s.pool+itemLength k v ≤ T) (fpFits : fp k < fieldRadix N)
    (more : List Level) (l : Level) (j : ℕ) (sel : Selection (fieldRadix N) base home s k (Nat.log 2 (itemLength k v)) more l j) :
    let Q := fieldRadix N
    let t := home k
    let c := Nat.log 2 (itemLength k v)
    ∃ s' : State K w, Good Q code base home fp s' ∧ s'.levels=more ∧ s'.pool=insert (k,c) s.pool ∧
      logical s'=Function.update (logical s) k (some v) ∧
      Runs (writeItem code Q (2^K) t.val (fp k) d k v (more,l,j)) (rows Q s.fields t) more (rows Q s'.fields t) (2^K) := by
  let Q := fieldRadix N
  let c := Nat.log 2 (itemLength k v)
  let t := home k
  let p := shift t d
  let a := replaced k v p.val
  let stored := writes Q t j l a s.fields
  have length : a.words.length=itemLength k v := by simp [a,replaced,Item.words,itemLength]
  have positive : 0 < itemLength k v := by have := List.length_pos_iff.mpr k.property; unfold itemLength; omega
  have price : 2^c ≤ itemLength k v := Nat.pow_log_le_self 2 positive.ne'
  have ceiling : itemLength k v < 2^(c+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have rad := radix setup
  have gb := setup.groups
  have smallG : 2^K < Q := setup.fits.trans_lt rad.2.1
  have boundKey : k.val.length < Q := by unfold itemLength at volume; omega
  have boundValue : v.length < Q := by unfold itemLength at volume; omega
  have cl : l.cls=c := sel.class_eq
  have fits : a.words.length < l.width := by unfold Level.width; rw [cl,length]; rw [show c+2=(c+1)+1 by omega,pow_succ]; omega
  have pos : 0 < Q := by have := rad.1; omega
  have bits : Q^3 ≤ 2^w := (Nat.pow_le_pow_right pos (by decide : 3 ≤ 11)).trans rad.2.2
  have phys := BackupInvariant.write sel.prepared.physical sel.tree (fun a ha => by have := sel.fits a ha; omega)
    (fun a ha b hb eq => unique_labels sel.shape ha hb eq) l sel.exists_level t j a fits pos bits
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact p.isLt.trans smallG
        · exact boundKey
        · exact boundValue)
  have frame := tail_fields t l j a.words.zipIdx (putBackup s.fields (shift t (l.offset (2^K) t.val j 0)) (a.head.encode Q))
  obtain ⟨en,le,place,newCert,small,ids,others,owners⟩ := StorePaint.make (c:=c) setup h k v p slot
    (by omega) (by omega) stored frame.1 frame.2
  let sy := symbols code c a.words
  let painted := install stored t p.val c en sy
  let ver := version stored t p.val c en sy
  let updated := record k v (fp k) c en
  let f := putEntry painted p (some updated)
  have cb : c < Q := by have := Nat.lt_pow_self (n:=c) (by decide : 1 < 2); omega
  have headers := entry_small painted small rad.1 p updated ⟨fpFits,cb,boundKey,boundValue,le.trans_lt smallG⟩
  let u := next s f more k c p v l (chunk t l j) ver
  have post := completed setup h k v p slot free c rfl more l j sel (parameter_room s T (by omega) setup.groups)
    f ver en rfl headers ids
    (by change Function.update stored.entries p (some updated)=_; rw [show stored.entries=s.fields.entries from frame.2])
    newCert others owners (congr_image phys rfl)
  refine ⟨u,post.1,rfl,rfl,post.2,?_⟩
  unfold writeItem
  have first := BackupWrites.execute Q t j l a s.fields (2^K) (fun i hi => Nat.mod_lt _ (by positivity))
  apply bind_ok first
  apply bind_ok (weaken place le)
  apply bind_ok (opt_ok en _ _)
  apply bind_ok (change_entry Q painted t d _ hd hd updated pos rad.2.2 small)
  exact pure_ok _ _ _

end CatalanHashing.Dynamic.StoreKernel

namespace CatalanHashing.Dynamic.RunStore
open ChooseBackup StoreNames StorePaint StorePost StoreCommit LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites PrimaryVersions BackupInvariant ExactLookup LowLoadReads StoreKernel

theorem checked {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s : State K w)
    (h : Good (fieldRadix N) code base home fp s) (k : Key w) (v : Value w)
    (volume : mass s.pool+itemLength k v ≤ T) (fpFits : fp k < fieldRadix N) :
    let Q := fieldRadix N
    let t := home k
    let c := Nat.log 2 (itemLength k v)
    ∃ u : State K w, Good Q code base home fp u ∧ u.pool=insert (k,c) s.pool ∧
      logical u=Function.update (logical s) k (some v) ∧
      Runs (checkedInstructions code Q (2^K) K base (.insert k v) (serialize s.levels) t.val (fp k))
        (rows Q s.fields t) (none,u.levels) (rows Q u.fields t) (2^K) := by
  let Q := fieldRadix N
  let t := home k
  let c := Nat.log 2 (itemLength k v)
  let rs := rows Q s.fields t
  let g := DirectoryAccess.first s.tab t
  let cs := candidates Q (fp k) rs 0 g
  let d := if k∈keys s.pool then cdist t (s.slot k) else g
  let p := shift t d
  have ⟨one,_,space⟩ := radix setup
  have pos : 0 < Q := by omega
  have room := parameter_room s T (by omega) setup.groups
  have lt : g < 2^K := (DeletionLane.first_empty h.directory.placed room t).1
  have dir := weaken (DirectoryAccess.scan_dir Q home fp s.fields _ _ h.directory room k pos space h.headers)
    (show g+1 ≤ 2^K by omega)
  have entries (d : ℕ) (r : Record) (mem : (d,r)∈cs) : s.fields.entries (shift t d)=some r := by
    obtain ⟨_,le,atd,_⟩ := (DirectoryAccess.appears Q (fp k) rs 0 g d r).1 mem
    have bound : d < 2^K := (by simpa using le : d < g).trans lt
    exact (DirectoryAccess.entries Q s.fields t d bound pos space h.headers).symm.trans atd
  have known := identify_entries h k cs entries
  obtain ⟨chosen,hd,whereOld,whereNew⟩ := require_slot h k room pos space
  change (hint s t k cs).or (some g)=some d at chosen
  have slot := slot_ok h k p whereOld whereNew
  have free (absent : k∉keys s.pool) : p=shift t g := by simp [p,d,absent]
  obtain ⟨more,l,j,sel,pick⟩ := choose setup h density k c p slot ((insert_paid s.pool k v).trans volume)
  obtain ⟨u,ok,levels,pool,reference,finish⟩ := StoreKernel.write N K T w setup code base home fp s h k v d hd slot free
    volume fpFits more l j sel
  have run : Runs (store code Q (2^K) K t.val (fp k) base s.levels ⟨cs,some g⟩ k v) rs more (rows Q u.fields t) (2^K) := by
    rw [factor]
    apply bind_ok known
    apply bind_ok (chosen ▸ opt_ok d rs _)
    apply bind_ok (find_run Q (2^K) K t.val p.val c rs s.levels (by positivity) (len ..))
    apply bind_ok pick; exact finish
  refine ⟨u,ok,pool,reference,?_⟩
  unfold checkedInstructions; rw [(serialization setup h).2]
  apply bind_ok dir; rw [levels]
  exact bind_ok run (pure_ok _ _ _)

end CatalanHashing.Dynamic.RunStore

namespace CatalanHashing.Dynamic.BufferTraceCorrect
open LayoutState LayoutMaintenance LayoutBounds BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace
open ExactLookup BackupLevels WindowRouting WindowCharges ThreeLaneBuffer BufferExecution CopyPool
open scoped Classical

def snap {N K w : ℕ} (s : State K w) : Snap (2^K) w := (image (fieldRadix N) s.fields,serialize s.levels)

noncomputable def homeAt {w : ℕ} (K : ℕ) (ω : Omega w) (k : Key w) := canonical (2^K) (ω (0,k))
noncomputable def tagAt {w : ℕ} (N : ℕ) (ω : Omega w) (k : Key w) := fingerprint (N^4) ω k

theorem tag_fits {w : ℕ} (N : ℕ) (ω : Omega w) (k : Key w) : tagAt N ω k < fieldRadix N := by
  apply lt_of_le_of_lt (min_le_left (N^4-1) _)
  unfold fieldRadix; omega

def answerChange {w : ℕ} (f : Key w→Answer w) : Op w → Key w→Answer w
  | .query _ => f
  | .delete k => Function.update f k none
  | .insert k v => Function.update f k (some v)

def reply {w : ℕ} (f : Key w→Answer w) : Op w → Answer w
  | .query k | .delete k => f k
  | .insert _ _ => none

def stepPool {w : ℕ} (P : Finset (Name w)) : Op w → Finset (Name w)
  | .insert k v => insert (k,Nat.log 2 (itemLength k v)) P
  | _ => P

theorem step {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (ω : Omega w) (s : State K w)
    (h : Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s) (op : Op w)
    (capacity : mass s.pool+(match op with | .insert k v => itemLength k v | _ => 0) ≤ T) :
    ∃ u : State K w, ∃ n ≤ 2^K, Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) u ∧
      u.pool=stepPool s.pool op ∧ logical u=answerChange (logical s) op ∧
      runExact code N K base op ω (snap (N:=N) s)=some ⟨(reply (logical s) op,u.levels),rows (fieldRadix N) u.fields (homeAt K ω (opKey op)),n⟩ := by
  let Q := fieldRadix N
  let home := homeAt K ω
  let fp := tagAt N ω
  have qr (k : Key w) (del : Bool) (volume : mass s.pool ≤ T) :
      ∃ u : State K w, ∃ n ≤ 2^K, Good Q code base home fp u ∧ u.pool=s.pool ∧
        logical u=(if del then Function.update (logical s) k none else logical s) ∧
        runExact code N K base (RunQuery.queryOp k del) ω (snap (N:=N) s)=
          some ⟨(logical s k,u.levels),rows Q u.fields (home k),n⟩ := by
    obtain ⟨f,vs,⟨n,lim,run⟩,ok,eq⟩ := RunQuery.checked setup code good base home fp s h volume k del
    refine ⟨edit s f vs,n,lim,ok,rfl,eq,?_⟩
    cases del <;> exact run
  cases op with
  | query k => exact qr k false (by simpa using capacity)
  | delete k => exact qr k true (by simpa using capacity)
  | insert k v =>
    obtain ⟨u,ok,pool,eq,n,lim,run⟩ := RunStore.checked setup code base density home fp s h k v capacity (tag_fits N ω k)
    exact ⟨u,n,lim,ok,pool,eq,run⟩

theorem mass_step {w : ℕ} (P : Finset (Name w)) (op : Op w) :
    mass (stepPool P op) ≤ mass P+op.rebuildWords := by
  cases op with
  | insert k v => exact insert_paid ..
  | query k => simp [stepPool,Op.rebuildWords]
  | delete k => simp [stepPool,Op.rebuildWords]

theorem available {T w : ℕ} (σ : List (Op w)) (i : ℕ) (hi : i < σ.length) (same : rebuildEpoch T σ i=rebuildEpoch T σ (i+1)) :
    rebuildPrefix σ i%T+σ[i].rebuildWords=rebuildPrefix σ (i+1)%T := by
  have add : rebuildPrefix σ (i+1)=rebuildPrefix σ i+σ[i].rebuildWords := by
    simp [rebuildPrefix,Finset.sum_range_succ,List.getElem?_eq_getElem hi]
  have q := Nat.mod_add_div (rebuildPrefix σ i) T
  have r := Nat.mod_add_div (rebuildPrefix σ (i+1)) T
  unfold rebuildEpoch at same
  rw [←same] at r; omega

theorem initial_ok {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (base : ℕ→ℕ) (ω : Omega w) :
    Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) (LayoutState.initial K w) ∧
    snap (N:=N) (LayoutState.initial K w)=(zero (2^K) w 1,[]) ∧ mass (LayoutState.initial K w).pool=0 ∧
    logical (LayoutState.initial K w)=fun _ => none := by
  have r := (radix setup).1
  exact ⟨empty _ _ _ _ _ (by omega),Prod.ext (initial_image ..) rfl,by simp [LayoutState.initial,mass],
    by funext k; simp [logical,LayoutState.initial,CopyPool.keys]⟩

theorem charge {w : ℕ} (op : Op w) :
    (match op with | .insert k v => itemLength k v | _ => 0) ≤ op.rebuildWords := by cases op <;> simp [Op.rebuildWords]

theorem history {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (ω : Omega w) (σ : List (Op w)) (i : ℕ) (hi : i ≤ σ.length) :
    ∃ s : State K w, Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s ∧ mass s.pool ≤ rebuildPrefix σ i%T ∧
      beforeExact (G:=2^K) code N K T base ω σ i=snap (N:=N) s ∧ logical s=(stateAt T σ i).inserted := by
  have start := initial_ok setup code base ω
  induction i with
  | zero =>
    refine ⟨_,start.1,by rw [start.2.2.1]; exact Nat.zero_le _,start.2.1.symm,start.2.2.2⟩
  | succ i ih =>
    have bound : i < σ.length := by omega
    obtain ⟨s,ok,volume,im,ref⟩ := ih bound.le
    simp only [beforeExact,stateAt,List.getElem?_eq_getElem bound]
    by_cases same : rebuildEpoch T σ i=rebuildEpoch T σ (i+1)
    · simp only [if_pos same,im]
      have remain := available σ i bound same
      have room := Nat.mod_lt (rebuildPrefix σ (i+1)) setup.threshold
      have cap := charge σ[i]
      obtain ⟨u,n,le,after,pool,state,run⟩ := step setup code good base density ω s ok σ[i] (by omega)
      refine ⟨u,after,?_,?_,?_⟩
      · rw [pool]; have delta := mass_step s.pool σ[i]; omega
      · rw [run]
        change (imageFrom (homeAt K ω (opKey σ[i])) (rows (fieldRadix N) u.fields (homeAt K ω (opKey σ[i]))),_) = snap u
        rw [from_rows]
        have cap := (serialization setup after).1
        rw [List.take_of_length_le cap]; rfl
      · rw [state,ref]; cases σ[i] <;> rfl
    · simp only [if_neg same]
      exact ⟨_,start.1,by rw [start.2.2.1]; exact Nat.zero_le _,start.2.1.symm,start.2.2.2⟩

theorem correct {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (ω : Omega w) (σ : List (Op w)) (i : Fin σ.length) :
    validExact (G:=2^K) code N K T base σ ω i := by
  obtain ⟨s,h,vol,before,ref⟩ := history setup code good base density ω σ i.val i.isLt.le
  have small := Nat.mod_lt (rebuildPrefix σ i) setup.threshold
  unfold validExact; dsimp only; rw [before]
  refine ⟨?_,?_,?_⟩
  · intro k
    obtain ⟨u,n,le,ok,pool,state,run⟩ := step setup code good base density ω s h (.query k) (by dsimp only; omega)
    exact ⟨_,run,congrFun ref k⟩
  · intro k eq
    obtain ⟨u,n,le,ok,pool,state,run⟩ := step setup code good base density ω s h (.delete k) (by dsimp only; omega)
    exact ⟨_,run,congrFun ref k⟩
  · intro member
    have same := (Finset.mem_filter.mp member).2
    have remain := available σ i i.isLt same
    have final := Nat.mod_lt (rebuildPrefix σ (i+1)) setup.threshold
    change _+σ[i].rebuildWords=_ at remain
    have cap := charge σ[i]
    obtain ⟨u,n,le,ok,pool,state,run⟩ := step setup code good base density ω s h σ[i] (by omega)
    rw [run]; rfl

end CatalanHashing.Dynamic.BufferTraceCorrect

open CatalanHashing.Dynamic LowLoadTrace BufferAction

theorem solution (N K T w : ℕ) (hT : 0<T) (groups : 64*T ≤ 2^K) (fits : 2^K ≤ N)
    (width : N^64 ≤ 2^w) (base : ℕ → ℕ)
    (density : ∀ I : Finset ℕ, ∑ i ∈ I, (1:ℝ)/2^(base i) ≤ 1/8)
    (code : Codebook w) (good : GoodCode code) (ε : ℝ) (he : 0<ε) (half : ε<1/2)
    (σ : List (Op w)) (valid : Valid N ε σ) :
    ∀ ω : Omega w, ∀ i : Fin σ.length, ExactLookup.validExact (G:=2^K) code N K T base σ ω i := by
  intro ω i
  exact BufferTraceCorrect.correct ⟨hT,groups,fits,width⟩ code good base density ω σ i

