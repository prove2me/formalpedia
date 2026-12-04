-- Prove2me | solution 1 for CatalanHashing.Dynamic.exact_low_load_span
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T16:58:04.581532+00:00
-- url     : https://prove2.me/submissions/85dde63d-91f6-4d40-b68a-b82836fc50bf

import Definitions.hex_c1.hex_4b.Def_CatalanHashing_Dynamic_Buddy
import Definitions.hex_4d.hex_58.Def_CatalanHashing_Dynamic_StaticReader
import Definitions.hex_6a.hex_52.Def_CatalanHashing_Dynamic_ResidentOverlay
import Definitions.hex_f5.hex_d7.Def_CatalanHashing_Dynamic_ExactLookupMachine
import Definitions.hex_ba.hex_e7.Def_CatalanHashing_Dynamic_LowLoadMachine
import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges
import Mathlib
import Theorems.hex_6e.hex_70.Thm_CatalanHashing_Dynamic_lemma_3_3
import Theorems.hex_14.hex_f7.Thm_CatalanHashing_Dynamic_lemma_4_2
import Theorems.hex_a5.hex_82.Thm_CatalanHashing_Dynamic_lemma_6_3
import Theorems.hex_1c.hex_d4.Thm_CatalanHashing_Dynamic_primary_run_envelope
import Theorems.hex_08.hex_6e.Thm_CatalanHashing_Dynamic_resident_fingerprint_collisions

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
  origin : if (k,c)∈s.pool then more=s.levels else reserve K base c s.levels=some (more,l)
  index_bound : j<l.chunks K
  retained : ∀ a∈s.levels,∃ b∈more,b.cls=a.cls ∧ b.level=a.level ∧ b.depth=a.depth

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
    refine ⟨s.levels,l,j,⟨cl,present.1,h.tree,by simpa [Finset.insert_eq_of_mem has] using h.shape,h.fit,before h,?_,?_,?_,by simp [has],present.2.2.1,fun a ha => ⟨a,ha,rfl,rfl,rfl⟩⟩,?_⟩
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
    refine ⟨more,l,j,⟨step.class_eq,step.chosen_mem,tree,by simpa only [cnt] using shape,fits,ready,?_,?_,?_,by simpa only [if_neg has] using res,
      (DeletionLane.first_empty (ready.local_data l step.chosen_mem).parking room (chunkHome l K (home k).val)).1,
      fun a ha => ⟨_,step.forward a ha,congrArg Prod.fst (grow_id a l),congrArg Prod.snd (grow_id a l),(grow_fields a l).2.1⟩⟩,?_⟩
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
namespace CatalanHashing.Dynamic.PrimaryDeficit
open LayoutState LayoutBounds PrimaryCopies PhysicalPrimary PrimaryVersions LowLoadTrace LowLoadReads BufferImage
open PrimaryRanks BufferAction BufferWords

theorem raw_symbol {G w : ℕ} (s : Fields G w) (p : Fin G) (b : CellData (Word w)) (id c : ℕ)
    (seen : abstract s p=some b) (owners : ownersFit s) (idOK : id < G) (own : b.owner=rank G c id) :
    s.primary p=some (⟨id,c,b.index⟩,b.word) := by
  cases cell : s.primary p with
  | none => simp [abstract,cell] at seen
  | some a =>
    obtain ⟨⟨i,j,l⟩,v⟩ := a
    simp [abstract,cell] at seen; subst b
    obtain ⟨rfl,rfl⟩ := (rank_unique (owners _ _ _ cell) idOK).1 own
    rfl

theorem observed_count {G w : ℕ} (Q : ℕ) (code : Codebook w) (s : Fields G w) (v : Version G (Word w))
    (t : Fin G) (id c : ℕ) (words : List (Word w)) (cert : Certified code s v t id c words)
    (pos : 0 < Q) (bits : Q^11 ≤ 2^w) (small : Small Q s) (owners : ownersFit s) (idOK : id < G) :
    count (fun j => Eligible (abstract s) v.key (shift t j)) v.finish ≤ (Finset.univ.filter (fun i : Fin (2*dim c) => (sample Q id c v.finish (rows Q s t) i).isSome)).card := by
  classical
  let A := (Finset.range v.finish).filter (fun j => Eligible (abstract s) v.key (shift t j))
  let B := Finset.univ.filter (fun i : Fin (2*dim c) => (sample Q id c v.finish (rows Q s t) i).isSome)
  have inside (j : A) : j.val < v.finish := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
  have finite (j : A) := (inside j).trans_le cert.1.bounded
  have data (j : A) : ∃ b,abstract s (shift t j.val)=some b ∧ b.owner=v.key :=
    (cert.1.belongs _).2 ⟨by rw [cert.2.1,BufferExecution.distance_shift _ _ (finite j)]; exact inside j,
      (Finset.mem_filter.mp j.property).2⟩
  let b (j : A) := (data j).choose
  have seen (j : A) := (data j).choose_spec.1
  have own (j : A) := (data j).choose_spec.2
  let i (j : A) : Fin (2*dim c) := ⟨(b j).index,cert.2.2.2.1 ▸ index_lt cert.1 (seen j) (own j)⟩
  have present (j : A) : i j∈B := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    apply List.lookup_isSome_iff.mpr
    refine ⟨((b j).index,(b j).word),List.mem_filterMap.mpr ⟨j.val,Finset.mem_range.mp (Finset.mem_filter.mp j.property).1 |> List.mem_range.mpr,?_⟩,by simp [i]⟩
    rw [optrow _ _ _ (finite j),Option.bind_some]
    apply (primary_read Q s _ id c _ _ pos bits small).2
    exact raw_symbol s _ _ id c (seen j) owners idOK ((own j).trans cert.2.2.1)
  let f (j : A) : B := ⟨i j,present j⟩
  have inject : Function.Injective f := by
    intro u j eq
    have sameIndex : (b u).index=(b j).index := congrArg (fun e : B => e.val.val) eq
    have cell := index_unique cert.1 (seen u) (seen j) (own u) (own j) sameIndex
    exact Subtype.ext ((shifted_eq t (finite u) (finite j)).1 cell)
  change A.card ≤ B.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inject

theorem loss {K w N T : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code)
    (s : Fields (2^K) w) (v : Version (2^K) (Word w)) (t : Fin (2^K)) (p : Fin (2^K)) (c : ℕ) (words : List (Word w))
    (cert : Certified code s v t p.val c words) (price : 2^c ≤ T) (small : Small (fieldRadix N) s) (owners : ownersFit s)
    (failed : result code (fieldRadix N) p.val c v.finish (rows (fieldRadix N) s t)=none) :
    count (fun j => Eligible (abstract s) v.key (shift v.home j)) v.finish < dim c := by
  let Q := fieldRadix N
  have rad := radix setup
  have pos : 0 < Q := by have := rad.1; omega
  have dec := decode_ok Q code s v t t p.val c v.finish words cert.1.bounded cert good (dim_field setup c price) pos rad.2.2 small
  rw [failed] at dec
  rw [cert.2.1]
  have count := observed_count Q code s v t p.val c words cert pos rad.2.2 small owners p.isLt
  split at dec
  next few => exact count.trans_lt few
  next enough => contradiction

theorem repaint {G w : ℕ} (code : Codebook w) (s : Fields G w) (v : Version G (Word w)) (t : Fin G)
    (p : Fin G) (c : ℕ) (words : List (Word w)) (old : Certified code s v t p.val c words) (en : ℕ)
    (newWords : List (Word w)) (ids : ownersFit s)
    (now : Certified code (install s t p.val c en (symbols code c newWords))
      (version s t p.val c en (symbols code c newWords)) t p.val c newWords) :
    v.finish ≤ en ∧ (count (fun j => Eligible (abstract s) v.key (shift v.home j)) v.finish < dim c → v.finish+dim c ≤ en) := by
  classical
  let A (j : ℕ) := Eligible (abstract s) v.key (shift v.home j)
  have masks : A=mask s t p.val c := by
    funext j; apply propext; rw [show A j=Eligible (abstract s) v.key (shift v.home j) from rfl,old.2.1,old.2.2.1]
    exact (isEligible s p.val c _ ids p.isLt).symm
  have atEnd : count A en=2*dim c := by
    rw [masks]; exact now.1.oldCount.trans now.2.2.2.1
  have le : en ≤ G := now.1.bounded
  constructor
  · by_contra! shorter
    have less := old.1.oldStart en shorter
    have subset : count A en ≤ count v.oldMask en := by
      apply Finset.card_le_card; intro j hj
      obtain ⟨jr,ok⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨jr,old.1.shrinking _ ((Finset.mem_range.mp jr).trans_le le) ok⟩
    rw [old.2.2.2.1] at less; omega
  · exact deficient_advance v old.1 (dim c) en old.2.2.2.1 le atEnd

end CatalanHashing.Dynamic.PrimaryDeficit
end

section
namespace CatalanHashing.Dynamic.ReadMove
open LayoutState LayoutMaintenance LayoutLookup LayoutBounds PrimaryCopies PhysicalPrimary PrimaryVersions
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadReads BackupContents LowLoadTrace
open CopyPool

inductive Move {K w : ℕ} (Q : ℕ) (code : Codebook w) (s : State K w) (k : Key w) (t : Fin (2^K)) :
    Bool → Fields (2^K) w → (Name w→Version (2^K) (Word w)) → Prop where
  | stay (del : Bool) : Move Q code s k t del s.fields s.ver
  | mark (d : ℕ) (hd : d < 2^K) (r : Record) (owner : s.tab (shift t d)=some k)
      (entry : s.fields.entries (shift t d)=some r) (live : r.live) :
    Move Q code s k t true (putEntry s.fields (shift t d) (some {r with live:=false})) s.ver
  | fix (d : ℕ) (hd : d < 2^K) (r : Record) (owner : s.tab (shift t d)=some k)
      (entry : s.fields.entries (shift t d)=some r) (live : r.live) (en : ℕ) (le : en ≤ 2^K)
      (failed : Runs (recoverPrimary code Q (shift t d).val r.cls r.extent) (rows Q s.fields t) none (rows Q s.fields t) (2^K)) :
    Move Q code s k t false (putEntry (install s.fields t (shift t d).val r.cls en (symbols code r.cls (item s (k,r.cls)).words)) (shift t d) (some {r with extent:=en}))
      (Function.update s.ver (k,r.cls) (version s.fields t (shift t d).val r.cls en (symbols code r.cls (item s (k,r.cls)).words)))

def remember {K w : ℕ} (s : State K w) (y : Key w) :=
  if y∈CopyPool.keys s.pool then (s.fields.entries (s.slot y)).map Record.cls else none

theorem remember_eq {K w : ℕ} {s : State K w} {Q : ℕ} {code : Codebook w} {k : Key w} {t : Fin (2^K)}
    {del : Bool} {f vs} (m : Move Q code s k t del f vs) : remember (edit s f vs)=remember s := by
  funext y
  cases m with
  | stay => rfl
  | mark d hd r owner entry live =>
    by_cases eq : s.slot y=shift t d
    · simp [remember,edit,putEntry,eq,entry]
    · simp [remember,edit,putEntry,Function.update_of_ne eq]
  | fix d hd r owner entry live en le fail =>
    by_cases eq : s.slot y=shift t d
    · simp [remember,edit,putEntry,install,eq,entry]
    · simp [remember,edit,putEntry,install,Function.update_of_ne eq]

theorem extent {K w N T : ℕ} (setup : Setup N K T w) {code : Codebook w} (codeOK : GoodCode code)
    {s : State K w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ} (good : Good (fieldRadix N) code base home fp s)
    (volume : mass s.pool ≤ T) (k : Key w) (d : ℕ) (r : Record) (owner : s.tab (shift (home k) d)=some k)
    (entry : s.fields.entries (shift (home k) d)=some r) (en : ℕ)
    (failed : Runs (recoverPrimary code (fieldRadix N) (shift (home k) d).val r.cls r.extent) (rows (fieldRadix N) s.fields (home k))
      none (rows (fieldRadix N) s.fields (home k)) (2^K))
    (newGood : let x := (k,r.cls)
      let p := shift (home k) d
      let sy := symbols code r.cls (item s x).words
      let v := version s.fields (home k) p.val r.cls en sy
      Good (fieldRadix N) code base home fp (edit s (putEntry (install s.fields (home k) p.val r.cls en sy) p (some {r with extent:=en}))
        (Function.update s.ver x v))) : (s.ver (k,r.cls)).finish+dim r.cls ≤ en := by
  let x := (k,r.cls)
  let t := home k
  let p := shift t d
  let Q := fieldRadix N
  let sy := symbols code r.cls (item s x).words
  let newv := version s.fields t p.val r.cls en sy
  let f := putEntry (install s.fields t p.val r.cls en sy) p (some {r with extent:=en})
  let u := edit s f (Function.update s.ver x newv)
  have ⟨has,_,_,ex⟩ := good.current _ k owner r entry
  have id : s.slot k=p := same_slot good owner
  have cert := good.certified x has
  change Certified code s.fields _ t (s.slot k).val r.cls _ at cert
  rw [id] at cert
  have newer := newGood.certified x has
  change Certified code f (Function.update s.ver x newv x) t (s.slot k).val r.cls (item s x).words at newer
  rw [id,Function.update_self] at newer
  have within : r.extent ≤ 2^K := ex ▸ cert.1.bounded
  have rr := recover code Q p.val r.cls r.extent (rows Q s.fields t) (by simpa only [len] using within)
  have empty := (single_valued rr failed).1
  rw [ex] at empty
  have deficient := PrimaryDeficit.loss setup code codeOK s.fields (s.ver x) t p r.cls _ cert
    ((afford s.pool x has).trans volume) good.headers good.ids empty
  exact (PrimaryDeficit.repaint code s.fields (s.ver x) t p r.cls _ cert en _ good.ids newer).2 deficient

end CatalanHashing.Dynamic.ReadMove
end

section
namespace CatalanHashing.Dynamic.WriteMove
open ChooseBackup StoreNames StorePaint StorePost StoreCommit LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites PrimaryVersions BackupInvariant

noncomputable def outcome {K w : ℕ} (Q : ℕ) (code : Codebook w) (s : State K w) (k : Key w) (v : Value w)
    (t : Fin (2^K)) (tag : ℕ) (p : Fin (2^K)) (more : List Level) (l : Level) (j en : ℕ) : State K w :=
  let c := Nat.log 2 (itemLength k v)
  let a := replaced k v p.val
  let stored := writes Q t j l a s.fields
  let sy := symbols code c a.words
  let ver := version stored t p.val c en sy
  let painted := install stored t p.val c en sy
  next s (putEntry painted p (some (record k v tag c en))) more k c p v l (chunk t l j) ver

inductive Move {K w : ℕ} (Q : ℕ) (code : Codebook w) (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ)
    (s : State K w) (k : Key w) (v : Value w) : State K w → Prop where
  | commit (d en : ℕ) (hd : d < 2^K) (le : en ≤ 2^K) (more : List Level) (l : Level) (j : ℕ)
      (sel : Selection Q base home s k (Nat.log 2 (itemLength k v)) more l j) (slot : Slot s k (shift (home k) d))
      (free : k∉keys s.pool → shift (home k) d=shift (home k) (DirectoryAccess.first s.tab (home k))) :
    Move Q code base home fp s k v (outcome Q code s k v (home k) (fp k) (shift (home k) d) more l j en)

theorem remembers {K w : ℕ} {s : State K w} (Q : ℕ) (code : Codebook w) (k : Key w) (v : Value w) (t : Fin (2^K))
    (tag : ℕ) (p : Fin (2^K)) (more : List Level) (l : Level) (j en : ℕ) (slot : Slot s k p) :
    ReadMove.remember (outcome Q code s k v t tag p more l j en)=Function.update (ReadMove.remember s) k (some (Nat.log 2 (itemLength k v))) := by
  let c := Nat.log 2 (itemLength k v)
  let a := replaced k v p.val
  let stored := writes Q t j l a s.fields
  have frame := tail_fields t l j a.words.zipIdx (putBackup s.fields (shift t (l.offset (2^K) t.val j 0)) (a.head.encode Q))
  have ent : stored.entries=s.fields.entries := frame.2
  funext y; by_cases eq : y=k
  · subst y; simp [ReadMove.remember,outcome,next,keys,putEntry,record]
  · rw [Function.update_of_ne eq]
    have notEq := Ne.symm eq
    by_cases old : y∈keys s.pool
    · have nep := mt (slot y old).1 eq
      have was : y∈s.pool.image Prod.fst := old
      simp only [ReadMove.remember,outcome,next,keys,Finset.image_insert,Finset.mem_insert,eq,was,or_true,
        if_true,Function.update_of_ne eq,putEntry,install,Function.update_of_ne nep]
      change Option.map Record.cls (stored.entries (s.slot y))=_; rw [ent]
    · have no : y∉s.pool.image Prod.fst := old
      simp [ReadMove.remember,outcome,next,keys,eq,no]

theorem monotone_end {K w : ℕ} {Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {s u : State K w} {k : Key w} {v : Value w} (before : Good Q code base home fp s) (after : Good Q code base home fp u)
    (move : Move Q code base home fp s k v u) (y : Name w) (was : y∈s.pool) : (s.ver y).finish ≤ (u.ver y).finish := by
  cases move with
  | commit d en hd le more l j sel slot free =>
    let c := Nat.log 2 (itemLength k v)
    let x := (k,c)
    let p := shift (home k) d
    let a := replaced k v p.val
    let stored := writes Q (home k) j l a s.fields
    let sy := symbols code c a.words
    let vr := version stored (home k) p.val c en sy
    change _ ≤ (Function.update s.ver x vr y).finish
    by_cases eq : y=x
    · subst y; rw [Function.update_self]
      have id := (slot k (key_mem was)).2 rfl
      have cert := before.certified x was
      change Certified code s.fields _ (home k) (s.slot k).val c _ at cert
      rw [id] at cert
      have frame := tail_fields (home k) l j a.words.zipIdx (putBackup s.fields (shift (home k) (l.offset (2^K) (home k).val j 0)) (a.head.encode Q))
      have same := primary_same s.fields stored frame.1
      have prior : Certified code stored (s.ver x) (home k) p.val c (item s x).words := ⟨same ▸ cert.1,cert.2⟩
      have now := after.certified x (Finset.mem_insert_self ..)
      change Certified code _ (Function.update s.ver x vr x) (home k) (Function.update s.slot k p k).val c _ at now
      rw [Function.update_self,Function.update_self] at now
      simp only [outcome,x,c,item_self] at now
      have ids : ownersFit stored := by change ∀ z b a,stored.primary z=some (b,a) → _; rw [show stored.primary=s.fields.primary from frame.1]; exact before.ids
      exact (PrimaryDeficit.repaint code stored _ _ p c _ prior en a.words ids now).1
    · rw [Function.update_of_ne eq]

end CatalanHashing.Dynamic.WriteMove
end

section
open MeasureTheory CatalanHashing.Dynamic
open scoped ENNReal Classical
namespace UnitParking
universe u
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

theorem shift_shift {m : ℕ} (t : Fin m) (i j : ℕ) :
    shift (shift t i) j = shift t (i + j) := by
  apply Fin.ext
  change (((t.val + i) % m) + j) % m = (t.val + (i + j)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Express a cyclic distance in the coordinates of a cut at `t`. -/
theorem distance_from_cut {m : ℕ} (t a b : Fin m) :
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

theorem distance_self {m : ℕ} (t : Fin m) : cdist t t = 0 := by
  have ht := t.isLt
  simp [cdist, show t.val + m - t.val = m by omega]

theorem distance_eq_zero {m : ℕ} {t d : Fin m} (h : cdist t d = 0) : d = t := by
  rw [← shift_distance t d, h]
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt t.isLt]

theorem mem_scan {m : ℕ} (t d : Fin m) : d ∈ scanFrom t := by
  exact List.mem_map.mpr ⟨cdist t d, List.mem_range.mpr (distance_lt _ _), shift_distance _ _⟩

theorem sorted_scan {m : ℕ} (t : Fin m) :
    (scanFrom t).Pairwise (fun a b => cdist t a < cdist t b) := by
  rw [scanFrom, List.pairwise_map]
  apply List.Pairwise.imp_of_mem (S := fun i j => cdist t (shift t i) < cdist t (shift t j))
      _ List.pairwise_lt_range
  intro i j hi hj hij
  rwa [distance_shift _ _ (List.mem_range.mp hi), distance_shift _ _ (List.mem_range.mp hj)]

noncomputable def freeScan {m : ℕ} {ι : Type u}
    (occ : Occupancy m ι) (t : Fin m) : List (Fin m) :=
  (scanFrom t).filter (fun d => decide (occ d = none))

theorem mem_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t d : Fin m) :
    d ∈ freeScan occ t ↔ occ d = none := by
  simp [freeScan, mem_scan]

theorem sorted_freeScan {m : ℕ} {ι : Type u} (occ : Occupancy m ι) (t : Fin m) :
    (freeScan occ t).Pairwise (fun a b => cdist t a < cdist t b) :=
  (sorted_scan t).filter _

theorem mem_take_of_distance_le {m : ℕ} {ι : Type u} {occ : Occupancy m ι}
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


theorem home_prefix {m : ℕ} {ι : Type u} (len : ι → ℕ) (c : ι → Fin m)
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

theorem before_end {m : ℕ} {ι : Type*} {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x)
    {c : ι → Fin m} {occ : Occupancy m ι} (h : IsCatalanPlacement len c occ)
    {x : ι} {d e : Fin m} {i : ℕ} (hd : occ d = some (x,i))
    (he : occ e = some (x,len x - 1)) : cdist (c x) d ≤ cdist (c x) e := by
  obtain ⟨a,ha,_⟩ := h.1.2.1 x 0 (hlen x)
  have hi := h.1.1 d x i hd
  by_cases hl : i = len x - 1
  · subst i
    rw [(h.1.2.1 x _ hi).unique hd he]
  · have hde := h.1.2.2 x i _ a d e ha hd he (by omega)
    have hae := (h.2.2 x a e ha he).1
    rw [distance_from_cut (c x) a e, if_pos hae, distance_from_cut (c x) a d] at hde
    have := distance_lt (c x) e
    split at hde <;> omega


end UnitParking

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace UnitParking
universe u

variable {m : ℕ} {ι : Type u} [Fintype ι]

noncomputable def mass (len : ι → ℕ) (p : ι → Prop) : ℕ :=
  ∑ x ∈ Finset.univ.filter p, len x

noncomputable def words (len : ι → ℕ) (p : ι → Prop) : Finset (Σ _ : ι, ℕ) :=
  (Finset.univ.filter p).sigma fun x => Finset.range (len x)

@[simp] theorem word_mem {len : ι → ℕ} {p : ι → Prop} (x : ι) (j : ℕ) :
    Sigma.mk x j ∈ words len p ↔ p x ∧ j < len x := by simp [words]

theorem words_card (len : ι → ℕ) (p : ι → Prop) : (words len p).card = mass len p := by
  simp [words,mass,Finset.card_sigma]

/-- If all words of the selected items lie in a cell set, that set can hold their total length. -/
theorem mass_le_cells {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (p : ι → Prop) (s : Finset (Fin m))
    (inc : ∀ x j d, p x → occ d = some (x,j) → d ∈ s) : mass len p ≤ s.card := by
  rw [← words_card]
  let W := words len p
  have mem (w : ↥W) : p w.val.1 ∧ w.val.2 < len w.val.1 := (word_mem ..).mp w.property
  let loc (w : ↥W) := (hp.2.1 w.val.1 w.val.2 (mem w).2).choose
  have spec (w : ↥W) : occ (loc w) = some (w.val.1,w.val.2) := (hp.2.1 _ _ (mem w).2).choose_spec.1
  let f (w : ↥W) : ↥s := ⟨loc w, inc _ _ _ (mem w).1 (spec w)⟩
  have hinj : Function.Injective f := by
    intro w v hv
    have he : loc w = loc v := congrArg Subtype.val hv
    have hh := spec w
    rw [he,spec v] at hh
    obtain ⟨h1,h2⟩ := Prod.mk.inj (Option.some.inj hh)
    exact Subtype.ext (Sigma.ext h1.symm (heq_of_eq h2.symm))
  simpa [W] using Fintype.card_le_of_injective f hinj

/-- Count in the opposite direction by taking the unique word stored at each selected cell. -/
theorem cells_le_mass {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (p : ι → Prop) (s : Finset (Fin m))
    (inc : ∀ d ∈ s, ∃ x j, occ d = some (x,j) ∧ p x) : s.card ≤ mass len p := by
  rw [← words_card]
  let word (d : ↥s) : Σ _ : ι, ℕ := ⟨(inc d.val d.property).choose, (inc d.val d.property).choose_spec.choose⟩
  have spec (d : ↥s) : occ d.val = some ((word d).1, (word d).2) ∧ p (word d).1 :=
    (inc d.val d.property).choose_spec.choose_spec
  let f (d : ↥s) : ↥(words len p) := ⟨word d, (word_mem ..).mpr ⟨(spec d).2,hp.1 _ _ _ (spec d).1⟩⟩
  have hinj : Function.Injective f := by
    intro d e he
    have h1 := (spec d).1
    have h2 := (spec e).1
    have hw : word d = word e := congrArg Subtype.val he
    rw [← hw] at h2
    exact Subtype.ext ((hp.2.1 _ _ (hp.1 _ _ _ h1)).unique h1 h2)
  simpa using Fintype.card_le_of_injective f hinj

noncomputable def arc (q : Fin m) (n : ℕ) := (Finset.range n).image (shift q)

theorem arc_card (q : Fin m) {n : ℕ} (hn : n ≤ m) : (arc q n).card = n := by
  rw [arc, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj eq
  have a := distance_shift q i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)
  have b := distance_shift q j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn)
  rw [eq,b] at a
  exact a.symm

theorem arc_mem (q d : Fin m) {n : ℕ} (hn : n ≤ m) : d ∈ arc q n ↔ cdist q d < n := by
  constructor
  · rintro hd
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
    have h := Finset.mem_range.mp hk
    simpa [distance_shift q k (h.trans_le hn)] using h
  · intro h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr h,shift_distance q d⟩

theorem global_gap {len : ι → ℕ} {occ : Occupancy m ι} (hp : IsPlacement len occ)
    (room : ∑ x, len x < m) : ∃ z, occ z = none := by
  by_contra! h
  have b := cells_le_mass hp (fun _ => True) Finset.univ (by
    intro d _
    obtain ⟨⟨x,j⟩,hd⟩ := Option.ne_none_iff_exists'.mp (h d)
    exact ⟨x,j,hd,trivial⟩)
  simp [mass] at b
  omega

omit [Fintype ι] in
theorem word_path {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {x : ι} {d : Fin m} {j : ℕ} (hd : occ d = some (x,j)) :
    ∀ s, cdist (c x) s ≤ cdist (c x) d → occ s ≠ none := by
  obtain ⟨e,he,_⟩ := hp.1.2.1 x (len x - 1) (by have := hlen x; omega)
  obtain ⟨a,ha,_⟩ := hp.1.2.1 x 0 (hlen x)
  intro s hs
  simpa [shift_distance] using (hp.2.2 x a e ha he).2 (cdist (c x) s) (hs.trans (before_end hlen hp hd he))

omit [Fintype ι] in
theorem cut_word {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) {z d : Fin m} (hz : occ z = none) {x : ι} {j : ℕ}
    (hd : occ d = some (x,j)) : 0 < cdist z (c x) ∧ cdist z (c x) ≤ cdist z d := by
  have hn : ¬ cdist (c x) z ≤ cdist (c x) d := fun h => word_path hlen hp hd z h hz
  rw [distance_from_cut z (c x) z, distance_self, distance_from_cut z (c x) d] at hn
  split at hn <;> split at hn <;> omega

end UnitParking

open MeasureTheory CatalanHashing.Dynamic
open scoped Classical ENNReal
namespace UnitParking
universe u

variable {m : ℕ} {ι : Type u} [Fintype ι]

theorem mass_filter (len : ι → ℕ) (p : ι → Prop) [DecidablePred p] :
    mass len p = ∑ x ∈ Finset.univ.filter p, len x := by
  unfold mass
  congr 1
  ext x
  simp

omit [Fintype ι] in
theorem previous_gap {occ : Occupancy m ι} (gap : ∃ z, occ z = none) (d : Fin m) :
    ∃ z, occ z = none ∧ ∀ s, 0 < cdist z s → cdist z s ≤ cdist z d → occ s ≠ none := by
  let G := Finset.univ.filter (fun z => occ z = none)
  obtain ⟨z,hz,hmin⟩ := G.exists_min_image (fun z => cdist z d) (by
    obtain ⟨z,hz⟩ := gap; exact ⟨z,by simp [G,hz]⟩)
  refine ⟨z,(Finset.mem_filter.mp hz).2,?_⟩
  intro s hs hsd hem
  have h := hmin s (by simp [G,hem])
  rw [distance_from_cut z s d, if_pos hsd] at h
  omega

/-- A gap bounds the demand in every backward window. Conversely, the cells since the last gap witness excess demand at an occupied cell. -/
theorem load_iff {len : ι → ℕ} (hlen : ∀ x, 1 ≤ len x) {c : ι → Fin m} {occ : Occupancy m ι}
    (hp : IsCatalanPlacement len c occ) (room : ∑ x, len x < m) (d : Fin m) :
    loadOccupied len c d ↔ occ d ≠ none := by
  constructor
  · rintro ⟨j,hj,hjlt⟩ hem
    let s := (arc d (m-j))ᶜ
    have hcard : s.card = j := by simp [s,Finset.card_compl,arc_card d (Nat.sub_le m j)]; omega
    have bound := mass_le_cells hp.1 (fun x => cdist (c x) d ≤ j) s (by
      intro x i e hx he
      obtain ⟨hpos,hle⟩ := cut_word hlen hp hem he
      rw [distance_from_cut d (c x) d,distance_self,if_neg (by omega)] at hx
      change e ∈ (arc d (m-j))ᶜ
      rw [Finset.mem_compl,arc_mem d e (Nat.sub_le m j)]
      omega)
    rw [hcard] at bound
    apply Nat.not_lt_of_ge bound
    rwa [mass_filter]
  · intro hd
    obtain ⟨z,hz,fill⟩ := previous_gap (global_gap hp.1 room) d
    let k := cdist z d
    have hk : k < m := distance_lt .. 
    have hpos : 0 < k := Nat.pos_of_ne_zero (fun e => hd ((distance_eq_zero e) ▸ hz))
    let s := (arc z (k+1)).erase z
    have hzmem := (arc_mem z z (n := k+1) (by omega)).mpr (by rw [distance_self]; omega)
    have hcard : s.card = k := by
      rw [Finset.card_erase_of_mem hzmem,arc_card z (by omega)]; omega
    have bound := cells_le_mass hp.1 (fun x => cdist (c x) d ≤ k-1) s (by
      intro e he
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp he
      have hle := (arc_mem z e (by omega)).mp hm
      have hep : 0 < cdist z e := Nat.pos_of_ne_zero (fun eq => hne (distance_eq_zero eq))
      obtain ⟨⟨x,j⟩,ho⟩ := Option.ne_none_iff_exists'.mp (fill e hep (by omega))
      obtain ⟨cxpos,cxle⟩ := cut_word hlen hp hz ho
      refine ⟨x,j,ho,?_⟩
      rw [distance_from_cut z (c x) d, if_pos (show cdist z (c x) ≤ cdist z d by change _ ≤ k; omega)]
      change k - _ ≤ k-1
      omega)
    rw [hcard] at bound
    refine ⟨k-1,by omega,?_⟩
    have hless : k-1 < k := by omega
    rw [mass_filter] at bound
    exact hless.trans_le bound


end UnitParking


namespace DescriptorGaps
open UnitParking CatalanHashing.Dynamic.WindowCharges

private theorem gap_le_size {G : ℕ} (P : Fin G → Prop) (q : Fin G) : gap P q ≤ G := by
  unfold gap
  classical
  cases h : (List.range G).find? (fun j => decide (¬ P (shift q j))) with
  | none => exact le_rfl
  | some n => exact (List.mem_range.mp (List.find?_range_eq_some.mp h).2.1).le

private theorem gap_le_hole {G : ℕ} (P : Fin G → Prop) (q : Fin G) {j : ℕ} (hj : j<G)
    (hh : ¬P (shift q j)) : gap P q ≤ j := by
  classical
  unfold gap
  cases eq : (List.range G).find? (fun d => decide (¬P (shift q d))) with
  | none => have bad := List.find?_range_eq_none.mp eq j hj; simp [hh] at bad
  | some n =>
    change n ≤ j
    by_contra! h
    have bad := (List.find?_range_eq_some.mp eq).2.2 j h
    simp [hh] at bad

private theorem gap_run {G : ℕ} (P Q : Fin G → Prop) (q : Fin G) (inc : ∀ x, P x → Q x) :
    gap P q ≤ runLength Q q := by
  classical
  have z : shift q 0 = q := by apply Fin.ext; simp [shift,Nat.mod_eq_of_lt q.isLt]
  have zb : shiftBack q 0 = q := by apply Fin.ext; simp [shiftBack,Nat.mod_eq_of_lt q.isLt]
  by_cases hit : Q q
  · simp only [runLength,not_not.mpr hit,if_false]
    cases front : (List.range G).find? (fun j => decide (¬Q (shift q j))) with
    | none => exact gap_le_size _ _
    | some f =>
      cases back : (List.range G).find? (fun j => decide (¬Q (shiftBack q j))) with
      | none => exact gap_le_size _ _
      | some b =>
        have stop := List.find?_range_eq_some.mp front
        have hf : ¬Q (shift q f) := by simpa using stop.1
        have bound := gap_le_hole P q (List.mem_range.mp stop.2.1) (fun hh => hf (inc _ hh))
        have hb : b ≠ 0 := by
          rintro rfl
          have bad := (List.find?_range_eq_some.mp back).1
          simp [zb,hit] at bad
        change gap P q ≤ f+b-1
        exact bound.trans (by omega)
  · rw [runLength,if_pos hit]
    exact gap_le_hole P q (Nat.zero_lt_of_lt q.isLt) (fun h => hit (z ▸ inc _ h))

end DescriptorGaps

open UnitParking DescriptorGaps CatalanHashing.Dynamic.WindowCharges
open scoped NNReal Classical
namespace Envelope
variable {m : ℕ} {ι : Type} [Fintype ι]

private theorem counting (owner : Fin m → Option ι) (len : ι → ℕ)
    (cap : ∀ y,(Finset.univ.filter (fun d => owner d=some y)).card ≤ len y)
    (cells : Finset (Fin m)) (labels : Finset ι)
    (located : ∀ d∈cells, ∃ y ∈ labels, owner d=some y) :
    cells.card ≤ ∑ y ∈ labels, len y := by
  let fiber (y : ι) := Finset.univ.filter (fun d => owner d=some y)
  have sub : cells ⊆ labels.biUnion fiber := by
    intro d hd
    obtain ⟨y,hy,eq⟩ := located d hd
    exact Finset.mem_biUnion.mpr ⟨y,hy,by simp [fiber,eq]⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun y _ => cap y)))

private theorem dominate (owner : Fin m → Option ι) (len : ι → ℕ) (c : ι → Fin m)
    (cap : ∀ y,(Finset.univ.filter (fun d => owner d=some y)).card ≤ len y)
    (path : ∀ d y, owner d=some y → ∀ e, cdist (c y) e ≤ cdist (c y) d → owner e≠none)
    (room : ∑ y,len y < m) (d : Fin m) (occupied : owner d ≠ none) : loadOccupied len c d := by
  have existsGap : ∃ z, owner z=none := by
    by_contra! full
    have h := counting owner len cap Finset.univ Finset.univ (fun e _ => by
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (full e)
      exact ⟨y,Finset.mem_univ _,hy⟩)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    omega
  let o : Occupancy m ι := fun e => (owner e).map (fun y => (y,0))
  have gap : ∃ z,o z=none := by obtain ⟨z,hz⟩ := existsGap; exact ⟨z,by simp [o,hz]⟩
  obtain ⟨z,hz,hfill⟩ := previous_gap gap d
  have hole : owner z=none := by simpa [o] using hz
  let k := cdist z d
  have kp : 0<k := Nat.pos_of_ne_zero (fun h => occupied ((distance_eq_zero h) ▸ hole))
  have km : k < m := distance_lt .. 
  let cells := (arc z (k+1)).erase z
  have hzmem := (arc_mem z z (n:=k+1) (by omega)).mpr (by rw [distance_self]; omega)
  have num : cells.card=k := by rw [Finset.card_erase_of_mem hzmem,arc_card z (by omega)]; omega
  let labels := Finset.univ.filter (fun y => cdist (c y) d ≤ k-1)
  have bound := counting owner len cap cells labels (by
    intro e he
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp he
    have upto := (arc_mem z e (by omega)).mp inside
    have pos : 0<cdist z e := Nat.pos_of_ne_zero (fun eq => ne (distance_eq_zero eq))
    have filled : owner e≠none := by simpa [o] using hfill e pos (by omega)
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp filled
    have noCross : ¬ cdist (c y) z ≤ cdist (c y) e := fun h => path e y hy z h hole
    rw [distance_from_cut z (c y) z,distance_self,distance_from_cut z (c y) e] at noCross
    have first : 0<cdist z (c y) ∧ cdist z (c y) ≤ cdist z e := by split at noCross <;> split at noCross <;> omega
    refine ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hy⟩
    rw [distance_from_cut z (c y) d, if_pos (show cdist z (c y) ≤ cdist z d by change _≤k; omega)]
    change k - _ ≤ k-1; omega)
  rw [num] at bound
  exact ⟨k-1,by omega,(show k-1<k by omega).trans_le bound⟩

private theorem prefix_bound (O : Fin m → Prop) (q : Fin m) (n : ℕ) (hn : n ≤ m)
    (path : ∀ j<n, O (shift q j)) : n ≤ runLength O q := by
  apply le_trans _ (gap_run O O q (fun _ h => h))
  cases found : (List.range m).find? (fun j => decide (¬ O (shift q j))) with
  | none => simpa only [gap,found,Option.getD_none] using hn
  | some j =>
    have no := (List.find?_range_eq_some.mp found).1
    have off : n≤j := by by_contra! h; simpa [path j h] using no
    simpa only [gap,found,Option.getD_some] using off

private theorem simple_load [NeZero m] (len : ι → ℕ) (hp : ∀ x,1≤len x) (hm : ∑ x,len x < m)
    (h : ι → unitInterval) (x : ι) (maximal : ∀ y, len y≤len x) :
    runLengthHY m len h x = runLength (loadOccupied len (fun y => canonical m (h y))) (canonical m (h x)) := by
  let J := {y : ι // len y ≤ len x}
  let l := fun y : J => len y.val
  let c := fun y : J => canonical m (h y.val)
  let ord := simpleOrder l (fun y : J => h y.val)
  have total (f : ι → ℕ) : ∑ y : J,f y.val = ∑ y,f y := by
    let equiv : J ≃ ι := Equiv.subtypeUnivEquiv maximal
    exact Equiv.sum_comp equiv f
  have room : ∑ y,l y < m := (total len).trans_lt hm
  have perm : ord.Perm (Finset.univ : Finset J).toList := List.mergeSort_perm _ _
  have nd := perm.nodup_iff.mpr (Finset.nodup_toList _)
  obtain ⟨place,nesting⟩ := lemma_3_3 l (fun y => hp y.val) c ord nd (fun y => perm.mem_iff.mpr (by simp)) room
  have complete : IsCatalanPlacement l c (bottomUp l c ord) := ⟨place,nesting,(home_prefix l c ord nd).2⟩
  change runLength (Occupied (bottomUp l c ord)) _ = _
  congr 1
  funext d
  apply propext
  rw [show Occupied (bottomUp l c ord) d ↔ loadOccupied l c d from (load_iff (len:=l) (c:=c) (fun y : J => hp y.val) complete room d).symm]
  have same (j : ℕ) : (∑ y ∈ Finset.univ.filter (fun y : J => cdist (c y) d ≤ j),l y) =
       ∑ y ∈ Finset.univ.filter (fun y => cdist (canonical m (h y)) d ≤ j),len y := by
    rw [Finset.sum_filter,Finset.sum_filter]
    exact total (fun y => if cdist (canonical m (h y)) d ≤ j then len y else 0)
  simp only [loadOccupied,same]

private theorem meas (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'; intro z
  have hh : Measurable fun u : unitInterval => min ⌊(m:ℝ)*(u:ℝ)⌋₊ (m-1) := by fun_prop
  convert hh (measurableSet_singleton z.val) using 1
  ext u; exact Fin.ext_iff
end Envelope
open Envelope
theorem three_quarters :
    ∃ C : ℝ≥0, ∀ (w m : ℕ) [NeZero m] (ι : Type) [Fintype ι]
      (key : ι → Key w), Function.Injective key → ∀ (len : ι → ℕ), (∀ y, 1 ≤ len y) →
      4*(∑ y, len y) ≤ 3*m → ∀ x : ι, (∀ y, len y ≤ len x) →
      ∃ R : Omega w → ℕ, Measurable R ∧
        (∫⁻ ω, (R ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤ C*(len x : ℝ≥0∞) ∧
        (∫⁻ ω, (R ω : ℝ≥0∞)^2 ∂(omegaMeasure w)) ≤ C*(len x : ℝ≥0∞)^2 ∧
        ∀ (ω : Omega w) (owner : Fin m → Option ι),
          let c := fun y => canonical m (ω (0,key y))
          (∀ y, (Finset.univ.filter (fun d => owner d=some y)).card ≤ len y) →
          (∀ d y, owner d=some y → ∀ e, cdist (c y) e ≤ cdist (c y) d → owner e≠none) →
          ∀ n ≤ m, (∀ j<n, owner (shift (c x) j)≠none) → n ≤ R ω := by
  obtain ⟨c,bound⟩ := lemma_4_2 (3/4) (by norm_num)
  refine ⟨c.toNNReal,?_⟩
  intro w m _ ι _ key inj len pos small x maximal
  have room : ∑ y,len y < m := by have := NeZero.pos m; omega
  have loadOK : ∑ y,(len y:ℝ) ≤ (3/4)*(m:ℝ) := by
    have b : (4:ℝ)*∑ y,(len y:ℝ) ≤ 3*m := by exact_mod_cast small
    linarith
  let homes (h : ι → unitInterval) (y : ι) := canonical m (h y)
  let evaluate (c : ι → Fin m) := runLength (loadOccupied len c) (c x)
  have measurableR : Measurable fun h => evaluate (homes h) :=
    (measurable_of_finite evaluate).comp (measurable_pi_lambda _ (fun y => (meas m).comp (measurable_pi_apply y)))
  let project (ω : Omega w) (y : ι) := ω (0,key y)
  have mp : MeasurePreserving project (omegaMeasure w) (Measure.pi fun _ => volume) := by
    refine ⟨by dsimp [project]; fun_prop,?_⟩
    unfold omegaMeasure
    rw [Measure.map_infinitePi_infinitePi_of_inj,Measure.infinitePi_eq_pi]
    intro y z eq; exact inj (congrArg Prod.snd eq)
  let R (ω : Omega w) := evaluate (homes (project ω))
  have mR : Measurable R := measurableR.comp mp.measurable
  have model := bound m ι len pos loadOK x
  simp_rw [simple_load len pos room _ x maximal] at model
  have m1 : Measurable fun h => (evaluate (homes h) : ℝ≥0∞) := (measurable_of_countable _).comp measurableR
  have m2 := m1.pow_const 2
  refine ⟨R,mR,?_,?_,?_⟩
  · exact (mp.lintegral_comp m1).le.trans (by simpa [evaluate,homes,ENNReal.ofReal] using (show _ ≤ (ENNReal.ofReal c)*_ from (by simpa [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ len x)] using model.1)))
  · have high := model.2
    rw [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ (len x:ℝ)^2),ENNReal.ofReal_pow (by positivity)] at high
    exact (mp.lintegral_comp m2).le.trans (by simpa [evaluate,homes,ENNReal.ofReal] using high)
  · intro ω owner
    dsimp only
    intro capacity path n bounded full
    apply prefix_bound _ _ n bounded
    intro j hj
    exact dominate owner len _ capacity path room _ (full j hj)

namespace CatalanHashing.Dynamic.ProbeEnvelopes
open scoped NNReal ENNReal Classical
open MeasureTheory

/-- A common envelope for every partial unit-record placement. The observed key
may be external to the fixed population and may hash to either side of a run. -/
theorem unit_probe :
    ∃ C : ℝ≥0, ∀ (w m : ℕ) [NeZero m] (S : Finset (Key w)), 2*S.card ≤ m →
      ∀ k : Key w, ∃ R : Omega w → ℕ, Measurable R ∧
      (∫⁻ ω, (R ω : ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C ∧
      ∀ (ω : Omega w) (owner : Fin m → Option (Key w)),
        (∀ d y, owner d=some y → y∈S) →
        (∀ y d e, owner d=some y → owner e=some y → d=e) →
        (∀ d y, owner d=some y → ∀ e, cdist (canonical m (ω (0,y))) e ≤ cdist (canonical m (ω (0,y))) d → owner e≠none) →
        ∀ n ≤ m, (∀ j<n, owner (shift (canonical m (ω (0,k))) j)≠none) → n ≤ R ω := by
  classical
  obtain ⟨C,bound⟩ := three_quarters
  refine ⟨max 9 C,?_⟩
  intro w m inst S load k
  by_cases small : m<4
  · refine ⟨fun _ => 3,measurable_const,?_,fun _ _ _ _ _ _ hn _ => by dsimp only; omega⟩
    have nine : (9:ℝ≥0∞)≤((max 9 C : ℝ≥0):ℝ≥0∞) := by exact_mod_cast le_max_left (9:ℝ≥0) C
    calc _ = 9 := by norm_num [omegaMeasure]
         _ ≤ _ := nine
  let J := insert k S
  have cap : 4*J.card≤3*m := by have := Finset.card_insert_le k S; dsimp only [J]; omega
  let tag : J := ⟨k,Finset.mem_insert_self ..⟩
  obtain ⟨R,mR,_,mom,all⟩ := bound w m J Subtype.val Subtype.val_injective (fun _ => 1) (by simp)
    (by simpa using cap) tag (by simp)
  refine ⟨R,mR,?_,?_⟩
  · exact (by simpa using mom : (∫⁻ ω, (R ω : ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C).trans (by exact_mod_cast le_max_right (9:ℝ≥0) C)
  intro ω owner support unique path n hn fill
  let tagged (d : Fin m) : Option J := (owner d).bind fun x => if h : x∈J then some ⟨x,h⟩ else none
  have faithful (d : Fin m) (y : J) : tagged d=some y ↔ owner d=some y.val := by
    cases ho : owner d with
    | none => simp [tagged,ho]
    | some a =>
      have hj : a∈J := Finset.mem_insert_of_mem (support d a ho)
      simp [tagged,ho,hj,Subtype.ext_iff]
  have empty (d : Fin m) : tagged d=none ↔ owner d=none := by
    cases ho : owner d with
    | none => simp [tagged,ho]
    | some a =>
      have hj : a∈J := Finset.mem_insert_of_mem (support d a ho)
      simp [tagged,ho,hj]
  refine all ω tagged ?_ ?_ n hn ?_
  · intro y
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha hb
    exact unique y.val a b ((faithful a y).mp ha) ((faithful b y).mp hb)
  · intro d y hy e close he
    exact path d y.val ((faithful d y).mp hy) e close ((empty e).mp he)
  · intro j hj h
    exact fill j hj ((empty _).mp h)
end CatalanHashing.Dynamic.ProbeEnvelopes
end

section
open MeasureTheory
open scoped BigOperators NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.WindowMoments

/-- Second moment of a weighted sum of possibly dependent probe lengths. -/
theorem weighted {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset ι) (w : ι→ℕ)
    (X : ι→Ω→ℕ) (C : ℝ≥0∞) (meas : ∀ i∈I,Measurable (X i))
    (bound : ∀ i∈I,(∫⁻ z, (X i z:ℝ≥0∞)^2 ∂μ) ≤ C) :
    (∫⁻ z, ((∑ i∈I,w i*X i z : ℕ):ℝ≥0∞)^2 ∂μ) ≤ C*((∑ i∈I,w i : ℕ):ℝ≥0∞)^2 := by
  let W := ∑ i∈I,w i
  have point (z : Ω) : (∑ i∈I,w i*X i z)^2 ≤ W*∑ i∈I,w i*(X i z)^2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro i _; exact le_of_eq (by ring)
  have m (i : ι) (hi : i∈I) : Measurable fun z => (w i:ℝ≥0∞)*(X i z:ℝ≥0∞)^2 :=
    (((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (meas i hi)).pow_const 2).const_mul _
  calc
    _ ≤ ∫⁻ z, (W:ℝ≥0∞)*∑ i∈I,(w i:ℝ≥0∞)*(X i z:ℝ≥0∞)^2 ∂μ := by
      apply lintegral_mono; intro z; dsimp only; exact_mod_cast point z
    _ = (W:ℝ≥0∞)*∑ i∈I,(w i:ℝ≥0∞)*(∫⁻ z,(X i z:ℝ≥0∞)^2 ∂μ) := by
      rw [lintegral_const_mul' _ _ (by simp),lintegral_finsetSum I m]
      congr 1; apply Finset.sum_congr rfl; intro i _; exact lintegral_const_mul' _ _ (by simp)
    _ ≤ (W:ℝ≥0∞)*∑ i∈I,(w i:ℝ≥0∞)*C := by
      gcongr with i hi; exact bound i hi
    _ = _ := by rw [←Finset.sum_mul]; push_cast; dsimp only [W]; push_cast; ring

/-- Restore counts need no independence from the backup search. If n restorations
have advanced an endpoint by nD, the expected product with the maximum backup
cost is bounded by one insertion budget of order Dg. -/
theorem restore {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (D g : ℕ) (dpos : 0<D) (gpos : 0<g)
    (R B n : Ω→ℕ) (mR : Measurable R) (C : ℝ≥0∞)
    (hr : (∫⁻ z,(R z:ℝ≥0∞)^2 ∂μ) ≤ C*(D:ℝ≥0∞)^2)
    (hb : (∫⁻ z,(B z:ℝ≥0∞)^2 ∂μ) ≤ C*((D:ℝ≥0∞)*g)^2)
    (paid : ∀ z,n z*D≤R z) :
    (∫⁻ z, ((n z*B z:ℕ):ℝ≥0∞) ∂μ) ≤ (2*C)*((D:ℝ≥0∞)*g) := by
  have pos : (D:ℝ≥0∞)*g≠0 := by positivity
  have finite : (D:ℝ≥0∞)*g≠⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  apply (ENNReal.mul_le_mul_iff_right pos finite).mp
  have point (z : Ω) : (D*g)*(n z*B z) ≤ g^2*(R z)^2 + (B z)^2 := by
    have le := Nat.mul_le_mul_right (g*B z) (paid z)
    have am : g*R z*B z ≤ (g*R z)^2+(B z)^2 := by
      rcases le_total (g*R z) (B z) with h|h
      · nlinarith [Nat.mul_le_mul_right (B z) h]
      · nlinarith [Nat.mul_le_mul_left (g*R z) h]
    calc _ = (n z*D)*(g*B z) := by ring
         _ ≤ R z*(g*B z) := le
         _ ≤ _ := by nlinarith [am]
  have mg : Measurable fun z => (g:ℝ≥0∞)^2*(R z:ℝ≥0∞)^2 :=
    (((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp mR).pow_const 2).const_mul _
  calc
    _ = ∫⁻ z, ((D:ℝ≥0∞)*g)*((n z*B z:ℕ):ℝ≥0∞) ∂μ := (lintegral_const_mul' _ _ finite).symm
    _ ≤ ∫⁻ z, (g:ℝ≥0∞)^2*(R z:ℝ≥0∞)^2+(B z:ℝ≥0∞)^2 ∂μ := by
      apply lintegral_mono; intro z; dsimp only; exact_mod_cast point z
    _ = (g:ℝ≥0∞)^2*(∫⁻ z,(R z:ℝ≥0∞)^2 ∂μ)+(∫⁻ z,(B z:ℝ≥0∞)^2 ∂μ) := by
      rw [lintegral_add_left mg,lintegral_const_mul' _ _ (by simp)]
    _ ≤ (g:ℝ≥0∞)^2*(C*(D:ℝ≥0∞)^2)+C*((D:ℝ≥0∞)*g)^2 := by gcongr
    _ = _ := by ring

end CatalanHashing.Dynamic.WindowMoments
end

section
namespace CatalanHashing.Dynamic.ClassSpans
open BackupLevels ClassPlan AllocationPlan
open scoped BigOperators Classical

private theorem geometric (k : ℕ) :
    (∑ j∈Finset.range (k+1), (2:ℕ)^j)+1=2*2^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ,pow_succ]; omega

/-- The sum of squared-moment scales requires just the initial stride: the
address ranges of a class's later levels form a geometric series. -/
theorem span_sum {K c n : ℕ} {base : ℕ→ℕ} {ls : List Level} (h : Shape K base c n ls) :
    (ls.map Level.span).sum ≤ 2*(2^(c+2)*2^(base c)) := by
  let d := depthAt K base c 0
  have nexp (j : ℕ) (hj : j < ls.length) : j ≤ d := by
    have mem : j∈ls.map Level.level := by rw [h.indices]; simp [hj]
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
    exact (h.fields l hl).2.2.1
  have stride (l : Level) (hl : l∈ls) : l.span = 2^(c+2)*2^(d-l.level) := by
    obtain ⟨same,dep,_,_,_⟩ := h.fields l hl
    simp [Level.span,Level.width,Level.stride,same,dep,d,depthAt]
  have list : ls.map Level.span = (ls.map Level.level).map (fun j => 2^(c+2)*2^(d-j)) := by
    rw [List.map_map]; apply List.map_congr_left; exact stride
  rw [list,h.indices,List.map_reverse,List.sum_reverse]
  have range_sum (N : ℕ) : ((List.range N).map (fun j => 2^(c+2)*2^(d-j))).sum =
      ∑ j∈Finset.range N,2^(c+2)*2^(d-j) := by
    induction N with
    | zero => simp
    | succ i ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  rw [range_sum,←Finset.mul_sum]
  let J := (Finset.range ls.length).image (fun j => d-j)
  have inject : ∀ a∈Finset.range ls.length,∀ b∈Finset.range ls.length,d-a=d-b → a=b := by
    intro a ha b hb e
    have := nexp _ (Finset.mem_range.mp ha); have := nexp _ (Finset.mem_range.mp hb); omega
  have reindex : ∑ i∈J, 2^i=∑ j∈Finset.range ls.length,2^(d-j) := Finset.sum_image inject
  have sub : J⊆Finset.range (d+1) := by
    intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (by omega)
  have sumle := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _) (f:=fun j => (2:ℕ)^j)
  have dd : d ≤ base c := by simp [d,depthAt]
  have bound : (∑ j∈Finset.range ls.length,2^(d-j)) ≤ 2*2^(base c) := by
    rw [←reindex]
    refine sumle.trans ?_
    have g := geometric d
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) dd
    omega
  calc _ ≤ 2^(c+2)*(2*2^(base c)) := Nat.mul_le_mul_left _ bound
       _ = _ := by ring

end CatalanHashing.Dynamic.ClassSpans
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.HistoricalBackup
open BackupLevels AllocationPlan ClassPlan BufferTraceCorrect BackupParking WindowCharges
open CopyPool LayoutState DeletionLane

theorem probability (w : ℕ) : IsProbabilityMeasure (omegaMeasure w) := by unfold omegaMeasure; infer_instance

theorem capped_mean {w : ℕ} {R : Omega w→ℕ} (m : Measurable R) (C : ℝ≥0)
    (bound : (∫⁻ ω,(R ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C) :
    (∫⁻ ω,((R ω+2:ℕ):ℝ≥0∞)^2 ∂omegaMeasure w) ≤ 4*C+8 := by
  haveI := probability w
  have meas : Measurable (fun ω => (4:ℝ≥0∞)*(R ω:ℝ≥0∞)^2) :=
    (((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp m).pow_const 2).const_mul _
  calc
    _ ≤ ∫⁻ ω,(4*(R ω:ℝ≥0∞)^2+8) ∂omegaMeasure w := by
      apply lintegral_mono; intro ω; dsimp only
      exact_mod_cast (show (R ω+2)^2 ≤ 4*(R ω)^2+8 by nlinarith [Nat.zero_le ((R ω-1)^2),Nat.mul_self_le_mul_self (show 1 ≤ R ω+1 by omega)])
    _ = 4*(∫⁻ ω,(R ω:ℝ≥0∞)^2 ∂omegaMeasure w)+8 := by
      rw [lintegral_add_left meas,lintegral_const_mul' _ _ (by norm_num)]; simp
    _ ≤ _ := by gcongr

theorem uniform_chunk {K w : ℕ} (l : Level) (fit : l.depth+l.cls+2 ≤ K) (ω : Omega w) (k : Key w) :
    chunkHome l K (homeAt K ω k).val=@canonical (l.chunks K) ⟨(BackupAddresses.chunks_pos ..).ne'⟩ (ω (0,k)) := by
  haveI : NeZero (l.chunks K) := ⟨(BackupAddresses.chunks_pos ..).ne'⟩
  have eq := group_home (G:=l.chunks K) l.span (span_pos l) ω k
  rw [geometry l K fit] at eq
  have same : (homeAt K ω k).val=WindowRouting.home (2^K) ω k := by
    change min _ _=min _ _; rw [min_comm]; rfl
  apply Fin.ext
  change ((homeAt K ω k).val/l.span)%l.chunks K=_
  rw [same,eq,Nat.mod_eq_of_lt (canonical _ _).isLt]

theorem parking :
    ∃ C : ℝ≥0,∀ (w M : ℕ) [NeZero M] (S : Finset (Key w)),2*S.card ≤ M → ∀ k : Key w,
      ∃ Z : Omega w→ℕ,Measurable Z ∧ (∫⁻ ω,(Z ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C ∧
        ∀ ω (P : Finset (Key w)) (t : Fin M→Option (Key w)),P⊆S →
          Placed (fun y => canonical M (ω (0,y))) P t →
          gap (fun z => t z≠none) (canonical M (ω (0,k)))+2 ≤ Z ω := by
  obtain ⟨C,estimate⟩ := ProbeEnvelopes.unit_probe
  refine ⟨4*C+8,?_⟩
  intro w M inst S room k
  obtain ⟨R,meas,square,all⟩ := estimate w M S room k
  refine ⟨fun ω => R ω+2,meas.add_const _,by simpa using capped_mean meas C square,?_⟩
  intro ω P t sub placed
  have m := Finset.card_le_card sub
  have pos : 0 < M := NeZero.pos M
  obtain ⟨lt,_,prior⟩ := first_empty placed (by omega) (canonical M (ω (0,k)))
  refine Nat.add_le_add_right (all ω t ?_ ?_ ?_ _ lt.le prior) 2
  · intro p y own; exact sub ((placed.support y).2 ⟨p,own⟩)
  · intro y p q; exact placed.unique y p q
  · intro p y hp e le none
    have path := placed.path y p hp (cdist (canonical M (ω (0,y))) e) le
    exact path (by simpa only [shift_distance] using none)

def Sim (a b : Level) := a.cls=b.cls ∧ a.level=b.level ∧ a.depth=b.depth
theorem sim_span {a b : Level} (eq : Sim a b) : a.span=b.span := by simp [Level.span,Level.width,Level.stride,eq.1,eq.2.2]
theorem sim_chunks (K : ℕ) {a b : Level} (eq : Sim a b) : a.chunks K=b.chunks K := by simp [Level.chunks,eq.1,eq.2.2]

theorem class_bound :
    ∃ C : ℝ≥0,∀ (K w c : ℕ) (base : ℕ→ℕ) (Ls : List Level) (pop : Level→Finset (Key w)) (n : ℕ),
      Shape K base c n Ls → (∀ l∈Ls,2*(pop l).card ≤ l.chunks K) → ∀ k : Key w,
      ∃ B : Omega w→ℕ,Measurable B ∧ (∫⁻ ω,(B ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C*((2^(c+1)*2^(base c):ℕ):ℝ≥0∞)^2 ∧
      ∀ l∈Ls, ∀ ω (P : Finset (Key w)) (tab : Fin (l.chunks K)→Option (Key w)), P⊆pop l →
        l.depth+l.cls+2 ≤ K → Placed (fun y => chunkHome l K (homeAt K ω y).val) P tab →
        (gap (fun z => tab z≠none) (chunkHome l K (homeAt K ω k).val)+2)*l.span ≤ B ω := by
  classical
  obtain ⟨C,park⟩ := parking
  refine ⟨16*C,?_⟩
  intro K w c base ls pop n shape room k
  let L := Fin ls.length
  let atL (i : L) := ls[i.val]'i.isLt
  have mk (i : L) := @park w ((atL i).chunks K) ⟨(BackupAddresses.chunks_pos ..).ne'⟩ (pop (atL i)) (room _ (List.getElem_mem i.isLt)) k
  let Z (i : L) := (mk i).choose
  let W (i : L) := (atL i).span
  let B (ω : Omega w) := ∑ i : L,W i*Z i ω
  have spec (i : L) := (mk i).choose_spec
  have meas (i : L) : Measurable (Z i) := (spec i).1
  have ws : (∑ i : L,W i)=(ls.map Level.span).sum := by
    rw [←List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [L,W,atL]
  have scale := ClassSpans.span_sum shape
  rw [←ws] at scale
  have bound := WindowMoments.weighted (omegaMeasure w) Finset.univ W Z (C:ℝ≥0∞)
    (fun i _ => meas i) (fun i _ => (spec i).2.1)
  refine ⟨B,Finset.measurable_sum _ (fun i _ => (meas i).const_mul _),?_,?_⟩
  · apply bound.trans
    have scale' : (∑ i : L,W i) ≤ 4*(2^(c+1)*2^(base c)) := by
      rw [show c+2=(c+1)+1 by omega,pow_succ] at scale
      exact scale.trans_eq (by ring)
    calc _ ≤ (C:ℝ≥0∞)*((4*(2^(c+1)*2^(base c)):ℕ):ℝ≥0∞)^2 := by gcongr
         _ = _ := by push_cast; ring
  · intro l mem ω P tab sub fit placed
    obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp mem
    subst l
    let ix : L := ⟨i,hi⟩
    let m := (atL ix).chunks K
    haveI : NeZero m := ⟨(BackupAddresses.chunks_pos ..).ne'⟩
    have typed : Placed (fun y => canonical m (ω (0,y))) P tab := by
      simp only [uniform_chunk _ fit] at placed; exact placed
    have single := (spec ix).2.2 ω P tab sub typed
    have expense := Nat.mul_le_mul_right (W ix) single
    have term := Finset.single_le_sum (f:=fun i : L => W i*Z i ω) (s:=Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ix)
    rw [uniform_chunk _ fit]
    have est : (WindowCharges.gap (fun z => tab z≠none) (canonical m (ω (0,k)))+2)*W ix ≤ W ix*Z ix ω := by
      rw [Nat.mul_comm (W ix) (Z ix ω)]; exact expense
    exact est.trans term

end CatalanHashing.Dynamic.HistoricalBackup
end

section
namespace CatalanHashing.Dynamic.AllocationHistory
open StoreNames LayoutState LayoutMaintenance CopyPool BufferAction BufferImage BackupLevels ReadMove

structure Plan (w : ℕ) where
  pool : Finset (Name w)
  levels : List Level
  assigned : Name w→ℕ
  latest : Key w→Option ℕ

def project {K w : ℕ} (s : State K w) : Plan w := ⟨s.pool,s.levels,s.levelOf,remember s⟩
def empty (w : ℕ) : Plan w := ⟨∅,[],fun _ => 0,fun _ => none⟩

noncomputable def enter {w : ℕ} (K : ℕ) (base : ℕ→ℕ) (P : Plan w) (k : Key w) (v : Value w) : Plan w :=
  let c := Nat.log 2 (itemLength k v)
  let x := (k,c)
  let n := {P with latest := Function.update P.latest k (some c)}
  if x∈P.pool then n else
    match reserve K base c P.levels with
    | none => n
    | some (ls,l) => {n with levels:=ls,pool:=insert x P.pool,assigned:=Function.update P.assigned x l.level}

noncomputable def update {w : ℕ} (K : ℕ) (base : ℕ→ℕ) (P : Plan w) : Op w→Plan w
  | .insert k v => enter K base P k v
  | _ => P

theorem from_empty (K w : ℕ) : project (LayoutState.initial K w)=empty w := by
  rfl

theorem read {K w Q : ℕ} (code : Codebook w) (s : State K w) (k : Key w) (t : Fin (2^K))
    (del : Bool) (f vs) (mv : ReadMove.Move Q code s k t del f vs) : project (edit s f vs)=project s :=
  congrArg (Plan.mk s.pool s.levels s.levelOf) (remember_eq mv)

theorem written {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {s u : State K w} {k : Key w} {v : Value w} (mv : WriteMove.Move Q code base home fp s k v u) :
    project u=enter K base (project s) k v := by
  cases mv with
  | commit d en hd le more l j sel slot free =>
    let c := Nat.log 2 (itemLength k v)
    let x := (k,c)
    let p := shift (home k) d
    have rem := WriteMove.remembers Q code k v (home k) (fp k) p more l j en slot
    unfold project enter
    dsimp only
    rw [rem]
    by_cases has : x∈s.pool
    · rw [if_pos has]
      have same := sel.origin; rw [if_pos has] at same
      have where_ := (sel.reuse has).1
      change Plan.mk (insert x s.pool) more (Function.update s.levelOf x l.level) _=_
      rw [Finset.insert_eq_of_mem has,same,←where_,Function.update_eq_self]
    · rw [if_neg has]
      have comes := sel.origin; rw [if_neg has] at comes
      rw [comes]; rfl

def Extends {w : ℕ} (K : ℕ) (P V : Plan w) : Prop :=
  P.pool⊆V.pool ∧ (∀ x∈P.pool,V.assigned x=P.assigned x) ∧
    ∀ l∈P.levels,∃ m∈V.levels,HistoricalBackup.Sim l m

theorem refl {w : ℕ} (K : ℕ) (P : Plan w) : Extends K P P :=
  ⟨fun _ h => h,fun _ _ => rfl,fun l h => ⟨_,h,rfl,rfl,rfl⟩⟩

theorem compose {K w : ℕ} {P V B : Plan w} (h : Extends K P V) (g : Extends K V B) : Extends K P B := by
  refine ⟨h.1.trans g.1,fun x hx => (g.2.1 x (h.1 hx)).trans (h.2.1 x hx),?_⟩
  intro l hl; obtain ⟨m,hm,c,j,d⟩ := h.2.2 l hl; obtain ⟨a,ha,cl,jl,dep⟩ := g.2.2 m hm
  exact ⟨a,ha,c.trans cl,j.trans jl,d.trans dep⟩

theorem grow {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {s u : State K w} {k : Key w} {v : Value w} (mv : WriteMove.Move Q code base home fp s k v u) :
    Extends K (project s) (project u) := by
  cases mv with
  | commit d en hd le more l j sel slot free =>
    refine ⟨Finset.subset_insert ..,?_,?_⟩
    · intro x hx
      let name := (k,Nat.log 2 (itemLength k v))
      change Function.update s.levelOf name l.level x=s.levelOf x
      by_cases eq : x=name
      · subst x; rw [Function.update_self]; exact (sel.reuse hx).1.symm
      · exact Function.update_of_ne eq ..
    · intro a ha; obtain ⟨b,hb,cls,lev,dep⟩ := sel.retained a ha
      exact ⟨b,hb,cls.symm,lev.symm,dep.symm⟩

theorem level_subset {K w : ℕ} {P V : Plan w} (growth : Extends K P V) {a b : Level} (eq : HistoricalBackup.Sim a b) :
    levelKeys P.pool P.assigned a⊆levelKeys V.pool V.assigned b := by
  intro y hy; obtain ⟨mem,assigned⟩ := (members ..).1 hy
  apply (members ..).2
  rw [←eq.1,←eq.2.1,growth.2.1 _ mem]; exact ⟨growth.1 mem,assigned⟩

end CatalanHashing.Dynamic.AllocationHistory
end

section
namespace CatalanHashing.Dynamic.BackupScanBounds
open LayoutState LayoutLookup ChooseBackup ReserveFrame LayoutBounds CopyPool BufferAction BufferImage LowLoadAccess LowLoadReads
open BackupLevels BackupContents BackupParking BackupAddresses DeletionLane

def Limit {K w : ℕ} (home : Key w→Fin (2^K)) (s : State K w) (levels : List Level) (k : Key w) (c n : ℕ) :=
  ∀ l∈levels,l.cls=c → (firstGap home s k l+2)*l.span ≤ n

theorem search_before {w : ℕ} (Q G t id : ℕ) (rs : Rows w) (l : Level) (d hole fuel j : ℕ) (header : Chunk)
    (enough : hole < fuel) (miss : backCell Q rs (l.offset G t (d+hole) 0)=none)
    (found : probeResult Q G t id rs l fuel d=.found j header) : j ≤ d+hole := by
  induction hole generalizing fuel d with
  | zero =>
    cases fuel with
    | zero => omega
    | succ n => simp [probeResult,finishProbe,by simpa using miss] at found
  | succ hole ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      cases atp : backCell Q rs (l.offset G t d 0) with
      | none => simp [probeResult,finishProbe,atp] at found
      | some a =>
        by_cases eq : a.owner=id
        · simp [probeResult,finishProbe,atp,eq] at found; omega
        · have next := ih (d+1) n (by omega) (by simpa only [Nat.add_assoc,Nat.add_comm 1 hole] using miss)
            (by simpa [probeResult,finishProbe,eq,atp] using found)
          omega

theorem seen_level {w : ℕ} (Q G K t id c : ℕ) (rs : Rows w) (ls : List Level) {l : Level} {d : ℕ} {hd : Chunk}
    (found : locate Q G K t id c rs ls=some (l,d,hd)) : probeResult Q G t id rs l (l.chunks K) 0=.found d hd := by
  induction ls with
  | nil => contradiction
  | cons m tail ih =>
    by_cases mc : m.cls=c
    · cases val : probeResult Q G t id rs m (m.chunks K) 0 with
      | found j x =>
        simp [locate,mc,val] at found; obtain ⟨rfl,rfl,rfl⟩ := found; exact val
      | free j => exact ih (by simpa [locate,mc,val] using found)
      | full => exact ih (by simpa [locate,mc,val] using found)
    · exact ih (by simpa [locate,mc] using found)

theorem bounded_find {w : ℕ} (Q G K t id cls : ℕ) (rs : Rows w) (ls : List Level) (n : ℕ)
    (budget : ∀ l∈ls,l.cls=cls → Runs (probe Q G t id l (l.chunks K) 0) rs (probeResult Q G t id rs l (l.chunks K) 0) rs n) :
    Runs (findCopy Q G K t id cls ls) rs (locate Q G K t id cls rs ls) rs n := by
  induction ls with
  | nil => exact pure_ok _ _ _
  | cons l tail ih =>
    specialize ih (fun b hb eq => budget b (List.mem_cons_of_mem _ hb) eq)
    unfold findCopy locate
    by_cases cl : l.cls=cls
    · simp only [if_pos cl]; apply bind_ok (budget l (by simp) cl)
      cases probeResult Q G t id rs l (l.chunks K) 0 with
      | free | full => exact ih
      | found => exact pure_ok _ _ _
    · simpa [cl] using ih

theorem fetch_in {w G : ℕ} (t : Fin G) (loc : Location) (rs : Rows w) (n : ℕ) (size : rs.length=G)
    (safe : ∀ j < loc.2.2.keyLength+loc.2.2.valueLength,loc.1.offset G t.val loc.2.1 (j+1) < n) :
    ∃ xs,Runs (getCopy G t.val loc) rs xs rs n := by
  let word (j : ℕ) := (rs[loc.1.offset G t.val loc.2.1 (j+1)]?.getD (fun _ => (0,0)) 2).1
  have fit (j : ℕ) : loc.1.offset G t.val loc.2.1 (j+1) < rs.length := by rw [size]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)
  exact ⟨_,fetch_ok G t.val loc rs n word (fun j hj => lt_min_iff.mpr ⟨fit _,safe _ hj⟩) (by intro j hj; simp [word,fit])⟩

theorem probe_in {K w Q : ℕ} {home : Key w→Fin (2^K)} {s : State K w} {ls : List Level} (l : Level)
    (prepared : Prepared Q home s ls) (member : l∈ls) (tree : VerifiedReserve.Tree K ls) (fit : ∀ a∈ls,a.depth+a.cls+3 ≤ K)
    (space : (levelKeys s.pool s.levelOf l).card < l.chunks K) (k : Key w) (id n : ℕ)
    (limit : (firstGap home s k l+2)*l.span ≤ n) :
    let t := home k
    let rs := rows Q s.fields t
    Runs (probe Q (2^K) t.val id l (l.chunks K) 0) rs (probeResult Q (2^K) t.val id rs l (l.chunks K) 0) rs n := by
  let t := home k
  let rs := rows Q s.fields t
  have img := BackupInvariant.scanned prepared.physical (fun a ha => by have := fit a ha; omega) tree.phases t
  obtain ⟨bound,empty,_⟩ := hole Q home rs ls s.boxes k img member _ (prepared.local_data l member).parking space
  let gap := firstGap home s k l
  apply stop_before Q (2^K) t.val id rs l gap (l.chunks K) n bound empty (len ..) (by positivity)
  intro i hi
  exact (offset_bound l _ _ _ _ (tree.phases l member) (by unfold Level.width; positivity)).trans_le
    ((Nat.mul_le_mul_right l.span (Nat.add_le_add_right hi 2)).trans limit)

theorem fetch_bound {K w Q : ℕ} {home : Key w→Fin (2^K)} {s : State K w} {fp : Key w→ℕ}
    {base : ℕ→ℕ} {code : Codebook w} (h : Good Q code base home fp s) (k : Key w) (id c n : ℕ)
    (bound : Limit home s s.levels k c n) (loc : Location)
    (seen : locate Q (2^K) K (home k).val id c (rows Q s.fields (home k)) s.levels=some loc) :
    ∃ xs,Runs (getCopy (2^K) (home k).val loc) (rows Q s.fields (home k)) xs (rows Q s.fields (home k)) n := by
  let t := home k
  let rs := rows Q s.fields t
  obtain ⟨l,d,head⟩ := loc
  obtain ⟨mem,cl,_,header,_⟩ := location_found Q (2^K) K t.val id c rs s.levels seen
  have found := seen_level Q (2^K) K t.val id c rs s.levels seen
  have use := ((h.shape l.cls).fields l (List.mem_filter.mpr ⟨mem,by simp⟩)).2.2.2.2
  have room : (levelKeys s.pool s.levelOf l).card < l.chunks K := by rw [h.counts l mem]; have := chunks_pos l K; omega
  obtain ⟨lt,miss,_⟩ := hole Q home rs s.levels s.boxes k (typed_rows h t) mem _ (h.parking l mem) room
  let gap := firstGap home s k l
  have offset : d ≤ gap := by
    simpa only [Nat.zero_add] using (search_before Q (2^K) t.val id rs l 0 gap (l.chunks K) d head lt
      (by rw [Nat.zero_add]; exact miss) found)
  have back := (typed_rows h t).header l mem d
  rw [back] at header
  obtain ⟨a,cell,headEqual⟩ := Option.map_eq_some_iff.mp header
  have fits := h.physical.room l mem _ (Nat.mod_lt _ (chunks_pos ..)) a cell
  apply fetch_in t _ rs n (len ..)
  intro i hi
  change i < head.keyLength+head.valueLength at hi
  rw [←headEqual,←words_length] at hi
  exact (offset_bound l _ _ _ _ (h.tree.phases _ mem) (by omega)).trans_le
    ((Nat.mul_le_mul_right l.span (Nat.add_le_add_right offset 2)).trans (bound _ mem cl))

theorem find_bound {K w Q : ℕ} {home : Key w→Fin (2^K)} {s : State K w} {fp : Key w→ℕ}
    {base : ℕ→ℕ} {code : Codebook w} (h : Good Q code base home fp s) (k : Key w) (id c n : ℕ)
    (bound : Limit home s s.levels k c n) :
    let t := home k
    let rs := rows Q s.fields t
    Runs (findCopy Q (2^K) K t.val id c s.levels) rs (locate Q (2^K) K t.val id c rs s.levels) rs n := by
  apply bounded_find; intro l mem cl
  have use := ((h.shape l.cls).fields l (List.mem_filter.mpr ⟨mem,by simp⟩)).2.2.2.2
  apply probe_in l (before h) mem h.tree h.fit _ k id n (bound _ mem cl)
  rw [h.counts l mem]; have := chunks_pos l K; omega

end CatalanHashing.Dynamic.BackupScanBounds
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.HistoricalScans
open BufferTraceCorrect CopyPool AllocationHistory HistoricalBackup LayoutState ChooseBackup ReserveFrame BackupLevels BackupParking
open BackupScanBounds WindowCharges DeletionLane

def Covers {w : ℕ} (K : ℕ) (V : Plan w) (k : Key w) (c : ℕ) (ω : Omega w) (n : ℕ) : Prop :=
  ∀ a b : Level,b∈V.levels → Sim a b → a.cls=c → a.depth+a.cls+2 ≤ K →
    ∀ (P : Finset (Key w)) (tab : Fin (a.chunks K)→Option (Key w)),P⊆levelKeys V.pool V.assigned b →
      Placed (fun y => chunkHome a K (homeAt K ω y).val) P tab →
      (gap (fun z => tab z≠none) (chunkHome a K (homeAt K ω k).val)+2)*a.span ≤ n

theorem all_levels :
    ∃ C : ℝ≥0,∀ (K w : ℕ) (base : ℕ→ℕ) (V : Plan w),
      AllocationPlan.ShapeAll K base (CopyPool.count V.pool) V.levels →
      (∀ l∈V.levels,(levelKeys V.pool V.assigned l).card=l.used) →
      ∀ k : Key w,∀ c : ℕ,∃ B : Omega w→ℕ, Measurable B ∧
        (∫⁻ ω,(B ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C*((2^(c+1)*2^(base c):ℕ):ℝ≥0∞)^2 ∧
        ∀ ω,Covers K V k c ω (B ω) := by
  obtain ⟨C,hC⟩ := class_bound
  refine ⟨C,?_⟩
  intro K w base V sh count k c
  let L := AllocationPlan.project c V.levels
  let pop (l : Level) := levelKeys V.pool V.assigned l
  have room (l : Level) (hl : l∈L) : 2*(pop l).card ≤ l.chunks K := by
    have mem := (List.mem_filter.mp hl).1
    have := ((sh c).fields l hl).2.2.2.2
    dsimp only [pop]; rw [count l mem]; omega
  obtain ⟨B,m,sq,all⟩ := hC K w c base L pop _ (sh c) room k
  refine ⟨B,m,sq,?_⟩
  intro ω a b mem sim cls fit P tab sub placed
  have bl : b∈L := List.mem_filter.mpr ⟨mem,by simp [←sim.1,cls]⟩
  obtain ⟨ac,aj,ad,ap,au⟩ := a
  obtain ⟨bc,bj,bd,bp,bu⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ : ac=bc ∧ aj=bj ∧ ad=bd := sim
  exact all _ bl ω P tab sub fit placed

theorem prepared {K w Q : ℕ} {s : State K w} {ω : Omega w} {ls : List Level} {V : Plan w}
    {k : Key w} {c n : ℕ} (cover : Covers K V k c ω n) (physical : Prepared Q (homeAt K ω) s ls)
    (fit : ∀ l∈ls,l.depth+l.cls+3 ≤ K)
    (matchLevel : ∀ a∈ls,∃ b∈V.levels,Sim a b ∧ levelKeys s.pool s.levelOf a⊆levelKeys V.pool V.assigned b) :
    Limit (homeAt K ω) s ls k c n := by
  intro a mem cl
  obtain ⟨b,hb,sim,sub⟩ := matchLevel a mem
  apply cover a b hb sim cl (by have := fit a mem; omega) _ _ sub (physical.local_data a mem).parking

theorem normal {K w Q : ℕ} {s : State K w} {ω : Omega w} {V : Plan w} {k : Key w} {c n : ℕ}
    {code : BufferAction.Codebook w} {base : ℕ→ℕ} {fp : Key w→ℕ} (h : Good Q code base (homeAt K ω) fp s)
    (growth : Extends K (AllocationHistory.project s) V) (cover : Covers K V k c ω n) :
    Limit (homeAt K ω) s s.levels k c n := by
  apply prepared cover (before h) h.fit
  intro a ha
  obtain ⟨b,hb,sim⟩ := growth.2.2 a ha
  exact ⟨b,hb,sim,level_subset growth sim⟩

theorem selecting {K w Q : ℕ} {s : State K w} {ω : Omega w} {V : Plan w} {k : Key w} {c n j : ℕ}
    {base : ℕ→ℕ} {ls : List Level} {l : Level} (sel : Selection Q base (homeAt K ω) s k c ls l j)
    (endPlan : Plan w) (future : Extends K endPlan V) (levels : endPlan.levels=ls)
    (incl : s.pool⊆endPlan.pool) (keep : ∀ x∈s.pool,endPlan.assigned x=s.levelOf x)
    (cover : Covers K V k c ω n) : Limit (homeAt K ω) s ls k c n := by
  apply prepared cover sel.prepared sel.fits
  intro a ha
  obtain ⟨b,hb,sim⟩ := future.2.2 a (levels ▸ ha)
  refine ⟨b,hb,sim,?_⟩
  intro y hy
  obtain ⟨mem,assign⟩ := (StoreNames.members ..).1 hy
  apply (StoreNames.members ..).2
  rw [←sim.1,←sim.2.1,future.2.1 _ (incl mem),keep _ mem]
  exact ⟨future.1 (incl mem),assign⟩

theorem directory :
    ∃ C : ℝ≥0,∀ (K w : ℕ) (S : Finset (Key w)),2*S.card ≤ 2^K → ∀ k : Key w,
      ∃ Z : Omega w→ℕ,Measurable Z ∧ (∫⁻ ω,(Z ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C ∧
        ∀ ω (s : State K w) Q code base fp,Good Q code base (homeAt K ω) fp s → keys s.pool⊆S →
          DirectoryAccess.first s.tab (homeAt K ω k)+1 ≤ Z ω := by
  obtain ⟨C,all⟩ := HistoricalBackup.parking
  refine ⟨C,?_⟩
  intro K w S vol k
  obtain ⟨Z,m,sq,bound⟩ := all w (2^K) S vol k
  refine ⟨Z,m,sq,?_⟩
  intro ω s Q code base fp h sub
  have e := bound ω _ _ sub h.directory.placed
  change DirectoryAccess.first s.tab (homeAt K ω k)+2 ≤ Z ω at e
  omega

end CatalanHashing.Dynamic.HistoricalScans
end

section
namespace CatalanHashing.Dynamic.PrimaryWeights
open LayoutState LayoutMaintenance LayoutBounds LayoutLookup CopyPool PrimaryCopies PhysicalPrimary PrimaryVersions BufferImage LowLoadTrace
open scoped BigOperators Classical

theorem in_keys {w : ℕ} {S : Finset (Name w)} {k : Key w} {c : ℕ} (hk : (k,c)∈S) : k∈keys S := Finset.mem_image.mpr ⟨(k,c),hk,rfl⟩

def fibre {w : ℕ} (S : Finset (Name w)) (k : Key w) (c : ℕ) := S.filter (fun y => y.1=k ∧ y.2 ≤ c)
def units {w : ℕ} (S : Finset (Name w)) (k : Key w) (c : ℕ) := ∑ y∈fibre S k c,4*2^y.2

theorem pair_geometric {w : ℕ} (S : Finset (Name w)) (k : Key w) (c : ℕ) :
    units S k c+4 ≤ 8*2^c := by
  let F := fibre S k c
  have inj : ∀ a∈F,∀ b∈F,a.2=b.2 → a=b := by
    intro a ha b hb eq
    exact Prod.ext ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) eq
  have sub : F.image Prod.snd⊆Finset.range (c+1) := by
    intro j hj; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2.2)
  have sum := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _) (f:=fun i => 4*2^i)
  rw [Finset.sum_image inj] at sum
  have geom (n : ℕ) : (∑ i∈Finset.range (n+1),4*2^i)+4=8*2^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega
  change (∑ a∈F,4*2^a.2)+4 ≤ _
  have := geom c; omega

theorem all_units {w : ℕ} (S : Finset (Name w)) (c : ℕ) :
    ∑ y∈keys S,units S y c ≤ 4*mass S := by
  classical
  unfold units fibre
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro a ha
  have eq (y : Key w) : (if a.1=y ∧ a.2 ≤ c then 4*2^a.2 else 0)=
      if y=a.1 then (if a.2 ≤ c then 4*2^a.2 else 0) else 0 := by split_ifs <;> simp_all
  simp only [eq,Finset.sum_ite_eq',in_keys (k:=a.1) (c:=a.2) ha,if_true]
  split <;> omega

def weight {w : ℕ} (S : Finset (Name w)) (k : Key w) (c : ℕ) (y : Key w) :=
  if y=k then 8*2^c else 1+units S y c

theorem weight_bounds {w : ℕ} (S : Finset (Name w)) (k : Key w) (c : ℕ) (hx : (k,c)∈S) :
    (∀ y, 1 ≤ weight S k c y ∧ units S y c ≤ weight S k c y ∧ weight S k c y ≤ weight S k c k) ∧
      ∑ y∈keys S,weight S k c y ≤ 13*mass S := by
  constructor
  · intro y
    have b := pair_geometric S y c
    have bk := pair_geometric S k c
    have p : 0 < 2^c := by positivity
    by_cases eq : y=k <;> simp only [weight,ite_self,if_pos rfl,eq,if_false,if_true] <;> omega
  · have estimate (y : Key w) : weight S k c y ≤ (1+units S y c)+(if y=k then 8*2^c else 0) := by unfold weight; split <;> omega
    have h := Finset.sum_le_sum (s:=keys S) (fun y _ => estimate y)
    simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_ite_eq',in_keys hx,if_true] at h
    have := key_card S; have := all_units S c; have := afford S (k,c) hx
    change 2^c ≤ mass S at this
    omega

variable {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
  {code : BufferAction.Codebook w} {base : ℕ→ℕ}

def Holds (s : State K w) (d : Fin (2^K)) (x : Name w) : Prop :=
  x∈s.pool ∧ ∃ b,abstract s.fields d=some b ∧ b.owner=LayoutMaintenance.number s x

theorem unique_hold (h : Good Q code base home fp s) {d : Fin (2^K)} {x y : Name w}
    (a : Holds s d x) (b : Holds s d y) : x=y := by
  obtain ⟨ax,a,aa,an⟩ := a; obtain ⟨by_,b,bb,bn⟩ := b
  have same := Option.some.inj (aa.symm.trans bb)
  apply number_unique h ax by_; exact (an.symm.trans (congrArg CellData.owner same)).trans bn

noncomputable def owner {w K : ℕ} (s : State K w) (c : ℕ) (S : Finset (Name w)) (d : Fin (2^K)) : Option (keys S) := by
  classical
  exact if h : ∃ x,Holds s d x ∧ x.2 ≤ c ∧ x∈S then
    some ⟨h.choose.1,in_keys (k:=h.choose.1) (c:=h.choose.2) h.choose_spec.2.2⟩ else none

theorem owner_at (h : Good Q code base home fp s) (S : Finset (Name w)) (sub : s.pool⊆S) (c : ℕ)
    (d : Fin (2^K)) (y : keys S) :
    owner s c S d=some y ↔ ∃ x,Holds s d x ∧ x.2 ≤ c ∧ x.1=y.val := by
  classical
  unfold owner
  split
  next yes =>
    have info := yes.choose_spec
    constructor
    · intro eq; exact ⟨yes.choose,info.1,info.2.1,congrArg Subtype.val (Option.some.inj eq)⟩
    · rintro ⟨x,held,cl,eq⟩; congr 1; apply Subtype.ext
      exact (congrArg Prod.fst (unique_hold h info.1 held)).trans eq
  next no =>
    constructor
    · intro eq; contradiction
    · rintro ⟨x,hold,cls,_⟩; exact (no ⟨x,hold,cls,sub hold.1⟩).elim

theorem owner_count (h : Good Q code base home fp s) (S : Finset (Name w)) (sub : s.pool⊆S) (c : ℕ) (y : keys S) :
    (Finset.univ.filter (fun d => owner s c S d=some y)).card ≤ units S y c := by
  classical
  let F := fibre S y.val c
  let cells (x : Name w) := Finset.univ.filter (fun d => Holds s d x)
  have subcell : Finset.univ.filter (fun d => owner s c S d=some y)⊆F.biUnion cells := by
    intro d hd
    obtain ⟨x,hold,cl,key⟩ := (owner_at h S sub c d y).1 (Finset.mem_filter.mp hd).2
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨sub hold.1,key,cl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hold⟩⟩
  have bound (x : Name w) : (cells x).card ≤ 4*2^x.2 := by
    by_cases inc : x∈s.pool
    · have saved := h.certified x inc
      have num := occupancy saved.1
      rw [saved.2.2.1,saved.2.2.2.1] at num
      have le : (cells x).card ≤ 2*BufferAction.dim x.2 := by simpa [cells,Holds,inc,LayoutMaintenance.number] using num
      exact le.trans_eq (by unfold BufferAction.dim; rw [pow_succ]; ring)
    · simp [cells,Holds,inc]
  exact (Finset.card_le_card subcell).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun x _ => bound x)))

theorem rank_class {a b : Name w} (s : State K w) (eq : LayoutMaintenance.number s a ≤ LayoutMaintenance.number s b) : a.2 ≤ b.2 := by
  by_contra! gt
  have lt := Nat.mul_le_mul_right (2^K) gt
  rw [Nat.succ_mul] at lt
  have bound := (s.slot b.1).isLt
  unfold LayoutMaintenance.number rank at eq; omega

theorem covered (h : Good Q code base home fp s) {S : Finset (Name w)} (sub : s.pool⊆S)
    {x : Name w} (mem : x∈s.pool) (c : ℕ) (cl : x.2 ≤ c) (e : Fin (2^K))
    (inside : cdist (home x.1) e < (s.ver x).finish) : owner s c S e≠none := by
  classical
  let v := s.ver x
  have sv := h.certified x mem
  have occ : ∃ b,abstract s.fields e=some b ∧ b.owner ≤ v.key := by
    by_cases can : Eligible (abstract s.fields) v.key e
    · obtain ⟨b,hb,bk⟩ := (sv.1.belongs e).2 ⟨by simpa only [sv.2.1] using inside,can⟩
      exact ⟨_,hb,bk.le⟩
    · unfold Eligible at can; push_neg at can
      obtain ⟨b,hb,gt⟩ := can; exact ⟨_,hb,gt.le⟩
  obtain ⟨b,hb,bk⟩ := occ
  obtain ⟨a,ha,tag⟩ := h.owns e b hb
  have ord : LayoutMaintenance.number s a ≤ LayoutMaintenance.number s x := by
    change b.owner ≤ (s.ver x).key at bk
    rw [tag,sv.2.2.1] at bk; exact bk
  let y : keys S := ⟨a.1,in_keys (k:=a.1) (c:=a.2) (sub ha)⟩
  have result := (owner_at h S sub c e y).2 ⟨a,⟨ha,b,hb,tag⟩,(rank_class s ord).trans cl,rfl⟩
  exact Option.isSome_iff_ne_none.mp (Option.isSome_iff_exists.mpr ⟨_,result⟩)

end CatalanHashing.Dynamic.PrimaryWeights
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.HistoricalPrimary
open PrimaryWeights CopyPool BufferTraceCorrect LayoutState LayoutBounds LayoutLookup PrimaryVersions PrimaryCopies BufferAction

/-- The same measurable envelope bounds the last primary endpoint before and after every operation in the window. -/
theorem historical :
    ∃ C : ℝ≥0,∀ (w N K T : ℕ) (setup : Setup N K T w) (S : Finset (Name w)),mass S ≤ T →
      ∀ x∈S,∃ R : Omega w→ℕ,Measurable R ∧
        (∫⁻ ω,(R ω:ℝ≥0∞) ∂omegaMeasure w) ≤ C*(2^x.2 : ℕ) ∧
        (∫⁻ ω,(R ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ C*((2^x.2:ℕ):ℝ≥0∞)^2 ∧
        ∀ ω (s : State K w) Q code base fp,Good Q code base (homeAt K ω) fp s → s.pool⊆S → x∈s.pool → (s.ver x).finish ≤ R ω := by
  classical
  obtain ⟨C,estimate⟩ := primary_run_envelope
  refine ⟨64*C,?_⟩
  intro w N K T setup S volume x mem
  let J := keys S
  let tag : J := ⟨x.1,in_keys (k:=x.1) (c:=x.2) mem⟩
  let len (y : J) := weight S x.1 x.2 y.val
  have bounds := weight_bounds S x.1 x.2 mem
  have total : 2*(∑ y,len y) ≤ 2^K := by
    have same : (∑ y,len y)=∑ y∈J,weight S x.1 x.2 y := by simpa only [Finset.attach_eq_univ,len] using Finset.sum_attach J (weight S x.1 x.2)
    rw [same]
    have := bounds.2; have groups := setup.groups; dsimp only [J]; omega
  have isTag : len tag=8*2^x.2 := by simp [len,weight,tag]
  obtain ⟨R,meas,mean,square,all⟩ := estimate w (2^K) J Subtype.val Subtype.val_injective len
    (fun y => (bounds.1 y.val).1) total tag (fun y => (bounds.1 y.val).2.2)
  refine ⟨R,meas,?_,?_,?_⟩
  · rw [isTag] at mean; push_cast at mean ⊢
    calc _ ≤ _ := mean
         _ ≤ _ := by rw [←mul_assoc,mul_comm (C:ℝ≥0∞) 8]; gcongr; norm_num
  · rw [isTag] at square; push_cast at square ⊢
    calc _ ≤ _ := square
         _ = _ := by ring
  · intro ω s Q code base fp good sub inc
    let tagger := owner s x.2 S
    have cap (y : J) := (owner_count good S sub x.2 y).trans (bounds.1 y.val).2.1
    have path (d : Fin (2^K)) (y : J) (occupied : tagger d=some y) (e : Fin (2^K))
        (close : cdist (homeAt K ω y.val) e ≤ cdist (homeAt K ω y.val) d) : tagger e≠none := by
      obtain ⟨a,held,cls,who⟩ := (owner_at good S sub x.2 d y).1 occupied
      obtain ⟨old,b,hb,tag⟩ := held
      have cert := good.certified a old
      have inside := ((cert.1.belongs d).1 ⟨b,hb,tag.trans cert.2.2.1.symm⟩).1
      rw [cert.2.1,who] at inside
      exact covered good sub old _ cls e (by rw [who]; exact close.trans_lt inside)
    have saved := good.certified x inc
    exact all ω tagger (by simpa only [tagger,len,J] using cap) path (s.ver x).finish saved.1.bounded (fun j hj => covered good sub inc _ le_rfl _
      (by simpa only [tag,homeAt,BufferExecution.distance_shift _ j (hj.trans_le saved.1.bounded)] using hj))

end CatalanHashing.Dynamic.HistoricalPrimary
end

section
namespace CatalanHashing.Dynamic.QueryAudit
open LayoutState LayoutLookup LayoutBounds LayoutMaintenance BufferImage BufferWords BufferAction BufferPass LowLoadAccess
open ExactLookup LayoutRefresh PrimaryCopies PhysicalPrimary LowLoadTrace BackupContents CopyPool QueryKernel ReadMove
open RunQuery BackupLevels BufferExecution ThreeLaneBuffer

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
      Good Q code base home fp next ∧ logical next=afterRead (logical s) k del ans ∧ Move Q code s k t del f vs := by
  let Q := fieldRadix N
  let t := home k
  let rs := rows Q s.fields t
  obtain ⟨one,_,space⟩ := radix setup
  induction ls with
  | nil => exact ⟨s.fields,s.ver,pure_ok _ _ _,h,by simp [answerOn,afterRead,edit],.stay del⟩
  | cons a tail ih =>
    obtain ⟨d,r⟩ := a
    let p := shift t d
    have ⟨hd,rec⟩ := valid d r (by simp)
    have tailProof := ih (fun j b mem => valid _ _ (by simp [mem]))
    obtain ⟨f,vs,tailRun,tailGood,tailAnswer,tailMove⟩ := tailProof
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
          refine ⟨_,_,?_,good',update,.mark d hd r oy rec live⟩
          unfold checkedLookup
          simp only [if_pos live,off]
          apply bind_ok reads
          apply bind_ok more
          simp only [matchKey,if_true]
          rw [matchVal]; exact bind_ok run (pure_ok _ _ _)
        | false =>
          cases hp : prim with
          | some decoded =>
            refine ⟨s.fields,s.ver,?_,h,rfl,.stay false⟩
            unfold checkedLookup; simp only [if_pos live,off]
            apply bind_ok (hp ▸ reads)
            apply bind_ok (hp ▸ more)
            simp only [matchKey,if_true,Bool.false_eq_true,if_false,Option.isNone_some,matchVal]
            exact pure_ok _ _ _
          | none =>
            have correctWords := raw hp xs foundData
            obtain ⟨en,le,place,record,good',update⟩ := refreshed setup h volume k d hd r oy rec
            refine ⟨_,_,?_,good',update,.fix d hd r oy rec live en le (hp ▸ reads)⟩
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
        refine ⟨f,vs,?_,tailGood,tailAnswer,tailMove⟩
        unfold checkedLookup; simp only [if_pos live,off]
        apply bind_ok reads; apply bind_ok more
        cases hh : found with
        | none => exact tailRun
        | some xs =>
          have mismatch : xs.take r.keyLength≠k.val := fun e => ne ((content xs hh).1.symm.trans e)
          simpa only [if_neg mismatch] using tailRun
    · have no : ¬(r.live ∧ s.tab (shift (home k) d)=some k) := fun hh => live hh.1
      refine ⟨f,vs,?_,tailGood,?_,tailMove⟩
      · rw [checkedLookup,if_neg live,answerOn,if_neg no]; exact tailRun
      · simpa only [answerOn,if_neg no] using tailAnswer


theorem checked {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code)
    (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s : State K w)
    (h : Good (fieldRadix N) code base home fp s) (volume : mass s.pool ≤ T) (k : Key w) (del : Bool) :
    let Q := fieldRadix N
    let t := home k
    ∃ f vs, let s' := edit s f vs
      Runs (checkedInstructions code Q (2^K) K base (queryOp k del) (serialize s.levels) t.val (fp k))
        (rows Q s.fields t) (logical s k,s.levels) (rows Q f t) (2^K) ∧
      Good Q code base home fp s' ∧
        logical s'=(if del then Function.update (logical s) k none else logical s) ∧ Move Q code s k t del f vs := by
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
  obtain ⟨f,vs,run,ok,eq,mv⟩ := QueryAudit.complete setup code good base home fp s h volume k del cand valid
  rw [ans] at run eq
  refine ⟨f,vs,?_,ok,?_,mv⟩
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


end CatalanHashing.Dynamic.QueryAudit
end

section
open scoped Classical
namespace CatalanHashing.Dynamic.OperationBounds
open LayoutState LayoutBounds LayoutLookup LowLoadReads LowLoadAccess BackupScanBounds BufferAction BufferWords BufferImage
open CopyPool LowLoadTrace BufferPass BackupLevels BackupContents ReadMove

def Clean {w : ℕ} (fp : Key w→ℕ) (S : Finset (Key w)) (k : Key w) :=
  ∀ y∈S,fp y=fp k → y=k

def ReadBudget {K w : ℕ} (home : Key w→Fin (2^K)) (s : State K w) (k : Key w) (del : Bool)
    (vs : Name w→PrimaryVersions.Version (2^K) (Word w)) (n : ℕ) : Prop :=
  DirectoryAccess.first s.tab (home k)+1 ≤ n ∧
  ∀ p r,s.tab p=some k → s.fields.entries p=some r → r.live →
    let x := (k,r.cls)
    r.extent ≤ n ∧ (vs x).finish ≤ n ∧
      (del=true ∨ (s.ver x).finish+dim r.cls ≤ (vs x).finish → Limit home s s.levels k r.cls n)

theorem tight_recover {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} (code : Codebook w)
    (k : Key w) (p : Fin (2^K)) (r : Record) {xs : Option (List (Word w))} {n : ℕ}
    (rr : Runs (recoverPrimary code Q p.val r.cls r.extent) (rows Q s.fields (home k)) xs (rows Q s.fields (home k)) (2^K))
    (extent : r.extent ≤ 2^K) (bound : r.extent ≤ n) :
    Runs (recoverPrimary code Q p.val r.cls r.extent) (rows Q s.fields (home k)) xs (rows Q s.fields (home k)) n := by
  have read := LowLoadReads.recover code Q p.val r.cls r.extent (rows Q s.fields (home k)) (by simpa only [len] using extent)
  exact (single_valued read rr).1 ▸ weaken read bound

theorem tight_extra {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {base : ℕ→ℕ} {fp : Key w→ℕ}
    {code : Codebook w} (h : Good Q code base home fp s) (k : Key w) (p : Fin (2^K)) (r : Record)
    (prim found : Option (List (Word w))) {n : ℕ}
    (rr : Runs (PayloadRead.extra Q (2^K) K (home k).val p.val r.cls s.levels prim) (rows Q s.fields (home k))
      found (rows Q s.fields (home k)) (2^K))
    (bound : prim=none → Limit home s s.levels k r.cls n) :
    Runs (PayloadRead.extra Q (2^K) K (home k).val p.val r.cls s.levels prim) (rows Q s.fields (home k))
      found (rows Q s.fields (home k)) n := by
  let t := home k
  let rs := rows Q s.fields t
  suffices ∃ a,Runs (PayloadRead.extra Q (2^K) K t.val p.val r.cls s.levels prim) rs a rs n by
    obtain ⟨a,ok⟩ := this; exact (single_valued ok rr).1 ▸ ok
  cases prim with
  | some xs => exact ⟨_,pure_ok _ _ _⟩
  | none =>
    have find : Runs (findCopy Q (2^K) K t.val p.val r.cls s.levels) rs (locate Q (2^K) K t.val p.val r.cls rs s.levels) rs n := find_bound h k p.val r.cls n (bound rfl)
    cases loc : locate Q (2^K) K t.val p.val r.cls rs s.levels with
    | none =>
      rw [loc] at find
      refine ⟨none,?_⟩; unfold PayloadRead.extra; apply bind_ok find; exact pure_ok none rs n
    | some box =>
      obtain ⟨xs,read⟩ := fetch_bound h k p.val r.cls n (bound rfl) box loc
      rw [loc] at find
      refine ⟨some xs,?_⟩; unfold PayloadRead.extra; apply bind_ok find; exact bind_ok read (pure_ok (some xs) rs n)

theorem clean_owner {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {base : ℕ→ℕ} {fp : Key w→ℕ}
    {code : Codebook w} (h : Good Q code base home fp s) {y k : Key w} {p : Fin (2^K)} {r : Record}
    (clean : Clean fp (keys s.pool) k) (owner : s.tab p=some y) (record : s.fields.entries p=some r)
    (tagEq : r.fingerprint=fp k) : y=k :=
  clean y ((h.directory.placed.support y).2 ⟨_,owner⟩) ((h.directory.tag _ _ owner _ record).symm.trans tagEq)

end CatalanHashing.Dynamic.OperationBounds
end

section
open MeasureTheory
open scoped ENNReal Classical
namespace CatalanHashing.Dynamic.FingerprintCost
open BufferTraceCorrect OperationBounds WindowRouting

theorem exact_tags {w N : ℕ} (pos : 0 < N) : ∀ᵐ ω ∂omegaMeasure w,∀ k : Key w,tagAt N ω k=finger N ω k := by
  apply ae_all_iff.mpr
  intro k
  have eval := measurePreserving_eval_infinitePi (fun _ : ℕ×Key w => (volume : Measure unitInterval)) (1,k)
  have ha : ∀ᵐ ω ∂omegaMeasure w,ω (1,k)≠1 := eval.quasiMeasurePreserving.ae ((volume : Measure unitInterval).ae_ne 1)
  filter_upwards [ha] with ω h
  have lt : (ω (1,k):ℝ) < 1 := lt_of_le_of_ne (ω (1,k)).2.2 (fun eq => h (Subtype.ext eq))
  have positive : (0:ℝ) < (N:ℝ)^4 := by positivity
  have bound : bin (N^4) (ω (1,k)) < N^4 := by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (N^4)) (ω (1,k)).2.1)).2
    push_cast; nlinarith [mul_lt_mul_of_pos_left lt positive]
  change min (N^4-1) (bin (N^4) (ω (1,k)))=bin (N^4) (ω (1,k))
  exact min_eq_right (by omega)

theorem available {w N G : ℕ} (pos : 0 < N) (groups : G ≤ N) (S : Finset (Key w)) (space : S.card < N) (k : Key w) :
    ∃ F : Omega w→ℕ,Measurable F ∧ (∫⁻ ω,(F ω:ℝ≥0∞) ∂omegaMeasure w) ≤ 1 ∧
      ∀ᵐ ω ∂omegaMeasure w,Clean (tagAt N ω) S k ∨ G ≤ F ω := by
  classical
  let E := bad N (insert k S)
  obtain ⟨meas,prob⟩ := resident_fingerprint_collisions N pos (insert k S)
    ((Finset.card_insert_le _ _).trans space)
  let F := E.indicator (fun _ => G)
  refine ⟨F,measurable_const.indicator meas,?_,?_⟩
  · have eq (ω : Omega w) : (F ω:ℝ≥0∞)=E.indicator (fun _ => (G:ℝ≥0∞)) ω := by by_cases mem : ω∈E <;> simp [F,mem]
    simp_rw [eq]; rw [lintegral_indicator_const meas]
    calc _ ≤ (N:ℝ≥0∞)*ENNReal.ofReal (1/(N:ℝ)^2) := by gcongr
         _ ≤ 1 := by
           have hp : (1:ℝ) ≤ N := by exact_mod_cast pos
           rw [←ENNReal.ofReal_natCast N,←ENNReal.ofReal_mul (Nat.cast_nonneg N),←ENNReal.ofReal_one]
           apply ENNReal.ofReal_le_ofReal
           field_simp; nlinarith
  · filter_upwards [exact_tags (w:=w) pos] with ω tags
    by_cases mem : ω∈E
    · right; simp [F,mem]
    · left; intro y hy eq; by_contra ne
      exact mem ⟨y,Finset.mem_insert_of_mem hy,k,Finset.mem_insert_self ..,ne,(tags y).symm.trans (eq.trans (tags k))⟩

end CatalanHashing.Dynamic.FingerprintCost
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.WindowBudget
open WindowRouting BufferAction BufferedRows LowLoadTrace
variable {w : ℕ}
private def value (r : Overlay w) (k : Key w) : Answer w :=
  (r.inserted k).or (if k ∈ r.deleted then none else r.base.lookup k)

private theorem lookup_cons (p : Key w × Value w) (s : LiveSet w) (k : Key w) :
    LiveSet.lookup (p::s) k = if p.1 = k then some p.2 else s.lookup k := by
  by_cases h : p.1 = k <;> simp [LiveSet.lookup,h]

private theorem lookup_insert (s : LiveSet w) (k : Key w) (v : Value w) (j : Key w)
    (ha : s.lookup k = none) :
    (s.step (.insert k v)).lookup j = if j=k then some v else s.lookup j := by
  induction s with
  | nil =>
    change LiveSet.lookup [(k,v)] j = _
    by_cases h : j=k <;> simp [LiveSet.lookup,h,Ne.symm]
  | cons p s ih =>
    have hp : p.1 ≠ k := by intro eq; simp [lookup_cons,eq] at ha
    have hs : LiveSet.lookup s k = none := by simpa only [lookup_cons,if_neg hp] using ha
    change LiveSet.lookup (p :: LiveSet.step s (.insert k v)) j = _
    rw [lookup_cons,lookup_cons,ih hs]
    by_cases h : p.1=j <;> by_cases hj : j=k <;> simp_all

private theorem lookup_delete (s : LiveSet w) (k j : Key w) :
    (s.step (.delete k)).lookup j = if j=k then none else s.lookup j := by
  induction s with
  | nil => simp [LiveSet.step,LiveSet.lookup]
  | cons p s ih =>
    by_cases h : p.1=k
    · have drop : LiveSet.step (p::s) (.delete k) = LiveSet.step s (.delete k) := by simp [LiveSet.step,h]
      rw [drop, ih, lookup_cons]
      by_cases hj : j=k
      · simp [hj]
      · simp [hj,h,Ne.symm hj]
    · have keep : LiveSet.step (p::s) (.delete k) = p :: LiveSet.step s (.delete k) := by simp [LiveSet.step,h]
      rw [keep, lookup_cons, ih, lookup_cons]
      by_cases hj : j=k <;> by_cases hp : p.1=j <;> simp_all

private theorem simulate (r : Overlay w) (s : LiveSet w) (eq : ∀ k, value r k = s.lookup k)
    (op : Op w) (ha : OpAdmissible s op) (j : Key w) :
    value (ordinary r op) j = (s.step op).lookup j := by
  cases op with
  | query => exact eq j
  | insert k v =>
    rw [lookup_insert _ _ _ _ ha]
    by_cases h : j=k
    · simp [h,ordinary,value]
    · by_cases hd : j ∈ r.deleted <;> simpa [value,ordinary,h,hd] using eq j
  | delete k =>
    rw [lookup_delete]
    by_cases h : j=k
    · simp [h,ordinary,value]
    · by_cases hd : j ∈ r.deleted <;> simpa [ordinary,value,h,hd] using eq j

private theorem fresh_value (s : LiveSet w) (k : Key w) :
    value (fresh s) k = s.lookup k := by simp [fresh,value]

private theorem state_spec {N : ℕ} {ε : ℝ} (he : 0 < ε) (σ : List (Op w))
    (hv : Valid N ε σ) (T n : ℕ) (hn : n ≤ σ.length) :
    (∀ k, value (stateAt T σ n) k = (liveBefore σ n).lookup k) ∧
    (stateAt T σ n).base.volume ≤ N := by
  induction n with
  | zero => exact ⟨fresh_value [],Nat.zero_le _⟩
  | succ i ih =>
    have hi : i < σ.length := by omega
    obtain ⟨hval,hsize⟩ := ih hi.le
    have next : liveBefore σ (i+1) = (liveBefore σ i).step σ[i] := by
      rw [liveBefore,List.take_succ_eq_append_getElem hi,List.foldl_append]
      rfl
    rw [stateAt, List.getElem?_eq_getElem hi]
    dsimp only
    split
    · refine ⟨fun k => next ▸ simulate _ _ hval _ (hv i hi).1 k, ?_⟩
      cases σ[i] <;> exact hsize
    · refine ⟨fresh_value _, ?_⟩
      have upper : (1-ε)*(N:ℝ) ≤ N := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      exact_mod_cast (hv i hi).2.trans upper


theorem positive {N T i : ℕ} {ε : ℝ} (he : 0 < ε) {σ : List (Op w)} (hv : Valid N ε σ)
    (hi : i ≤ σ.length) {k : Key w} {v : Value w} (hit : (stateAt T σ i).inserted k=some v) :
    (liveBefore σ i).lookup k=some v := by
  rw [←(state_spec he σ hv T i hi).1 k]; simp [value,hit]

def scale (base : ℕ→ℕ) (c : ℕ) := dim c*2^(base c)
def cls (k : Key w) (v : Value w) := Nat.log 2 (itemLength k v)
def insWeight (base : ℕ→ℕ) : Op w→ℕ
  | .insert k v => scale base (cls k v)
  | _ => 0

def readWeight (base : ℕ→ℕ) (ans : Key w→Answer w) : Op w→ℕ
  | .query k => ((ans k).map (fun v => dim (cls k v))).getD 0
  | .delete k => ((ans k).map (fun v => scale base (cls k v))).getD 0
  | .insert _ _ => 0

theorem item_pos (k : Key w) (v : Value w) : 1 ≤ itemLength k v := by
  have hk := List.length_pos_iff.mpr k.property; unfold itemLength; omega

theorem dim_le (k : Key w) (v : Value w) : dim (cls k v) ≤ 2*itemLength k v := by
  unfold cls dim; rw [pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by have := item_pos k v; omega))

theorem bound {N T : ℕ} {ε δ D : ℝ} {base : ℕ→ℕ} (he : 0 < ε) (hd : 0 < δ) (hD : 0 < D)
    (depth : DepthBudget δ D base) (σ : List (Op w)) (hv : Valid N ε σ) (i : Fin σ.length) :
    ((1+insWeight base σ[i]+readWeight base (stateAt T σ i).inserted σ[i] : ℕ):ℝ) ≤
      (3+2*D)*budget 1 δ (liveBefore σ i) σ[i] := by
  let S := liveBefore σ i
  have one (k : Key w) (v : Value w) : (1:ℝ) ≤ itemLength k v := by exact_mod_cast item_pos k v
  have logs (l : ℕ) : 1 ≤ (logC l)^(1+δ) :=
    Real.one_le_rpow (le_max_left ..) (by linarith)
  have large (k : Key w) (v : Value w) : (scale base (cls k v):ℝ) ≤
      (2*D)*((itemLength k v:ℝ)*(logC (itemLength k v))^(1+δ)) := by
    have hl : ((dim (cls k v)):ℝ) ≤ 2*(itemLength k v:ℝ) := by exact_mod_cast dim_le k v
    have hg := depth.2 (itemLength k v) (item_pos k v)
    unfold scale; push_cast
    exact (mul_le_mul hl hg (by positivity) (by positivity)).trans_eq (by ring)
  have admiss := (hv i i.isLt).1
  change OpAdmissible (liveBefore σ i) σ[i] at admiss
  cases op : σ[i] with
  | insert k v =>
    simp only [insWeight,readWeight,budget,Nat.add_zero,Nat.cast_add,Nat.cast_one,div_one]
    have data := large k v; have hb := one_le_mul_of_one_le_of_one_le (one k v) (logs (itemLength k v)); nlinarith
  | query k =>
    cases q : (stateAt T σ i).inserted k with
    | none =>
      simp only [insWeight,readWeight,q,Option.map_none,Option.getD_none,Nat.add_zero,Nat.cast_one,budget,div_one]
      cases eq : (liveBefore σ i).lookup k with
      | none => simp; linarith
      | some v => simp; nlinarith [one k v,mul_nonneg hD.le (Nat.cast_nonneg (itemLength k v))]
    | some v =>
      have eq := positive he hv i.isLt.le q
      simp only [insWeight,readWeight,q,Option.map_some,Option.getD_some,Nat.add_zero,Nat.cast_add,Nat.cast_one,budget,eq,div_one]
      have d : (dim (cls k v):ℝ) ≤ 2*(itemLength k v:ℝ) := by exact_mod_cast dim_le k v
      nlinarith [one k v,mul_nonneg hD.le (Nat.cast_nonneg (itemLength k v))]
  | delete k =>
    rw [op] at admiss
    cases eq : (liveBefore σ i).lookup k with
    | none => simp [OpAdmissible,eq] at admiss
    | some v =>
      have hb := one_le_mul_of_one_le_of_one_le (one k v) (logs (itemLength k v))
      cases q : (stateAt T σ i).inserted k with
      | none =>
        simp only [insWeight,readWeight,q,Option.map_none,Option.getD_none,Nat.add_zero,Nat.cast_one,budget,eq,div_one]
        nlinarith [mul_nonneg hD.le (by linarith : 0 ≤ (itemLength k v:ℝ)*logC (itemLength k v)^(1+δ))]
      | some u =>
        have same := positive he hv i.isLt.le q; rw [eq,Option.some.injEq] at same; subst u
        simp only [insWeight,readWeight,q,Option.map_some,Option.getD_some,Nat.add_zero,Nat.cast_add,Nat.cast_one,budget,eq,div_one]
        nlinarith [large k v]

end CatalanHashing.Dynamic.WindowBudget
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.WindowEnvelopes
open WindowBudget BufferTraceCorrect LayoutState CopyPool AllocationHistory LayoutBounds BufferAction HistoricalScans OperationBounds

structure Data (w : ℕ) where
  dir : Key w→Omega w→ℕ
  bad : Key w→Omega w→ℕ
  R : Name w→Omega w→ℕ
  B : Name w→Omega w→ℕ

structure Spec {w : ℕ} (C : ℝ≥0) (N K : ℕ) (base : ℕ→ℕ) (V : Plan w) (d : Data w) : Prop where
  mDir : ∀ k,Measurable (d.dir k)
  mBad : ∀ k,Measurable (d.bad k)
  mR : ∀ x,Measurable (d.R x)
  mB : ∀ x,Measurable (d.B x)
  dirMean : ∀ k,(∫⁻ ω,(d.dir k ω:ℝ≥0∞) ∂omegaMeasure w) ≤ C
  badMean : ∀ k,(∫⁻ ω,(d.bad k ω:ℝ≥0∞) ∂omegaMeasure w) ≤ C
  rMean : ∀ x,(∫⁻ ω,(d.R x ω:ℝ≥0∞) ∂omegaMeasure w) ≤ C*dim x.2
  bMean : ∀ x,(∫⁻ ω,(d.B x ω:ℝ≥0∞) ∂omegaMeasure w) ≤ C*scale base x.2
  repay : ∀ x,(∫⁻ ω,((d.R x ω / dim x.2*d.B x ω:ℕ):ℝ≥0∞) ∂omegaMeasure w) ≤ C*scale base x.2
  directory : ∀ k ω (s : State K w) Q code base' fp,Good Q code base' (homeAt K ω) fp s → s.pool⊆V.pool →
    DirectoryAccess.first s.tab (homeAt K ω k)+1 ≤ d.dir k ω
  collision : ∀ k,∀ᵐ ω ∂omegaMeasure w,Clean (tagAt N ω) (keys V.pool) k ∨ 2^K ≤ d.bad k ω
  primary : ∀ x ω (s : State K w) Q code base' fp,Good Q code base' (homeAt K ω) fp s → s.pool⊆V.pool → x∈s.pool →
    (s.ver x).finish ≤ d.R x ω
  backup : ∀ x ω,Covers K V x.1 x.2 ω (d.B x ω)

theorem exist_data :
    ∃ C : ℝ≥0,1 ≤ C ∧ ∀ (w N K T : ℕ) (setup : Setup N K T w) (base : ℕ→ℕ) (V : Plan w),
      mass V.pool ≤ T → AllocationPlan.ShapeAll K base (CopyPool.count V.pool) V.levels →
      (∀ l∈V.levels,(levelKeys V.pool V.assigned l).card=l.used) → ∃ d : Data w,Spec C N K base V d := by
  classical
  obtain ⟨P,hP⟩ := HistoricalPrimary.historical
  obtain ⟨B,hB⟩ := HistoricalScans.all_levels
  obtain ⟨Z,hZ⟩ := HistoricalScans.directory
  let M : ℝ≥0 := 1+P+B+Z
  have one : 1 ≤ M := by
    exact_mod_cast (show (1:ℝ) ≤ 1+(P:ℝ)+(B:ℝ)+(Z:ℝ) by linarith [P.2,B.2,Z.2])
  have pM : P ≤ M := by
    exact_mod_cast (show (P:ℝ) ≤ 1+(P:ℝ)+(B:ℝ)+(Z:ℝ) by linarith [P.2,B.2,Z.2])
  have bM : B ≤ M := by
    exact_mod_cast (show (B:ℝ) ≤ 1+(P:ℝ)+(B:ℝ)+(Z:ℝ) by linarith [P.2,B.2,Z.2])
  have zM : Z ≤ M := by
    exact_mod_cast (show (Z:ℝ) ≤ 1+(P:ℝ)+(B:ℝ)+(Z:ℝ) by linarith [P.2,B.2,Z.2])
  have grow : M ≤ 2*M := by simp [two_mul]
  have o : (1:ℝ≥0∞) ≤ M := by exact_mod_cast one
  have p : (P:ℝ≥0∞) ≤ M := by exact_mod_cast pM
  have b : (B:ℝ≥0∞) ≤ M := by exact_mod_cast bM
  have z : (Z:ℝ≥0∞) ≤ M := by exact_mod_cast zM
  have gg : (M:ℝ≥0∞) ≤ (2*M:ℝ≥0) := by exact_mod_cast grow
  refine ⟨2*M,one.trans grow,?_⟩
  intro w N K T setup base V volume shape counts
  haveI := HistoricalBackup.probability w
  have size := (key_card V.pool).trans volume
  have big := setup.groups
  have fits := setup.fits
  have pos := setup.threshold
  let D0 (k : Key w) := hZ K w (keys V.pool) (by omega) k
  let F0 (k : Key w) := FingerprintCost.available (N:=N) (G:=2^K) (by omega) fits (keys V.pool) (by omega) k
  let B0 (x : Name w) := hB K w base V shape counts x.1 x.2
  let R0 (x : Name w) (mem : x∈V.pool) := hP w N K T setup V.pool volume x mem
  let d : Data w := ⟨fun k => (D0 k).choose,fun k => (F0 k).choose,
    fun x => if h : x∈V.pool then (R0 x h).choose else fun _ => 0,fun x => (B0 x).choose⟩
  have dimpos (c : ℕ) : 0 < dim c := by unfold dim; positivity
  have dlarge (c : ℕ) : 2^c ≤ dim c := by unfold dim; rw [pow_succ]; omega
  have rMeas (x : Name w) : Measurable (d.R x) := by
    by_cases hx : x∈V.pool
    · simpa [d,hx] using (R0 x hx).choose_spec.1
    · simp [d,hx,measurable_const]
  have rSq (x : Name w) : (∫⁻ ω,(d.R x ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ M*(dim x.2 : ℝ≥0∞)^2 := by
    by_cases hx : x∈V.pool
    · simp only [d,dif_pos hx]
      apply (R0 x hx).choose_spec.2.2.1.trans
      gcongr; exact_mod_cast dlarge _
    · simp [d,hx]
  have bSq (x : Name w) : (∫⁻ ω,(d.B x ω:ℝ≥0∞)^2 ∂omegaMeasure w) ≤ M*((dim x.2:ℝ≥0∞)*(2^(base x.2):ℕ))^2 := by
    apply (B0 x).choose_spec.2.1.trans
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right b bot_le
  refine ⟨d,⟨fun k => (D0 k).choose_spec.1,fun k => (F0 k).choose_spec.1,rMeas,fun x => (B0 x).choose_spec.1,?_,
    fun k => (F0 k).choose_spec.2.1.trans (o.trans gg),?_,?_,?_,?_,fun k => (F0 k).choose_spec.2.2,?_,fun x => (B0 x).choose_spec.2.2⟩⟩
  · intro k; apply le_trans _ ((D0 k).choose_spec.2.1.trans (z.trans gg))
    apply lintegral_mono; intro ω; dsimp only
    exact_mod_cast (show d.dir k ω ≤ (d.dir k ω)^2 by nlinarith [Nat.mul_self_le_mul_self (Nat.zero_le (d.dir k ω)),Nat.sub_add_cancel (show 1 ≤ d.dir k ω+1 by omega)])
  · intro x; by_cases hx : x∈V.pool
    · simp only [d,dif_pos hx]; apply (R0 x hx).choose_spec.2.1.trans
      gcongr; exact pM.trans grow; exact_mod_cast dlarge _
    · simp [d,hx]
  · intro x
    have f := WindowMoments.restore (omegaMeasure w) (dim x.2) (2^(base x.2)) (dimpos _) (by positivity)
      (fun _ => dim x.2) (d.B x) (fun _ => 1) measurable_const (M:ℝ≥0∞) (by
        simp only [lintegral_const,measure_univ,mul_one]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right o (bot_le : 0 ≤ (dim x.2:ℝ≥0∞)^2)) (bSq x) (by simp)
    simpa [scale] using f
  · intro x
    have f := WindowMoments.restore (omegaMeasure w) (dim x.2) (2^(base x.2)) (dimpos _) (by positivity)
      (d.R x) (d.B x) (fun ω => d.R x ω / dim x.2) (rMeas x) (M:ℝ≥0∞) (rSq x) (bSq x) (fun _ => Nat.div_mul_le_self ..)
    simpa [scale] using f
  · intro k ω s Q code base' fp good incl
    apply (D0 k).choose_spec.2.2 ω s Q code base' fp good (Finset.image_subset_image incl)
  · intro x ω s Q code base' fp good incl mem
    have hx := incl mem
    simpa [d,hx] using (R0 x hx).choose_spec.2.2.2 ω s Q code base' fp good incl mem

end CatalanHashing.Dynamic.WindowEnvelopes
end

section
namespace CatalanHashing.Dynamic.StoreAudit
open ChooseBackup StoreNames StorePaint StorePost StoreCommit LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites PrimaryVersions BackupInvariant LowLoadReads ExactLookup StoreKernel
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
      Runs (writeItem code Q (2^K) t.val (fp k) d k v (more,l,j)) (rows Q s.fields t) more (rows Q s'.fields t) (2^K) ∧ WriteMove.Move Q code base home fp s k v s' := by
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
  refine ⟨u,post.1,rfl,rfl,post.2,?_,.commit d en hd le more l j sel slot free⟩
  unfold writeItem
  have first := BackupWrites.execute Q t j l a s.fields (2^K) (fun i hi => Nat.mod_lt _ (by positivity))
  apply bind_ok first
  apply bind_ok (weaken place le)
  apply bind_ok (opt_ok en _ _)
  apply bind_ok (change_entry Q painted t d _ hd hd updated pos rad.2.2 small)
  exact pure_ok _ _ _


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
        (rows Q s.fields t) (none,u.levels) (rows Q u.fields t) (2^K) ∧ WriteMove.Move Q code base home fp s k v u := by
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
  obtain ⟨u,ok,levels,pool,reference,finish,mv⟩ := StoreAudit.write N K T w setup code base home fp s h k v d hd slot free
    volume fpFits more l j sel
  have run : Runs (store code Q (2^K) K t.val (fp k) base s.levels ⟨cs,some g⟩ k v) rs more (rows Q u.fields t) (2^K) := by
    rw [factor]
    apply bind_ok known
    apply bind_ok (chosen ▸ opt_ok d rs _)
    apply bind_ok (find_run Q (2^K) K t.val p.val c rs s.levels (by positivity) (len ..))
    apply bind_ok pick; exact finish
  refine ⟨u,ok,pool,reference,?_,mv⟩
  unfold checkedInstructions; rw [(serialization setup h).2]
  apply bind_ok dir; rw [levels]
  exact bind_ok run (pure_ok _ _ _)


end CatalanHashing.Dynamic.StoreAudit
end

section
namespace CatalanHashing.Dynamic.LoggedTrace
open LayoutState LayoutMaintenance LayoutBounds BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace
open ExactLookup BackupLevels WindowRouting WindowCharges ThreeLaneBuffer BufferExecution CopyPool BufferTraceCorrect AllocationHistory

inductive Change {K w : ℕ} (Q : ℕ) (code : Codebook w) (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ)
    (s : State K w) : Op w→State K w→Prop where
  | read (k : Key w) (del : Bool) {f vs} (mv : ReadMove.Move Q code s k (home k) del f vs) :
    Change Q code base home fp s (RunQuery.queryOp k del) (edit s f vs)
  | store (k : Key w) (v : Value w) {u} (mv : WriteMove.Move Q code base home fp s k v u) :
    Change Q code base home fp s (.insert k v) u

theorem planned {K w Q : ℕ} {code : Codebook w} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ}
    {s u : State K w} {op : Op w} (ch : Change Q code base home fp s op u) :
    project u=AllocationHistory.update K base (project s) op ∧ Extends K (project s) (project u) := by
  cases ch with
  | read k del mv =>
    have h := AllocationHistory.read code s k _ del _ _ mv
    refine ⟨?_,h ▸ AllocationHistory.refl K (project s)⟩
    cases del <;> exact h
  | store _ _ mv => exact ⟨written mv,grow mv⟩

theorem monotone {K w N T : ℕ} (setup : Setup N K T w) {code : Codebook w} (goodCode : GoodCode code)
    {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ} {s u : State K w} {op : Op w}
    (before : Good (fieldRadix N) code base home fp s) (after : Good (fieldRadix N) code base home fp u)
    (mass : CopyPool.mass s.pool ≤ T) (ch : Change (fieldRadix N) code base home fp s op u)
    (x : Name w) (mem : x∈s.pool) : (s.ver x).finish ≤ (u.ver x).finish := by
  cases ch with
  | store k v mv => exact WriteMove.monotone_end before after mv x mem
  | read k del mv =>
    cases mv with
    | stay => exact le_rfl
    | mark => exact le_rfl
    | fix d hd r own entry live en le miss =>
      let y := (k,r.cls)
      by_cases eq : x=y
      · subst x
        have adv := ReadMove.extent setup goodCode before mass k d r own entry en miss after
        change _ ≤ (Function.update s.ver y _ y).finish
        rw [Function.update_self]; exact (Nat.le_add_right _ _).trans adv
      · change _ ≤ (Function.update s.ver y _ x).finish
        rw [Function.update_of_ne eq]

theorem one {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (ω : Omega w) (s : State K w)
    (h : Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s) (op : Op w)
    (capacity : mass s.pool+(match op with | .insert k v => itemLength k v | _ => 0) ≤ T) :
    ∃ u : State K w, ∃ n ≤ 2^K, Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) u ∧
      u.pool=stepPool s.pool op ∧ logical u=answerChange (logical s) op ∧
      runExact code N K base op ω (snap (N:=N) s)=some ⟨(reply (logical s) op,u.levels),rows (fieldRadix N) u.fields (homeAt K ω (opKey op)),n⟩ ∧
      Change (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s op u := by
  let Q := fieldRadix N
  let home := homeAt K ω
  let fp := tagAt N ω
  have qr (k : Key w) (del : Bool) (volume : mass s.pool ≤ T) :
      ∃ u : State K w, ∃ n ≤ 2^K, Good Q code base home fp u ∧ u.pool=s.pool ∧
        logical u=(if del then Function.update (logical s) k none else logical s) ∧
        runExact code N K base (RunQuery.queryOp k del) ω (snap (N:=N) s)=
          some ⟨(logical s k,u.levels),rows Q u.fields (home k),n⟩ ∧
        Change Q code base home fp s (RunQuery.queryOp k del) u := by
    obtain ⟨f,vs,⟨n,lim,run⟩,ok,eq,mv⟩ := QueryAudit.checked setup code good base home fp s h volume k del
    refine ⟨edit s f vs,n,lim,ok,rfl,eq,?_,.read k del mv⟩
    cases del <;> exact run
  cases op with
  | query k => exact qr k false (by simpa using capacity)
  | delete k => exact qr k true (by simpa using capacity)
  | insert k v =>
    obtain ⟨u,ok,pool,eq,⟨n,lim,run⟩,mv⟩ := StoreAudit.checked setup code base density home fp s h k v capacity (tag_fits N ω k)
    exact ⟨u,n,lim,ok,pool,eq,run,.store _ _ mv⟩

noncomputable def plans {w : ℕ} (K T : ℕ) (base : ℕ→ℕ) (σ : List (Op w)) : ℕ→Plan w
  | 0 => AllocationHistory.empty w
  | i+1 => match σ[i]? with
    | none => plans K T base σ i
    | some op => if rebuildEpoch T σ i=rebuildEpoch T σ (i+1) then AllocationHistory.update K base (plans K T base σ i) op else AllocationHistory.empty w

structure At {N K T w : ℕ} (code : Codebook w) (base : ℕ→ℕ) (σ : List (Op w)) (ω : Omega w) (i : ℕ) (s : State K w) : Prop where
  good : Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s
  volume : mass s.pool ≤ rebuildPrefix σ i%T
  image : beforeExact (G:=2^K) code N K T base ω σ i=snap (N:=N) s
  values : logical s=(stateAt T σ i).inserted
  catalog : project s=plans K T base σ i

def Edge {N K T w : ℕ} (code : Codebook w) (base : ℕ→ℕ) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length)
    (s u : State K w) : Prop :=
  if i∈ordinaryIndices T σ then Change (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s σ[i] u else u=LayoutState.initial K w

theorem walk {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (ω : Omega w) (σ : List (Op w)) :
    ∃ S : ℕ→State K w,S 0=LayoutState.initial K w ∧ (∀ i ≤ σ.length,At (N:=N) (T:=T) code base σ ω i (S i)) ∧
      ∀ i : Fin σ.length,Edge (N:=N) (T:=T) code base σ ω i (S i) (S (i.val+1)) := by
  let init := LayoutState.initial K w
  have start := initial_ok setup code base ω
  have startAt : At (N:=N) (T:=T) code base σ ω 0 init :=
    ⟨start.1,by rw [start.2.2.1]; exact Nat.zero_le _,start.2.1.symm,start.2.2.2,from_empty ..⟩
  have hprefix (n : ℕ) (hn : n ≤ σ.length) :
      ∃ S : ℕ→State K w,S 0=init ∧ (∀ i ≤ n,At (N:=N) (T:=T) code base σ ω i (S i)) ∧
        ∀ i : Fin σ.length,i.val < n → Edge (N:=N) (T:=T) code base σ ω i (S i) (S (i.val+1)) := by
    induction n with
    | zero => exact ⟨fun _ => init,rfl,by intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; exact startAt,by simp⟩
    | succ n ih =>
      have lt : n < σ.length := by omega
      obtain ⟨S,startS,okS,steps⟩ := ih lt.le
      let i : Fin σ.length := ⟨n,lt⟩
      let s := S n
      have before := okS n le_rfl
      have step : ∃ u : State K w,At (N:=N) (T:=T) code base σ ω (n+1) u ∧ Edge (N:=N) (T:=T) code base σ ω i s u := by
        by_cases same : rebuildEpoch T σ n=rebuildEpoch T σ (n+1)
        · have ord : i∈ordinaryIndices T σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩
          have remain := available σ n lt same
          have room := Nat.mod_lt (rebuildPrefix σ (n+1)) setup.threshold
          have charge := BufferTraceCorrect.charge σ[n]
          have volume := before.volume
          obtain ⟨u,m,le,good',pool,values,run,ch⟩ := one setup code good base density ω (S n) before.good σ[n] (by
            apply (Nat.add_le_add volume _).trans (remain ▸ room.le)
            cases σ[n] <;> simp [Op.rebuildWords])
          refine ⟨u,⟨good',?_,?_,?_,?_⟩,by unfold Edge; rw [if_pos ord]; exact ch⟩
          · rw [pool]; have d := mass_step (S n).pool σ[n]; omega
          · simp only [beforeExact,List.getElem?_eq_getElem lt,if_pos same,before.image,run]
            change (imageFrom (homeAt K ω (opKey σ[n])) (rows (fieldRadix N) u.fields _),_) = snap u
            rw [from_rows,List.take_of_length_le (serialization setup good').1]; rfl
          · rw [values,before.values]; simp only [stateAt,List.getElem?_eq_getElem lt,if_pos same]; cases σ[n] <;> rfl
          · rw [(planned ch).1,before.catalog]; simp only [plans,List.getElem?_eq_getElem lt,if_pos same]
        · have no : i∉ordinaryIndices T σ := fun hi => same (Finset.mem_filter.mp hi).2
          refine ⟨init,⟨start.1,by rw [start.2.2.1]; exact Nat.zero_le _,?_,?_,?_⟩,by simp [Edge,no,init]⟩
          · simpa only [beforeExact,List.getElem?_eq_getElem lt,if_neg same] using start.2.1.symm
          · simpa only [stateAt,List.getElem?_eq_getElem lt,if_neg same,fresh] using start.2.2.2
          · simpa only [plans,List.getElem?_eq_getElem lt,if_neg same] using from_empty K w
      obtain ⟨u,ok,edge⟩ := step
      let S' := Function.update S (n+1) u
      refine ⟨S',by simpa [S'] using startS,?_,?_⟩
      · intro j hj; by_cases eq : j=n+1
        · subst j; simpa [S'] using ok
        · simpa only [S',Function.update_of_ne eq] using okS j (by omega)
      · intro j hj; by_cases eq : j.val=n
        · have same : j=i := Fin.ext eq; subst j
          simpa only [S',i,Function.update_self,Function.update_of_ne (show n≠n+1 by omega)] using edge
        · simpa only [S',Function.update_of_ne (show j.val≠n+1 by omega),Function.update_of_ne (show j.val+1≠n+1 by omega)] using steps j (by omega)
  obtain ⟨S,initS,all,edges⟩ := hprefix σ.length le_rfl
  exact ⟨S,initS,all,fun i => edges i i.isLt⟩

end CatalanHashing.Dynamic.LoggedTrace
end

section
namespace CatalanHashing.Dynamic.QueryCharges
open LayoutState LayoutLookup LayoutBounds LayoutMaintenance BufferImage BufferWords BufferAction BufferPass LowLoadAccess
open ExactLookup LayoutRefresh PrimaryCopies PhysicalPrimary LowLoadTrace BackupContents CopyPool QueryKernel ReadMove
open OperationBounds BackupScanBounds RunQuery BackupLevels BufferExecution ThreeLaneBuffer

theorem complete {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code)
    (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s : State K w)
    (h : Good (fieldRadix N) code base home fp s) (volume : mass s.pool ≤ T) (k : Key w) (del : Bool)
    (ls : List (ℕ×Record))
    (valid : ∀ d r,(d,r)∈ls → d < 2^K ∧ s.fields.entries (shift (home k) d)=some r)
    (info : ∀ d r,(d,r)∈ls → d < DirectoryAccess.first s.tab (home k) ∧ r.fingerprint=fp k) :
    let Q := fieldRadix N
    let t := home k
    let ans := answerOn s k t ls
    ∃ f vs, let next := edit s f vs
      Runs (checkedLookup code Q (2^K) K t.val s.levels k del ls) (rows Q s.fields t) ans (rows Q f t) (2^K) ∧
      Good Q code base home fp next ∧ logical next=afterRead (logical s) k del ans ∧ Move Q code s k t del f vs ∧
      ∀ n,Clean fp (keys s.pool) k → ReadBudget home s k del vs n →
        Runs (checkedLookup code Q (2^K) K t.val s.levels k del ls) (rows Q s.fields t) ans (rows Q f t) n := by
  let Q := fieldRadix N
  let t := home k
  let rs := rows Q s.fields t
  obtain ⟨one,_,space⟩ := radix setup
  induction ls with
  | nil => exact ⟨s.fields,s.ver,pure_ok _ _ _,h,by simp [answerOn,afterRead,edit],.stay del,fun _ _ _ => pure_ok _ _ _⟩
  | cons a tail ih =>
    obtain ⟨d,r⟩ := a
    let p := shift t d
    have ⟨hd,rec⟩ := valid d r (by simp)
    have ⟨dg,tag⟩ := info d r (by simp)
    have tailProof := ih (fun j b mem => valid _ _ (by simp [mem])) (fun j b mem => info _ _ (by simp [mem]))
    obtain ⟨f,vs,tailRun,tailGood,tailAnswer,tailMove,tailCost⟩ := tailProof
    have owner := h.directory.paired p
    rw [show s.fields.entries p=some r from rec] at owner
    obtain ⟨y,oy⟩ := Option.isSome_iff_exists.mp owner
    by_cases live : r.live
    · obtain ⟨prim,found,reads,more,content,real,raw⟩ := PayloadRead.read setup code good base home fp s h volume k y p r oy rec
      have off : ((t.val+d)%2^K)=p.val := rfl
      by_cases eq : y=k
      · subst y
        have ⟨member,_,_,extent⟩ := h.current p k oy r rec
        have exG : r.extent ≤ 2^K := extent ▸ (h.certified _ member).1.bounded
        have yes : r.live ∧ s.tab (shift (home k) d)=some k := ⟨live,oy⟩
        obtain ⟨xs,foundData⟩ := Option.isSome_iff_exists.mp (real rfl)
        obtain ⟨matchKey,matchVal⟩ := content xs foundData
        rw [foundData] at more
        simp only [answerOn,if_pos yes]
        cases del with
        | true =>
          obtain ⟨run,good',update⟩ := erased h one space k d hd r oy rec
          refine ⟨_,_,?_,good',update,.mark d hd r oy rec live,by
            intro n clean allowed
            have ctl := allowed.2 p r oy rec live
            have fst := tight_recover (home:=home) code k p r reads exG ctl.1
            have snd := tight_extra h k p r prim _ more (fun _ => ctl.2.2 (Or.inl rfl))
            unfold checkedLookup; simp only [if_pos live,off]
            apply bind_ok fst; apply bind_ok snd
            simp only [matchKey,if_true]; rw [matchVal]
            have pos : 0 < Q := by omega
            exact bind_ok (change_entry Q s.fields t d n hd (dg.trans_le ((Nat.le_succ _).trans allowed.1))
              (some {r with live:=false}) pos space h.headers) (pure_ok _ _ _)⟩
          unfold checkedLookup
          simp only [if_pos live,off]
          apply bind_ok reads
          apply bind_ok more
          simp only [matchKey,if_true]
          rw [matchVal]; exact bind_ok run (pure_ok _ _ _)
        | false =>
          cases hp : prim with
          | some decoded =>
            refine ⟨s.fields,s.ver,?_,h,rfl,.stay false,by
              intro n clean allowed
              have ctl := allowed.2 p r oy rec live
              have fst := tight_recover (home:=home) code k p r (hp ▸ reads) exG ctl.1
              have snd := tight_extra (n:=n) h k p r (some decoded) _ (hp ▸ more) (by simp)
              unfold checkedLookup; simp only [if_pos live,off]
              apply bind_ok fst; apply bind_ok snd
              simp only [matchKey,if_true,Bool.false_eq_true,if_false,Option.isNone_some,matchVal]
              exact pure_ok _ _ _⟩
            unfold checkedLookup; simp only [if_pos live,off]
            apply bind_ok (hp ▸ reads)
            apply bind_ok (hp ▸ more)
            simp only [matchKey,if_true,Bool.false_eq_true,if_false,Option.isNone_some,matchVal]
            exact pure_ok _ _ _
          | none =>
            have correctWords := raw hp xs foundData
            obtain ⟨en,le,place,record,good',update⟩ := refreshed setup h volume k d hd r oy rec
            refine ⟨_,_,?_,good',update,.fix d hd r oy rec live en le (hp ▸ reads),by
              intro n clean allowed
              have ctl := allowed.2 p r oy rec live
              simp only [Function.update_self] at ctl
              have advance := ReadMove.extent setup good h volume k d r oy rec en (hp ▸ reads) good'
              have fst := tight_recover (home:=home) code k p r (hp ▸ reads) exG ctl.1
              have snd := tight_extra h k p r none _ (hp ▸ more) (fun _ => ctl.2.2 (Or.inr advance))
              unfold checkedLookup; simp only [if_pos live,off]
              apply bind_ok fst; apply bind_ok snd
              simp only [matchKey,if_true,Bool.false_eq_true,if_false,Option.isNone_none]
              rw [correctWords]
              apply bind_ok (weaken place ctl.2.1)
              apply bind_ok (pure_ok en _ _)
              apply bind_ok (weaken record ((Nat.add_le_add_right dg.le 1).trans allowed.1))
              rw [correctWords] at matchVal
              rw [matchVal]; exact pure_ok _ _ _⟩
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
        refine ⟨f,vs,?_,tailGood,tailAnswer,tailMove,fun n clean _ => (eq (clean_owner h clean oy rec tag)).elim⟩
        unfold checkedLookup; simp only [if_pos live,off]
        apply bind_ok reads; apply bind_ok more
        cases hh : found with
        | none => exact tailRun
        | some xs =>
          have mismatch : xs.take r.keyLength≠k.val := fun e => ne ((content xs hh).1.symm.trans e)
          simpa only [if_neg mismatch] using tailRun
    · have no : ¬(r.live ∧ s.tab (shift (home k) d)=some k) := fun hh => live hh.1
      refine ⟨f,vs,?_,tailGood,?_,tailMove,by
        intro n clean allowed; rw [checkedLookup,if_neg live,answerOn,if_neg no]; exact tailCost n clean allowed⟩
      · rw [checkedLookup,if_neg live,answerOn,if_neg no]; exact tailRun
      · simpa only [answerOn,if_neg no] using tailAnswer


theorem checked {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code)
    (base : ℕ→ℕ) (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s : State K w)
    (h : Good (fieldRadix N) code base home fp s) (volume : mass s.pool ≤ T) (k : Key w) (del : Bool) :
    let Q := fieldRadix N
    let t := home k
    ∃ f vs, let s' := edit s f vs
      Runs (checkedInstructions code Q (2^K) K base (queryOp k del) (serialize s.levels) t.val (fp k))
        (rows Q s.fields t) (logical s k,s.levels) (rows Q f t) (2^K) ∧
      Good Q code base home fp s' ∧
        logical s'=(if del then Function.update (logical s) k none else logical s) ∧ Move Q code s k t del f vs ∧
        ∀ n,Clean fp (keys s.pool) k → ReadBudget home s k del vs n →
          Runs (checkedInstructions code Q (2^K) K base (queryOp k del) (serialize s.levels) t.val (fp k))
            (rows Q s.fields t) (logical s k,s.levels) (rows Q f t) n := by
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
  obtain ⟨f,vs,run,ok,eq,mv,cost⟩ := QueryCharges.complete setup code good base home fp s h volume k del cand valid (by
    intro d r hm; obtain ⟨_,le,_,tag⟩ := (DirectoryAccess.appears ..).1 hm
    exact ⟨by simpa only [Nat.zero_add] using le,tag⟩)
  rw [ans] at run eq cost
  refine ⟨f,vs,?_,ok,?_,mv,by
    intro n clean allowed
    have dir := weaken (DirectoryAccess.scan_dir Q home fp s.fields _ _ h.directory room k pos space h.headers) allowed.1
    unfold checkedInstructions; rw [(serialization setup h).2]
    cases del <;> apply bind_ok dir <;> exact bind_ok (cost n clean allowed) (pure_ok _ _ _)⟩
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


end CatalanHashing.Dynamic.QueryCharges
end

section
namespace CatalanHashing.Dynamic.StoreBounds
open LowLoadReads ChooseBackup OperationBounds BackupScanBounds LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites BackupParking BackupAddresses ReserveFrame DeletionLane BufferExecution

def Budget {K w : ℕ} (home : Key w→Fin (2^K)) (s u : State K w) (k : Key w) (c n : ℕ) :=
  DirectoryAccess.first s.tab (home k)+1 ≤ n ∧ (u.ver (k,c)).finish ≤ n ∧
  Limit home s s.levels k c n ∧ Limit home s u.levels k c n ∧
  ∀ a,ReadMove.remember s k=some a → Limit home s s.levels k a n

variable {K w Q : ℕ} {s : State K w} {home : Key w→Fin (2^K)} {base : ℕ→ℕ} {fp : Key w→ℕ}
  {code : Codebook w}

theorem identify_in (h : Good Q code base home fp s) (k : Key w) (cand : List (ℕ×Record))
    (valid : ∀ d r,(d,r)∈cand → s.fields.entries (shift (home k) d)=some r ∧ r.fingerprint=fp k)
    (clean : Clean fp (keys s.pool) k) (n : ℕ)
    (limit : ∀ a,ReadMove.remember s k=some a → Limit home s s.levels k a n) :
    let t := home k
    let rs := rows Q s.fields t
    Runs (identify Q (2^K) K t.val s.levels k cand) rs (hint s t k cand) rs n := by
  let t := home k
  let rs := rows Q s.fields t
  cases cand with
  | nil => exact pure_ok _ _ _
  | cons a tail =>
    obtain ⟨d,r⟩ := a
    let p := shift t d
    obtain ⟨entry,tag⟩ := valid d r (by simp)
    have has := h.directory.paired p
    rw [show s.fields.entries p=some r from entry] at has
    obtain ⟨y,own⟩ := Option.isSome_iff_exists.mp has
    have eq := clean_owner h clean own entry tag
    subst y
    have inKeys := (h.directory.placed.support k).2 ⟨_,own⟩
    have id := same_slot h own
    have rem : ReadMove.remember s k=some r.cls := by simp [ReadMove.remember,inKeys,id,entry,p,t]
    have ctl := limit r.cls rem
    have known := h.current p k own r entry
    have present := locate_real h k r.cls known.1
    rw [id] at present
    obtain ⟨box,atBox⟩ := Option.isSome_iff_exists.mp present
    have srch : Runs (findCopy Q (2^K) K t.val p.val r.cls s.levels) rs (some box) rs n := by
      have find := find_bound h k p.val r.cls n ctl
      rw [←atBox]; exact find
    obtain ⟨head,full⟩ := find_read h t p k r.cls own box atBox
    obtain ⟨xs,read⟩ := fetch_bound h k p.val r.cls n ctl box atBox
    rw [(single_valued read full).1] at read
    change Runs (identify Q (2^K) K t.val s.levels k ((d,r)::tail)) rs _ rs n
    unfold identify
    rw [show (t.val+d)%2^K=p.val by rfl]
    apply bind_ok srch; apply bind_ok read
    have who : s.tab (shift (home k) d)=some k := own
    simp only [hint,who,if_true,head,words_key,item,decide_true]
    exact pure_ok _ _ _

theorem room {k : Key w} {c j : ℕ} {more : List Level} {l : Level} (sel : Selection Q base home s k c more l j) :
    (levelKeys s.pool s.levelOf l).card < l.chunks K := by
  have use := ((sel.shape l.cls).fields l (List.mem_filter.mpr ⟨sel.exists_level,by simp⟩)).2.2.2.2
  have ct := sel.counts l sel.exists_level
  have pos := chunks_pos l K
  omega

theorem index {k : Key w} {c j : ℕ} {more : List Level} {l : Level} (sel : Selection Q base home s k c more l j) :
    j ≤ firstGap home s k l := by
  by_cases has : (k,c)∈s.pool
  · have park := (sel.prepared.local_data l sel.exists_level).parking
    let t := chunkHome l K (home k).val
    have hole := (first_empty park (room sel) t).2.1
    have own := (sel.reuse has).2
    by_contra! beyond
    apply (park.path k _ own (firstGap home s k l) _) hole
    rw [DeletionLane.distance_shift _ _ sel.index_bound]; exact beyond.le
  · exact (sel.fresh has).le

theorem selection (h : Good Q code base home fp s) {k : Key w} {c j n : ℕ} {more : List Level} {l : Level}
    (p : Fin (2^K)) (slot : Slot s k p) (sel : Selection Q base home s k c more l j)
    (limit : Limit home s more k c n)
    (wide : let t := home k; let rs := rows Q s.fields t
     Runs (select Q (2^K) K t.val p.val c base s.levels (locate Q (2^K) K t.val p.val c rs s.levels)) rs (more,l,j) rs (2^K)) :
    let t := home k
    let rs := rows Q s.fields t
    Runs (select Q (2^K) K t.val p.val c base s.levels (locate Q (2^K) K t.val p.val c rs s.levels)) rs (more,l,j) rs n := by
  let t := home k
  let rs := rows Q s.fields t
  let prev := locate Q (2^K) K t.val p.val c rs s.levels
  by_cases has : (k,c)∈s.pool
  · have present := locate_real h k c has
    rw [(slot k (key_mem has)).2 rfl] at present
    obtain ⟨⟨m,i,head⟩,where_⟩ := Option.isSome_iff_exists.mp present
    have got : prev=some (m,i,head) := where_
    have raw : Runs (select Q (2^K) K t.val p.val c base s.levels prev) rs (s.levels,m,i) rs n := by
      rw [got]; exact pure_ok _ _ _
    exact (single_valued raw wide).1 ▸ raw
  · have absent : prev=none := missing h t p c (fun y hy eq => has ((slot y (key_mem hy)).1 eq ▸ hy))
    change Runs (select Q (2^K) K t.val p.val c base s.levels prev) rs _ rs _
    rw [absent]; unfold select
    have res := sel.origin; rw [if_neg has] at res
    apply bind_ok (res ▸ opt_ok (more,l) rs n)
    have wideProbe := free_probe h sel.prepared sel.fits sel.tree sel.exists_level k p slot (by simpa [sel.class_eq] using has) (room sel)
    have narrow := probe_in l sel.prepared sel.exists_level sel.tree sel.fits (room sel) k p.val n (limit _ sel.exists_level sel.class_eq)
    have yes := (single_valued narrow wideProbe).1
    have probed : Runs (probe Q (2^K) t.val p.val l (l.chunks K) 0) rs (.free j) rs n := by
      rw [sel.fresh has,←yes]; exact narrow
    apply bind_ok probed; exact pure_ok _ _ _

end CatalanHashing.Dynamic.StoreBounds
end

section
namespace CatalanHashing.Dynamic.StoreCharges
open OperationBounds BackupScanBounds ChooseBackup StoreNames StorePaint StorePost StoreCommit LayoutState LayoutLookup LayoutMaintenance LayoutBounds CopyPool
open BufferWords BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace PrimaryCopies PhysicalPrimary BackupContents
open BackupLevels BackupWrites PrimaryVersions BackupInvariant LowLoadReads ExactLookup StoreKernel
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
      Runs (writeItem code Q (2^K) t.val (fp k) d k v (more,l,j)) (rows Q s.fields t) more (rows Q s'.fields t) (2^K) ∧ WriteMove.Move Q code base home fp s k v s' ∧
      ∀ n,d < n → (s'.ver (k,c)).finish ≤ n → Limit home s more k c n →
        Runs (writeItem code Q (2^K) t.val (fp k) d k v (more,l,j)) (rows Q s.fields t) more (rows Q s'.fields t) n := by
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
  refine ⟨u,post.1,rfl,rfl,post.2,?_,.commit d en hd le more l j sel slot free,by
    intro n within price ctl
    have endp : en ≤ n := by
      change (Function.update s.ver (k,c) ver (k,c)).finish ≤ n at price
      rw [Function.update_self] at price; exact price
    unfold writeItem
    have first := BackupWrites.execute Q t j l a s.fields n (by
      intro i hi
      have addr := BackupLevels.offset_bound l (2^K) t.val j i (sel.tree.phases l sel.exists_level) (hi.trans_lt fits)
      apply addr.trans_le
      exact (Nat.mul_le_mul_right l.span (Nat.add_le_add_right (StoreBounds.index sel) 2)).trans (ctl l sel.exists_level cl))
    apply bind_ok first
    apply bind_ok (weaken place endp)
    apply bind_ok (opt_ok en _ _)
    apply bind_ok (change_entry Q painted t d n hd within updated pos rad.2.2 small)
    exact pure_ok _ _ _⟩
  unfold writeItem
  have first := BackupWrites.execute Q t j l a s.fields (2^K) (fun i hi => Nat.mod_lt _ (by positivity))
  apply bind_ok first
  apply bind_ok (weaken place le)
  apply bind_ok (opt_ok en _ _)
  apply bind_ok (change_entry Q painted t d _ hd hd updated pos rad.2.2 small)
  exact pure_ok _ _ _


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
        (rows Q s.fields t) (none,u.levels) (rows Q u.fields t) (2^K) ∧ WriteMove.Move Q code base home fp s k v u ∧
      ∀ n,Clean fp (keys s.pool) k → StoreBounds.Budget home s u k c n →
        Runs (checkedInstructions code Q (2^K) K base (.insert k v) (serialize s.levels) t.val (fp k))
          (rows Q s.fields t) (none,u.levels) (rows Q u.fields t) n := by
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
  obtain ⟨u,ok,levels,pool,reference,finish,mv,tightWrite⟩ := StoreCharges.write N K T w setup code base home fp s h k v d hd slot free
    volume fpFits more l j sel
  have run : Runs (store code Q (2^K) K t.val (fp k) base s.levels ⟨cs,some g⟩ k v) rs more (rows Q u.fields t) (2^K) := by
    rw [factor]
    apply bind_ok known
    apply bind_ok (chosen ▸ opt_ok d rs _)
    apply bind_ok (find_run Q (2^K) K t.val p.val c rs s.levels (by positivity) (len ..))
    apply bind_ok pick; exact finish
  refine ⟨u,ok,pool,reference,?_,mv,by
    intro n clean budget
    obtain ⟨gBudget,primary,bNew,bMore,bOld⟩ := budget
    rw [levels] at bMore
    change g+1 ≤ n at gBudget
    have dirN := weaken (DirectoryAccess.scan_dir Q home fp s.fields _ _ h.directory room k pos space h.headers) gBudget
    have knownN := StoreBounds.identify_in h k cs (by
      intro a r mem; exact ⟨entries _ _ mem,((DirectoryAccess.appears ..).1 mem).2.2.2⟩) clean n bOld
    have dn : d < n := by
      by_cases has : k∈keys s.pool
      · have own := h.atSlot k has
        have gap := (DeletionLane.first_empty h.directory.placed room t).2.1
        have short : cdist t (s.slot k) < g := by
          by_contra! late
          exact h.directory.placed.path k _ own g late gap
        simp only [d,if_pos has]; omega
      · simp only [d,if_neg has]; omega
    have pickN := StoreBounds.selection h p slot sel bMore pick
    have finishN := tightWrite n dn primary bMore
    have runN : Runs (store code Q (2^K) K t.val (fp k) base s.levels ⟨cs,some g⟩ k v) rs more (rows Q u.fields t) n := by
      rw [factor]
      apply bind_ok knownN
      apply bind_ok (chosen ▸ opt_ok d rs n)
      apply bind_ok (find_bound h k p.val c n bNew)
      apply bind_ok pickN; exact finishN
    unfold checkedInstructions; rw [(serialization setup h).2]
    apply bind_ok dirN; rw [levels]; exact bind_ok runN (pure_ok _ _ _)⟩
  unfold checkedInstructions; rw [(serialization setup h).2]
  apply bind_ok dir; rw [levels]
  exact bind_ok run (pure_ok _ _ _)


end CatalanHashing.Dynamic.StoreCharges
end

section
namespace CatalanHashing.Dynamic.ChargedTrace
open LoggedTrace OperationBounds LayoutState LayoutMaintenance LayoutBounds BufferImage BufferAction BufferPass LowLoadAccess LowLoadTrace
open ExactLookup BackupLevels WindowRouting WindowCharges ThreeLaneBuffer BufferExecution CopyPool BufferTraceCorrect AllocationHistory

def Allow {K w : ℕ} (home : Key w→Fin (2^K)) (s u : State K w) : Op w→ℕ→Prop
  | .query k,n => ReadBudget home s k false u.ver n
  | .delete k,n => ReadBudget home s k true u.ver n
  | .insert k v,n => StoreBounds.Budget home s u k (Nat.log 2 (itemLength k v)) n

def Fits {K w : ℕ} (home : Key w→Fin (2^K)) (fp : Key w→ℕ) (s u : State K w) (op : Op w) (m : ℕ) :=
  ∀ n,Clean fp (keys s.pool) (opKey op) → Allow home s u op n → m ≤ n

theorem need_le {w : ℕ} {α : Type} {cmd : M w α} {rs out : Rows w} {a : α} {i n : ℕ}
    (actual : cmd.exec rs=some ⟨a,out,i⟩) (bounded : Runs cmd rs a out n) : i ≤ n := by
  obtain ⟨j,hj,h⟩ := bounded
  rw [actual] at h; cases h; exact hj

theorem one {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (ω : Omega w) (s : State K w)
    (h : Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s) (op : Op w)
    (capacity : mass s.pool+(match op with | .insert k v => itemLength k v | _ => 0) ≤ T) :
    ∃ u : State K w, ∃ n ≤ 2^K, Good (fieldRadix N) code base (homeAt K ω) (tagAt N ω) u ∧
      u.pool=stepPool s.pool op ∧ logical u=answerChange (logical s) op ∧
      runExact code N K base op ω (snap (N:=N) s)=some ⟨(reply (logical s) op,u.levels),rows (fieldRadix N) u.fields (homeAt K ω (opKey op)),n⟩ ∧
      Change (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s op u ∧ Fits (homeAt K ω) (tagAt N ω) s u op n := by
  let Q := fieldRadix N
  let home := homeAt K ω
  let fp := tagAt N ω
  have qr (k : Key w) (del : Bool) (volume : mass s.pool ≤ T) :
      ∃ u : State K w, ∃ n ≤ 2^K, Good Q code base home fp u ∧ u.pool=s.pool ∧
        logical u=(if del then Function.update (logical s) k none else logical s) ∧
        runExact code N K base (RunQuery.queryOp k del) ω (snap (N:=N) s)=
          some ⟨(logical s k,u.levels),rows Q u.fields (home k),n⟩ ∧
        Change Q code base home fp s (RunQuery.queryOp k del) u ∧ Fits home fp s u (RunQuery.queryOp k del) n := by
    obtain ⟨f,vs,⟨n,lim,run⟩,ok,eq,mv,cost⟩ := QueryCharges.checked setup code good base home fp s h volume k del
    refine ⟨edit s f vs,n,lim,ok,rfl,eq,?_,.read k del mv,by
      intro price clean amt
      have hc : Clean fp (keys s.pool) k := by cases del <;> exact clean
      have ha : ReadBudget home s k del vs price := by cases del <;> exact amt
      exact need_le run (cost price hc ha)⟩
    cases del <;> exact run
  cases op with
  | query k => exact qr k false (by simpa using capacity)
  | delete k => exact qr k true (by simpa using capacity)
  | insert k v =>
    obtain ⟨u,ok,pool,eq,⟨n,lim,run⟩,mv,cost⟩ := StoreCharges.checked setup code base density home fp s h k v capacity (tag_fits N ω k)
    exact ⟨u,n,lim,ok,pool,eq,run,.store _ _ mv,fun price hc ha => need_le run (cost price hc ha)⟩

def Edge {N K T w : ℕ} (code : Codebook w) (base : ℕ→ℕ) (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length)
    (s u : State K w) : Prop :=
  if i∈ordinaryIndices T σ then Change (fieldRadix N) code base (homeAt K ω) (tagAt N ω) s σ[i] u ∧
    Fits (homeAt K ω) (tagAt N ω) s u σ[i] (spanExact (G:=2^K) code N K T base σ i ω) else u=LayoutState.initial K w

theorem walk {N K T w : ℕ} (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code) (base : ℕ→ℕ)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8) (ω : Omega w) (σ : List (Op w)) :
    ∃ S : ℕ→State K w,S 0=LayoutState.initial K w ∧ (∀ i ≤ σ.length,At (N:=N) (T:=T) code base σ ω i (S i)) ∧
      ∀ i : Fin σ.length,ChargedTrace.Edge (N:=N) (T:=T) code base σ ω i (S i) (S (i.val+1)) := by
  let init := LayoutState.initial K w
  have start := initial_ok setup code base ω
  have startAt : At (N:=N) (T:=T) code base σ ω 0 init :=
    ⟨start.1,by rw [start.2.2.1]; exact Nat.zero_le _,start.2.1.symm,start.2.2.2,from_empty ..⟩
  have hprefix (n : ℕ) (hn : n ≤ σ.length) :
      ∃ S : ℕ→State K w,S 0=init ∧ (∀ i ≤ n,At (N:=N) (T:=T) code base σ ω i (S i)) ∧
        ∀ i : Fin σ.length,i.val < n → ChargedTrace.Edge (N:=N) (T:=T) code base σ ω i (S i) (S (i.val+1)) := by
    induction n with
    | zero => exact ⟨fun _ => init,rfl,by intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; exact startAt,by simp⟩
    | succ n ih =>
      have lt : n < σ.length := by omega
      obtain ⟨S,startS,okS,steps⟩ := ih lt.le
      let i : Fin σ.length := ⟨n,lt⟩
      let s := S n
      have before := okS n le_rfl
      have step : ∃ u : State K w,At (N:=N) (T:=T) code base σ ω (n+1) u ∧ ChargedTrace.Edge (N:=N) (T:=T) code base σ ω i s u := by
        by_cases same : rebuildEpoch T σ n=rebuildEpoch T σ (n+1)
        · have ord : i∈ordinaryIndices T σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩
          have remain := available σ n lt same
          have room := Nat.mod_lt (rebuildPrefix σ (n+1)) setup.threshold
          have charge := BufferTraceCorrect.charge σ[n]
          have volume := before.volume
          obtain ⟨u,m,le,good',pool,values,run,ch,price⟩ := ChargedTrace.one setup code good base density ω (S n) before.good σ[n] (by
            apply (Nat.add_le_add volume _).trans (remain ▸ room.le)
            cases σ[n] <;> simp [Op.rebuildWords])
          refine ⟨u,⟨good',?_,?_,?_,?_⟩,by
            unfold ChargedTrace.Edge; rw [if_pos ord]; refine ⟨ch,?_⟩
            have span : spanExact (G:=2^K) code N K T base σ i ω=m := by
              unfold spanExact; change ((runExact code N K base σ[n] ω _).map Result.need).getD _=_
              rw [before.image,run]; rfl
            rw [span]; exact price⟩
          · rw [pool]; have d := mass_step (S n).pool σ[n]; omega
          · simp only [beforeExact,List.getElem?_eq_getElem lt,if_pos same,before.image,run]
            change (imageFrom (homeAt K ω (opKey σ[n])) (rows (fieldRadix N) u.fields _),_) = snap u
            rw [from_rows,List.take_of_length_le (serialization setup good').1]; rfl
          · rw [values,before.values]; simp only [stateAt,List.getElem?_eq_getElem lt,if_pos same]; cases σ[n] <;> rfl
          · rw [(planned ch).1,before.catalog]; simp only [plans,List.getElem?_eq_getElem lt,if_pos same]
        · have no : i∉ordinaryIndices T σ := fun hi => same (Finset.mem_filter.mp hi).2
          refine ⟨init,⟨start.1,by rw [start.2.2.1]; exact Nat.zero_le _,?_,?_,?_⟩,by simp [ChargedTrace.Edge,no,init]⟩
          · simpa only [beforeExact,List.getElem?_eq_getElem lt,if_neg same] using start.2.1.symm
          · simpa only [stateAt,List.getElem?_eq_getElem lt,if_neg same,fresh] using start.2.2.2
          · simpa only [plans,List.getElem?_eq_getElem lt,if_neg same] using from_empty K w
      obtain ⟨u,ok,edge⟩ := step
      let S' := Function.update S (n+1) u
      refine ⟨S',by simpa [S'] using startS,?_,?_⟩
      · intro j hj; by_cases eq : j=n+1
        · subst j; simpa [S'] using ok
        · simpa only [S',Function.update_of_ne eq] using okS j (by omega)
      · intro j hj; by_cases eq : j.val=n
        · have same : j=i := Fin.ext eq; subst j
          simpa only [S',i,Function.update_self,Function.update_of_ne (show n≠n+1 by omega)] using edge
        · simpa only [S',Function.update_of_ne (show j.val≠n+1 by omega),Function.update_of_ne (show j.val+1≠n+1 by omega)] using steps j (by omega)
  obtain ⟨S,initS,all,edges⟩ := hprefix σ.length le_rfl
  exact ⟨S,initS,all,fun i => edges i i.isLt⟩

end CatalanHashing.Dynamic.ChargedTrace
end

section
namespace CatalanHashing.Dynamic.EpochInterval
open LoggedTrace AllocationHistory LayoutState LayoutMaintenance LayoutBounds BufferTraceCorrect WindowRouting CopyPool
open scoped Classical

structure Block {w : ℕ} (T : ℕ) (σ : List (Op w)) (e a z : ℕ) : Prop where
  bounds : a < z ∧ z ≤ σ.length
  index : ∀ i : Fin σ.length,i∈windowIndices T σ e ↔ a ≤ i.val ∧ i.val < z
  preceding : ∀ j,j+1=a → ∀ hj : j < σ.length,(⟨j,hj⟩ : Fin σ.length)∉ordinaryIndices T σ

theorem exists_block {w T e : ℕ} (σ : List (Op w)) (yes : (windowIndices T σ e).Nonempty) :
    ∃ a z,Block T σ e a z := by
  classical
  let I := windowIndices T σ e
  let a := I.min' yes
  let b := I.max' yes
  let E := rebuildEpoch T σ
  have mono : Monotone E := monotone_nat_of_le_succ fun j => Nat.div_le_div_right (by
    simp only [rebuildPrefix,Finset.sum_range_succ]; omega)
  have atIndex (i : Fin σ.length) : i∈I ↔ E i.val=e ∧ E (i.val+1)=e := by
    simp only [I,windowIndices,ordinaryIndices,Finset.mem_filter,Finset.mem_univ,true_and,E]
    constructor <;> rintro ⟨h,g⟩ <;> exact ⟨by omega,by omega⟩
  have left : a∈I := I.min'_mem yes
  have right : b∈I := I.max'_mem yes
  have order : a.val ≤ b.val := I.min'_le b right
  have lo := (atIndex a).1 left
  have hi := (atIndex b).1 right
  refine ⟨a.val,b.val+1,⟨⟨by omega,b.isLt⟩,?_,?_⟩⟩
  · intro i; constructor
    · intro inc; exact ⟨I.min'_le i inc,Nat.lt_succ_of_le (I.le_max' i inc)⟩
    · rintro ⟨ai,ib⟩; apply (atIndex _).2
      have m1 := mono ai; have m2 := mono (show i.val+1 ≤ b.val+1 by omega)
      have m3 : E i.val ≤ E (i.val+1) := mono (Nat.le_succ i.val)
      exact ⟨le_antisymm (m3.trans (m2.trans_eq hi.2)) (lo.1 ▸ m1),le_antisymm (m2.trans_eq hi.2) ((lo.1 ▸ m1).trans m3)⟩
  · intro j eq hj ord
    let i : Fin σ.length := ⟨j,hj⟩
    have same : E j=E (j+1) := (Finset.mem_filter.mp ord).2
    have inc : i∈I := (atIndex i).2 ⟨same.trans (eq ▸ lo.1),eq ▸ lo.1⟩
    have le : a.val ≤ j := I.min'_le i inc
    omega

theorem block_sum {w T e a z : ℕ} {σ : List (Op w)} (block : Block T σ e a z)
    {α : Type*} [AddCommMonoid α] (f : ℕ→α) :
    ∑ i∈windowIndices T σ e,f i.val=∑ j∈Finset.Ico a z,f j := by
  classical
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi; exact Finset.mem_Ico.mpr ((block.index i).1 hi)
  · intro i hi j hj eq; exact Fin.ext eq
  · intro j hj; obtain ⟨l,r⟩ := Finset.mem_Ico.mp hj
    exact ⟨⟨j,r.trans_le block.bounds.2⟩,(block.index _).2 ⟨l,r⟩,rfl⟩
  · simp

theorem telescope {w T e a z : ℕ} {σ : List (Op w)} (block : Block T σ e a z) (p : ℕ→ℕ) :
    (∑ i∈windowIndices T σ e,p (i.val+1))+p a=(∑ i∈windowIndices T σ e,p i.val)+p z := by
  rw [block_sum block (fun j => p (j+1)),block_sum block p]
  have gen (b : ℕ) (h : a ≤ b) : (∑ j∈Finset.Ico a b,p (j+1))+p a=(∑ j∈Finset.Ico a b,p j)+p b := by
    induction b,h using Nat.le_induction with
    | base => simp
    | succ b ge ih => rw [Finset.sum_Ico_succ_top ge,Finset.sum_Ico_succ_top ge]; omega
  exact gen z block.bounds.1.le

theorem telescope_le {w T e a z : ℕ} {σ : List (Op w)} (block : Block T σ e a z) (p f : ℕ→ℕ)
    (bounded : ∀ i∈windowIndices T σ e,p i.val+f i.val ≤ p (i.val+1)) :
    (∑ i∈windowIndices T σ e,f i.val) ≤ p z := by
  have le := Finset.sum_le_sum bounded
  rw [Finset.sum_add_distrib] at le
  have eq := telescope block p; omega

theorem grow_to {w K T e a z : ℕ} {σ : List (Op w)} {base : ℕ→ℕ} (block : Block T σ e a z)
    (each : ∀ i∈windowIndices T σ e,Extends K (plans K T base σ i.val) (plans K T base σ (i.val+1)))
    (j : ℕ) (lo : a ≤ j) (hi : j ≤ z) : Extends K (plans K T base σ j) (plans K T base σ z) := by
  have gen (b : ℕ) (jb : j ≤ b) (bz : b ≤ z) : Extends K (plans K T base σ j) (plans K T base σ b) := by
    induction b,jb using Nat.le_induction with
    | base => exact AllocationHistory.refl .. 
    | succ b jb ih =>
      let i : Fin σ.length := ⟨b,(by omega : b < z).trans_le block.bounds.2⟩
      exact compose (ih (by omega)) (each i ((block.index i).2 ⟨lo.trans jb,by exact Nat.lt_of_succ_le bz⟩))
  exact gen z hi le_rfl

theorem start {w K T e a z : ℕ} {σ : List (Op w)} {base : ℕ→ℕ} (block : Block T σ e a z) :
    plans K T base σ a=AllocationHistory.empty w := by
  cases a with
  | zero => rfl
  | succ j =>
    have lt : j < σ.length := (Nat.lt_succ_self j).trans_le (block.bounds.1.le.trans block.bounds.2)
    have no := block.preceding j rfl lt
    have diff : rebuildEpoch T σ j≠rebuildEpoch T σ (j+1) := fun eq => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    simp only [plans,List.getElem?_eq_getElem lt,if_neg diff]

end CatalanHashing.Dynamic.EpochInterval
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.WindowPricing
open WindowBudget WindowEnvelopes LoggedTrace ChargedTrace AllocationHistory LayoutState LayoutMaintenance LayoutBounds
open BufferTraceCorrect CopyPool BufferAction HistoricalScans OperationBounds BackupScanBounds BufferWords BufferImage WindowCharges

def onInsert {w : ℕ} (f : Name w→ℕ) : Op w→ℕ
  | .insert k v => f (k,cls k v)
  | _ => 0

def lastPay {w : ℕ} (f : Name w→ℕ) (latest : Key w→Option ℕ) : Op w→ℕ
  | .insert k _ => ((latest k).map (fun c => f (k,c))).getD 0
  | _ => 0

def onRead {w : ℕ} (r b : Name w→ℕ) (v : Key w→Answer w) : Op w→ℕ
  | .query k => ((v k).map (fun u => r (k,cls k u))).getD 0
  | .delete k => ((v k).map (fun u => r (k,cls k u)+b (k,cls k u))).getD 0
  | _ => 0

def jumps {K w : ℕ} (s u : State K w) (x : Name w) : ℕ :=
  if x∈s.pool ∧ (s.ver x).finish+dim x.2 ≤ (u.ver x).finish then 1 else 0

def fee {w : ℕ} (d : Data w) (ω : Omega w) (ans : Key w→Answer w) (op : Op w) :=
  d.dir (opKey op) ω+d.bad (opKey op) ω+1+
  onInsert (fun x => d.R x ω+d.B x ω) op+onRead (fun x => d.R x ω) (fun x => d.B x ω) ans op

theorem stored {w K Q : ℕ} {base : ℕ→ℕ} {home : Key w→Fin (2^K)} {fp : Key w→ℕ} {code : Codebook w}
    {s u : State K w} {k : Key w} {v : Value w} (ch : Change Q code base home fp s (.insert k v) u) :
    WriteMove.Move Q code base home fp s k v u := by
  generalize he : (Op.insert k v)=op at ch
  cases ch with
  | read j del mv => cases del <;> contradiction
  | store j val mv => cases he; exact mv

theorem physical_limit {w K N : ℕ} {Q : ℕ} {base : ℕ→ℕ} {C : ℝ≥0} {V : Plan w} {d : Data w}
    (env : Spec C N K base V d) {code : Codebook w} (ω : Omega w) {s u : State K w} {op : Op w} {m : ℕ}
    (h : Good Q code base (homeAt K ω) (tagAt N ω) s) (h' : Good Q code base (homeAt K ω) (tagAt N ω) u)
    (past : Extends K (project s) V) (after : Extends K (project u) V)
    (ch : Change Q code base (homeAt K ω) (tagAt N ω) s op u)
    (cost : Fits (homeAt K ω) (tagAt N ω) s u op m) (cap : m ≤ 2^K)
    (clear : Clean (tagAt N ω) (keys V.pool) (opKey op) ∨ 2^K ≤ d.bad (opKey op) ω) :
    m+1 ≤ fee d ω (logical s) op+lastPay (fun x => d.B x ω) (project s).latest op+
      ∑ x∈V.pool,jumps s u x*d.B x ω := by
  classical
  let k := opKey op
  let r (x : Name w) := d.R x ω
  let b (x : Name w) := d.B x ω
  let F := ∑ x∈V.pool,jumps s u x*b x
  let n := d.dir k ω+onInsert (fun x => r x+b x) op+onRead r b (logical s) op+lastPay b (project s).latest op+F
  obtain clean|fail := clear
  · have clean' : Clean (tagAt N ω) (keys s.pool) k := fun y hy => clean y (Finset.image_subset_image past.1 hy)
    suffices allow : Allow (homeAt K ω) s u op n by
      have pay := cost n clean' allow; dsimp only [n,k,F,r,b,fee] at pay ⊢; omega
    have directory := env.directory k ω s Q code base _ h past.1
    have oldBound (x : Name w) (inc : x∈s.pool) := env.primary x ω s Q code base _ h past.1 inc
    have newBound (x : Name w) (inc : x∈u.pool) := env.primary x ω u Q code base _ h' after.1 inc
    have inner (x : Name w) := HistoricalScans.normal h past (env.backup x ω)
    have adds (x : Name w) (inc : x∈s.pool) (raised : (s.ver x).finish+dim x.2 ≤ (u.ver x).finish) : b x ≤ F := by
      have one := Finset.single_le_sum (f:=fun y => jumps s u y*b y) (s:=V.pool) (fun _ _ => Nat.zero_le _) (past.1 inc)
      change jumps s u x*b x ≤ F at one
      rw [show jumps s u x=1 by simp [jumps,inc,raised],one_mul] at one; exact one
    cases op with
    | insert key v =>
      let c := cls key v
      let x := (key,c)
      have stable := (planned ch).2
      have mv := stored ch
      have hasNew : x∈u.pool := by cases mv; exact Finset.mem_insert_self ..
      have bn : b x ≤ n := by dsimp only [n,onInsert,k,x,c,WindowCharges.opKey]; omega
      have limit {ls : List BackupLevels.Level} {a p : ℕ} (l : Limit (homeAt K ω) s ls key a p) (le : p ≤ n) :
          Limit (homeAt K ω) s ls key a n := fun lev hl eq => (l lev hl eq).trans le
      refine ⟨directory.trans (by dsimp only [n]; omega),(newBound x hasNew).trans (by dsimp only [n,onInsert,x,c,r,b]; omega),
        limit (inner x) bn,?_,?_⟩
      · apply limit _ bn
        cases mv with
        | commit di en hd le ls lev j sel slot free =>
          exact HistoricalScans.selecting sel _ after rfl stable.1 stable.2.1 (env.backup x ω)
      · intro a rem; apply limit (inner (key,a))
        have same : (project s).latest key=some a := rem
        simp only [n,lastPay,same,Option.map_some,Option.getD_some]; dsimp only [b]; omega
    | query key =>
      change ReadBudget (homeAt K ω) s key false u.ver n
      refine ⟨directory.trans (by dsimp only [n]; omega),?_⟩
      intro p rec own ent live
      have ⟨inc,_,_,ex⟩ := h.current p key own rec ent
      let x := (key,rec.cls)
      have size : cls key (s.value x)=rec.cls := by simpa [cls,LayoutState.item,BackupContents.Item.words,itemLength,x] using h.sizes x inc
      have val : logical s key=some (s.value x) := by
        simp [logical,(h.directory.placed.support key).2 ⟨p,own⟩,same_slot h own,ent,live,x]
      have charge : r x ≤ n := by dsimp only [n,onRead]; rw [val]; simp only [Option.map_some,Option.getD_some,size]; dsimp only [x]; omega
      refine ⟨ex ▸ (oldBound x inc).trans charge,(newBound x ((planned ch).2.1 inc)).trans charge,?_⟩
      rintro (contra|raised)
      · contradiction
      · intro l hl eq
        exact ((inner x) l hl eq).trans ((adds x inc raised).trans (by dsimp only [n]; omega))
    | delete key =>
      change ReadBudget (homeAt K ω) s key true u.ver n
      refine ⟨directory.trans (by dsimp only [n]; omega),?_⟩
      intro p rec own ent live
      have ⟨inc,_,_,ex⟩ := h.current p key own rec ent
      let x := (key,rec.cls)
      have size : cls key (s.value x)=rec.cls := by simpa [cls,LayoutState.item,BackupContents.Item.words,itemLength,x] using h.sizes x inc
      have val : logical s key=some (s.value x) := by
        simp [logical,(h.directory.placed.support key).2 ⟨p,own⟩,same_slot h own,ent,live,x]
      have charge : r x+b x ≤ n := by dsimp only [n,onRead]; rw [val]; simp only [Option.map_some,Option.getD_some,size]; dsimp only [x]; omega
      refine ⟨ex ▸ (oldBound x inc).trans ((Nat.le_add_right _ _).trans charge),(newBound x ((planned ch).2.1 inc)).trans ((Nat.le_add_right _ _).trans charge),?_⟩
      exact fun _ l hl eq => ((inner x) l hl eq).trans (by dsimp only [r,b] at charge; omega)
  · unfold fee; omega

end CatalanHashing.Dynamic.WindowPricing
end

section
namespace CatalanHashing.Dynamic.WindowLedgers
open WindowPricing WindowBudget EpochInterval AllocationHistory LoggedTrace CopyPool WindowCharges
open LayoutState LayoutMaintenance LayoutBounds BufferAction
open scoped Classical

def credit {w : ℕ} (U : Finset (Key w)) (P : Plan w) (f : Name w→ℕ) :=
  ∑ y∈U,((P.latest y).map (fun c => f (y,c))).getD 0

theorem latest_enter {w : ℕ} (K : ℕ) (base : ℕ→ℕ) (P : Plan w) (k : Key w) (v : Value w) :
    (enter K base P k v).latest=Function.update P.latest k (some (cls k v)) := by
  unfold enter; dsimp only; split
  · rfl
  · split <;> rfl

theorem switch_credit {w : ℕ} (K : ℕ) (base : ℕ→ℕ) (U : Finset (Key w)) (P : Plan w) (f : Name w→ℕ)
    (op : Op w) (inc : opKey op∈U) :
    lastPay f P.latest op+credit U (update K base P op) f=onInsert f op+credit U P f := by
  cases op with
  | query | delete => rfl
  | insert k v =>
    change k∈U at inc
    let c := cls k v
    let old (y : Key w) := ((P.latest y).map (fun a => f (y,a))).getD 0
    let post (y : Key w) := (((enter K base P k v).latest y).map (fun a => f (y,a))).getD 0
    have same : (∑ y∈U.erase k,post y)=∑ y∈U.erase k,old y := by
      apply Finset.sum_congr rfl; intro y hy
      simp only [post,old,latest_enter,Function.update_of_ne (Finset.mem_erase.mp hy).1]
    have new : post k=f (k,c) := by simp [post,latest_enter,c]
    change old k+(∑ y∈U,post y)=f (k,c)+(∑ y∈U,old y)
    rw [←Finset.sum_erase_add _ post inc,←Finset.sum_erase_add _ old inc,same,new]; omega

theorem pool_increase {w : ℕ} (K : ℕ) (base : ℕ→ℕ) (P : Plan w) (f : Name w→ℕ) (op : Op w) :
    (∑ x∈(update K base P op).pool,f x) ≤ (∑ x∈P.pool,f x)+onInsert f op := by
  cases op with
  | query | delete => simp [update,onInsert]
  | insert k v =>
    let x := (k,cls k v)
    simp only [update,enter,onInsert]
    split
    · simp only; omega
    · rename_i fresh
      split
      · simp only; omega
      · simp only [Finset.sum_insert fresh]; exact (Nat.add_comm ..).le

theorem accounts {K T w e a z : ℕ} {base : ℕ→ℕ} {σ : List (Op w)} (block : Block T σ e a z) (f : Name w→ℕ) :
    let P := plans K T base σ
    let I := windowIndices T σ e
    (∑ i∈I,lastPay f (P i.val).latest σ[i]) ≤ ∑ i∈I,onInsert f σ[i] ∧
    (∑ x∈(P z).pool,f x) ≤ ∑ i∈I,onInsert f σ[i] := by
  classical
  let P := plans K T base σ
  let I := windowIndices T σ e
  let U := (σ.map opKey).toFinset
  have step (i : Fin σ.length) (inc : i∈I) : P (i.val+1)=update K base (P i.val) σ[i] := by
    have ord := (Finset.mem_filter.mp inc).1
    have eq := (Finset.mem_filter.mp ord).2
    simp only [P,plans,List.getElem?_eq_getElem i.isLt,if_pos eq]; rfl
  have beginP : P a=AllocationHistory.empty w := EpochInterval.start block
  let H (j : ℕ) := credit U (P j) f
  let L (j : ℕ) := ∑ x∈(P j).pool,f x
  have h0 : H a=0 := by simp [H,credit,beginP,AllocationHistory.empty]
  have l0 : L a=0 := by simp [L,beginP,AllocationHistory.empty]
  have single (i : Fin σ.length) (inc : i∈I) :
      lastPay f (P i.val).latest σ[i]+H (i.val+1)=onInsert f σ[i]+H i.val := by
    dsimp only [H]; rw [step i inc]
    exact switch_credit K base U _ f _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩))
  have growth (i : Fin σ.length) (inc : i∈I) : L (i.val+1) ≤ L i.val+onInsert f σ[i] := by
    dsimp only [L]; rw [step i inc]; exact pool_increase .. 
  have s := Finset.sum_congr rfl single
  have g := Finset.sum_le_sum growth
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at s
  rw [Finset.sum_add_distrib] at g
  have h := telescope block H; have l := telescope block L
  change (∑ i∈I,H (i.val+1))+H a=(∑ i∈I,H i.val)+H z at h
  change (∑ i∈I,L (i.val+1))+L a=(∑ i∈I,L i.val)+L z at l
  change (∑ i∈I,lastPay f (P i.val).latest σ[i]) ≤ (∑ i∈I,onInsert f σ[i]) ∧ L z ≤ (∑ i∈I,onInsert f σ[i])
  constructor
  · apply Nat.le_of_add_le_add_right (b:=∑ i∈I,H i.val)
    calc _ ≤ (∑ i∈I,lastPay f (P i.val).latest σ[i])+(∑ i∈I,H (i.val+1)) := Nat.add_le_add_left (by omega) _
         _ = _ := s
  · omega

theorem jumps_paid {w K T e a z : ℕ} {σ : List (Op w)} (block : Block T σ e a z)
    (S : ℕ→State K w) (x : Name w) (r : ℕ)
    (mono : ∀ i∈windowIndices T σ e,x∈(S i.val).pool → x∈(S (i.val+1)).pool ∧ ((S i.val).ver x).finish ≤ ((S (i.val+1)).ver x).finish)
    (bound : x∈(S z).pool → ((S z).ver x).finish ≤ r) :
    (∑ i∈windowIndices T σ e,jumps (S i.val) (S (i.val+1)) x) ≤ r/dim x.2 := by
  let p (i : ℕ) := if x∈(S i).pool then ((S i).ver x).finish else 0
  apply (Nat.le_div_iff_mul_le (by unfold dim; positivity)).mpr
  rw [Finset.sum_mul]
  apply (telescope_le block p (fun i => jumps (S i) (S (i+1)) x*dim x.2) _).trans
  · dsimp only [p]; split
    next yes => exact bound yes
    next => exact Nat.zero_le _
  · intro i inc; by_cases old : x∈(S i.val).pool
    · have ⟨new,le⟩ := mono i inc old
      by_cases jump : ((S i.val).ver x).finish+dim x.2 ≤ ((S (i.val+1)).ver x).finish
      · simpa [p,jumps,old,new,jump] using jump
      · simpa [p,jumps,old,new,jump] using le
    · simp [p,jumps,old]

end CatalanHashing.Dynamic.WindowLedgers
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.WindowMeans
open WindowPricing WindowBudget WindowEnvelopes WindowCharges CopyPool AllocationHistory BufferAction

def bill {w : ℕ} (d : Data w) (ans : Key w→Answer w) (op : Op w) (ω : Omega w) :=
  fee d ω ans op+onInsert (fun x => d.B x ω) op+onInsert (fun x => d.R x ω/dim x.2*d.B x ω) op

def Mean {w : ℕ} (C : ℝ≥0) (m : ℕ) (f : Omega w→ℕ) :=
  Measurable f ∧ (∫⁻ ω,(f ω:ℝ≥0∞) ∂omegaMeasure w) ≤ C*m

theorem add {w : ℕ} {C : ℝ≥0} {m n : ℕ} {f g : Omega w→ℕ} (h : Mean C m f) (j : Mean C n g) :
    Mean C (m+n) (fun ω => f ω+g ω) := by
  refine ⟨h.1.add j.1,?_⟩
  simp only [Nat.cast_add]
  have meas : Measurable (fun ω => (f ω:ℝ≥0∞)) := (measurable_of_countable (fun t : ℕ => (t:ℝ≥0∞))).comp h.1
  rw [lintegral_add_left meas,mul_add]
  exact add_le_add h.2 j.2

theorem widen {w : ℕ} {C : ℝ≥0} {m n : ℕ} {f : Omega w→ℕ} (h : Mean C m f) (le : m ≤ n) : Mean C n f :=
  ⟨h.1,h.2.trans (by gcongr)⟩

theorem per_op {w K N : ℕ} {C : ℝ≥0} {base : ℕ→ℕ} {V : Plan w} {d : Data w} (one : 1 ≤ C)
    (env : Spec C N K base V d) (ans : Key w→Answer w) (op : Op w) :
    Mean C (4*(1+insWeight base op+readWeight base ans op)) (bill d ans op) := by
  haveI := HistoricalBackup.probability w
  have one' : (1:ℝ≥0∞) ≤ C := by exact_mod_cast one
  have fixed (k : Key w) : Mean C 3 (fun ω => d.dir k ω+d.bad k ω+1) := by
    apply add (m:=2) (n:=1)
    · apply add (m:=1) (n:=1)
      · exact ⟨env.mDir k,by simpa using env.dirMean k⟩
      · exact ⟨env.mBad k,by simpa using env.badMean k⟩
    · exact ⟨measurable_const,by simpa using one'⟩
  have r (x : Name w) : Mean C (dim x.2) (d.R x) := ⟨env.mR x,env.rMean x⟩
  have b (x : Name w) : Mean C (scale base x.2) (d.B x) := ⟨env.mB x,env.bMean x⟩
  have p (x : Name w) : Mean C (scale base x.2) (fun ω => d.R x ω/dim x.2*d.B x ω) :=
    ⟨((measurable_of_countable (fun i : ℕ => i/dim x.2)).comp (env.mR x)).mul (env.mB x),env.repay x⟩
  have le (c : ℕ) : dim c ≤ scale base c := Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(base c))
  cases op with
  | insert k v =>
    let x := (k,cls k v)
    have H := add (add (add (fixed k) (add (r x) (b x))) (b x)) (p x)
    apply widen (m:=3+(dim x.2+scale base x.2)+scale base x.2+scale base x.2)
    · unfold bill; simpa only [fee,opKey,onRead,onInsert,Nat.add_zero,x] using H
    · simp only [insWeight,readWeight,Nat.add_zero,x]; have := le (cls k v); omega
  | query k =>
    cases hit : ans k with
    | none =>
      apply widen (m:=3)
      · unfold bill; simpa [fee,opKey,onInsert,onRead,hit] using fixed k
      · simp [insWeight,readWeight,hit]
    | some v =>
      let x := (k,cls k v)
      apply widen (m:=3+dim x.2)
      · unfold bill; simpa [fee,opKey,onInsert,onRead,hit,x] using add (fixed k) (r x)
      · simp [insWeight,readWeight,hit,x]; omega
  | delete k =>
    cases hit : ans k with
    | none =>
      apply widen (m:=3)
      · unfold bill; simpa [fee,opKey,onInsert,onRead,hit] using fixed k
      · simp [insWeight,readWeight,hit]
    | some v =>
      let x := (k,cls k v)
      apply widen (m:=3+(dim x.2+scale base x.2))
      · unfold bill; simpa [fee,opKey,onInsert,onRead,hit,x] using add (fixed k) (add (r x) (b x))
      · simp [insWeight,readWeight,hit,x]; have := le (cls k v); omega

end CatalanHashing.Dynamic.WindowMeans
end

section
open MeasureTheory
open scoped NNReal ENNReal Classical
namespace CatalanHashing.Dynamic.WindowAmortization
open WindowPricing WindowMeans WindowLedgers WindowBudget WindowEnvelopes LoggedTrace ChargedTrace AllocationHistory
open LayoutState LayoutMaintenance LayoutBounds BufferTraceCorrect CopyPool BufferAction BufferPass LowLoadTrace
open HistoricalScans OperationBounds BackupScanBounds BufferWords BufferImage WindowCharges EpochInterval ExactLookup

theorem cap {G w : ℕ} [NeZero G] (code : Codebook w) (N K T : ℕ) (base : ℕ→ℕ) (σ : List (Op w)) (i : Fin σ.length) (ω : Omega w) :
    spanExact (G:=G) code N K T base σ i ω ≤ G := by
  unfold spanExact
  cases out : runExact code N K base σ[i] ω (beforeExact (G:=G) code N K T base ω σ i) with
  | none => simp
  | some r =>
    have b := (BufferPass.bounded _ _ r out).1
    simpa only [ThreeLaneBuffer.scan,List.length_map,List.length_range,Option.map_some,Option.getD_some] using b

theorem pointwise {w K N T e a z : ℕ} {base : ℕ→ℕ} {σ : List (Op w)}
    (block : Block T σ e a z) (setup : Setup N K T w) (code : Codebook w) (good : GoodCode code)
    (density : ∀ I : Finset ℕ,∑ i∈I,(1:ℝ)/2^(base i) ≤ 1/8)
    {C : ℝ≥0} {d : Data w} (env : Spec C N K base (plans K T base σ z) d) :
    ∀ᵐ ω ∂omegaMeasure w,(∑ i∈windowIndices T σ e,(spanExact (G:=2^K) code N K T base σ i ω+1)) ≤
      ∑ i∈windowIndices T σ e,bill d (WindowRouting.stateAt T σ i.val).inserted σ[i] ω := by
  classical
  let P := plans K T base σ
  let V := P z
  let I := windowIndices T σ e
  let Q := fieldRadix N
  have safe : ∀ᵐ ω ∂omegaMeasure w,∀ k,Clean (tagAt N ω) (keys V.pool) k ∨ 2^K ≤ d.bad k ω :=
    ae_all_iff.mpr env.collision
  filter_upwards [safe] with ω safe
  obtain ⟨S,start,ok,steps⟩ := ChargedTrace.walk setup code good base density ω σ
  let H := homeAt K ω
  let F := tagAt N ω
  let B (x : Name w) := d.B x ω
  let R (x : Name w) := d.R x ω
  let repay (x : Name w) := R x/dim x.2*B x
  let A (j : ℕ) := (WindowRouting.stateAt T σ j).inserted
  let m (i : Fin σ.length) := spanExact (G:=2^K) code N K T base σ i ω
  have hcat (j : ℕ) (hj : j ≤ σ.length) : project (S j)=P j := (ok j hj).catalog
  have edge (i : Fin σ.length) (inc : i∈I) :
      Change Q code base H F (S i.val) σ[i] (S (i.val+1)) ∧ Fits H F (S i.val) (S (i.val+1)) σ[i] (m i) := by
    have ord := (Finset.mem_filter.mp inc).1
    simpa only [ChargedTrace.Edge,if_pos ord] using steps i
  have growth (i : Fin σ.length) (inc : i∈I) : Extends K (P i.val) (P (i.val+1)) := by
    rw [←hcat i.val i.isLt.le,←hcat (i.val+1) i.isLt]
    exact (planned (edge i inc).1).2
  have toEnd (j : ℕ) (lo : a ≤ j) (hi : j ≤ z) : Extends K (project (S j)) V := by
    rw [hcat j (hi.trans block.bounds.2)]
    exact grow_to block growth j lo hi
  have price (i : Fin σ.length) (inc : i∈I) :
      m i+1 ≤ fee d ω (A i.val) σ[i]+lastPay B (P i.val).latest σ[i]+
        ∑ x∈V.pool,jumps (S i.val) (S (i.val+1)) x*B x := by
    obtain ⟨lo,hi⟩ := (block.index i).1 inc
    have prev := ok i.val i.isLt.le
    have post := ok (i.val+1) i.isLt
    have lim := physical_limit env ω prev.good post.good (toEnd i.val lo hi.le) (toEnd (i.val+1) (by omega) hi)
      (edge i inc).1 (edge i inc).2 (cap ..) (safe _)
    rw [prev.values,prev.catalog] at lim
    exact lim
  have progress (x : Name w) : (∑ i∈I,jumps (S i.val) (S (i.val+1)) x) ≤ R x/dim x.2 := by
    apply jumps_paid block
    · intro i inc mem
      have mv := (edge i inc).1
      have prev := ok i.val i.isLt.le
      have post := ok (i.val+1) i.isLt
      exact ⟨(planned mv).2.1 mem,LoggedTrace.monotone setup good prev.good post.good
        (prev.volume.trans (Nat.mod_lt _ setup.threshold).le) mv x mem⟩
    · intro mem; exact env.primary x ω _ Q code base F (ok z block.bounds.2).good (toEnd z block.bounds.1.le le_rfl).1 mem
  have allJ : (∑ i∈I,∑ x∈V.pool,jumps (S i.val) (S (i.val+1)) x*B x) ≤ ∑ x∈V.pool,repay x := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro x mem
    rw [←Finset.sum_mul]; exact Nat.mul_le_mul_right _ (progress x)
  have old := (accounts (K:=K) (base:=base) block B).1
  have total := (accounts (K:=K) (base:=base) block repay).2
  change (∑ i∈I,lastPay B (P i.val).latest σ[i]) ≤ ∑ i∈I,onInsert B σ[i] at old
  change (∑ x∈V.pool,repay x) ≤ ∑ i∈I,onInsert repay σ[i] at total
  change (∑ i∈I,(m i+1)) ≤ ∑ i∈I,(fee d ω (A i.val) σ[i]+onInsert B σ[i]+onInsert repay σ[i])
  calc
    _ ≤ ∑ i∈I,(fee d ω (A i.val) σ[i]+lastPay B (P i.val).latest σ[i]+∑ x∈V.pool,jumps (S i.val) (S (i.val+1)) x*B x) := Finset.sum_le_sum price
    _ = (∑ i∈I,fee d ω (A i.val) σ[i])+(∑ i∈I,lastPay B (P i.val).latest σ[i])+
        (∑ i∈I,∑ x∈V.pool,jumps (S i.val) (S (i.val+1)) x*B x) := by simp only [Finset.sum_add_distrib]
    _ ≤ (∑ i∈I,fee d ω (A i.val) σ[i])+(∑ i∈I,onInsert B σ[i])+(∑ i∈I,onInsert repay σ[i]) :=
      Nat.add_le_add (Nat.add_le_add_left old _) (allJ.trans total)
    _ = _ := by simp only [Finset.sum_add_distrib]

end CatalanHashing.Dynamic.WindowAmortization
end

open CatalanHashing.Dynamic.BufferAction CatalanHashing.Dynamic.LowLoadTrace
open CatalanHashing.Dynamic MeasureTheory
open scoped NNReal ENNReal Classical

theorem solution :
    ∀ δ : ℝ, 0<δ → ∀ D : ℝ, 0<D → ∃ A : ℝ≥0,
      ∀ (N K T w : ℕ), 0<T → 64*T ≤ 2^K → 2^K ≤ N → N^64 ≤ 2^w →
      ∀ base : ℕ → ℕ, DepthBudget δ D base → ∀ code : Codebook w, GoodCode code →
      ∀ ε : ℝ, 0<ε → ε<1/2 → ∀ σ : List (Op w), Valid N ε σ →
      ∀ e : ℕ, let I := windowIndices T σ e
        64*(∑ i ∈ I, σ[i].rebuildWords) ≤ 2^K →
        (∫⁻ ω, ∑ i ∈ I, ((ExactLookup.spanExact (G:=2^K) code N K T base σ i ω + 1 : ℕ) : ℝ≥0∞)
          ∂(omegaMeasure w)) ≤ (A : ℝ≥0∞)*∑ i ∈ I, ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i]) := by
  intro δ hd D hD
  obtain ⟨C,one,build⟩ := WindowEnvelopes.exist_data
  let H : ℝ≥0 := ⟨3+2*D,by positivity⟩
  refine ⟨C*4*H,?_⟩
  intro N K T w threshold groups fits wide base depth code good ε he half σ hv e
  let I := windowIndices T σ e
  dsimp only
  intro ordinaryVolume
  by_cases has : I.Nonempty
  · obtain ⟨a,z,block⟩ := EpochInterval.exists_block σ has
    let V := LoggedTrace.plans K T base σ z
    let setup : LayoutBounds.Setup N K T w := ⟨threshold,groups,fits,wide⟩
    let ω0 : Omega w := fun _ => 0
    obtain ⟨S,_,all,_⟩ := ChargedTrace.walk setup code good base depth.1 ω0 σ
    have endState := all z block.bounds.2
    have vp : AllocationHistory.project (S z)=V := endState.catalog
    have vol : CopyPool.mass V.pool ≤ T := by
      rw [←vp]; exact endState.volume.trans (Nat.mod_lt _ threshold).le
    obtain ⟨d,env⟩ := build w N K T setup base V vol (by rw [←vp]; exact endState.good.shape) (by rw [←vp]; exact endState.good.counts)
    let An (i : Fin σ.length) := (WindowRouting.stateAt T σ i.val).inserted
    let W (i : Fin σ.length) := 1+WindowBudget.insWeight base σ[i]+WindowBudget.readWeight base (An i) σ[i]
    let F (i : Fin σ.length) := WindowMeans.bill d (An i) σ[i]
    let B (i : Fin σ.length) := ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i])
    have costs (i : Fin σ.length) : WindowMeans.Mean C (4*W i) (F i) := WindowMeans.per_op one env (An i) σ[i]
    have measurable (i : Fin σ.length) : Measurable (fun ω => (F i ω:ℝ≥0∞)) :=
      (measurable_of_countable (fun j : ℕ => (j:ℝ≥0∞))).comp (costs i).1
    have control (i : Fin σ.length) : (W i:ℝ≥0∞) ≤ (H:ℝ≥0∞)*B i := by
      have le := WindowBudget.bound (T:=T) he hd hD depth σ hv i
      change (W i:ℝ) ≤ (H:ℝ)*budget 1 δ (liveBefore σ i) σ[i] at le
      calc
        (W i:ℝ≥0∞) = ENNReal.ofReal (W i:ℝ) := (ENNReal.ofReal_natCast _).symm
        _ ≤ ENNReal.ofReal ((H:ℝ)*budget 1 δ (liveBefore σ i) σ[i]) := ENNReal.ofReal_le_ofReal le
        _ = ENNReal.ofReal (H:ℝ)*B i := ENNReal.ofReal_mul H.2
        _ = (H:ℝ≥0∞)*B i := congrArg (· * B i) ENNReal.ofReal_coe_nnreal
    have point := WindowAmortization.pointwise block setup code good depth.1 env
    calc
      _ ≤ ∫⁻ ω,∑ i∈I,(F i ω:ℝ≥0∞) ∂omegaMeasure w := by
        apply lintegral_mono_ae
        filter_upwards [point] with ω paid
        exact_mod_cast paid
      _ = ∑ i∈I,∫⁻ ω,(F i ω:ℝ≥0∞) ∂omegaMeasure w := lintegral_finsetSum I (fun i _ => measurable i)
      _ ≤ ∑ i∈I,(C*4*H:ℝ≥0)*B i := by
        apply Finset.sum_le_sum; intro i hi
        apply (costs i).2.trans
        calc (C:ℝ≥0∞)*((4*W i:ℕ):ℝ≥0∞) = ((C:ℝ≥0∞)*4)*(W i:ℝ≥0∞) := by push_cast; ring
             _ ≤ ((C:ℝ≥0∞)*4)*((H:ℝ≥0∞)*B i) := by gcongr; exact control i
             _ = (C*4*H:ℝ≥0)*B i := by push_cast; ring
      _ = _ := (Finset.mul_sum ..).symm
  · have none : I=∅ := Finset.not_nonempty_iff_eq_empty.mp has
    change (∫⁻ ω,∑ i∈I,((ExactLookup.spanExact (G:=2^K) code N K T base σ i ω+1:ℕ):ℝ≥0∞) ∂omegaMeasure w) ≤
      (C*4*H:ℝ≥0)*∑ i∈I,ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i])
    simp [none]
