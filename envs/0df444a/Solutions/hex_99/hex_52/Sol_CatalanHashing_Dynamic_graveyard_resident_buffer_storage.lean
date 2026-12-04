-- Prove2me | solution 1 for CatalanHashing.Dynamic.graveyard_resident_buffer_storage
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T15:16:23.522156+00:00
-- url     : https://prove2.me/submissions/91abeb73-6bdf-4f72-a837-91dadd480440

import Theorems.hex_b3.hex_1c.Thm_CatalanHashing_Dynamic_three_lane_low_load
import Theorems.hex_a0.hex_81.Thm_CatalanHashing_Dynamic_immutable_arch_reader
import Theorems.hex_07.hex_c0.Thm_CatalanHashing_Dynamic_resident_deletion_prefix
import Theorems.hex_11.hex_7f.Thm_CatalanHashing_Dynamic_resident_perfect_seed
import Theorems.hex_36.hex_91.Thm_CatalanHashing_Dynamic_descriptor_probe_comparison
import Definitions.hex_4d.hex_58.Def_CatalanHashing_Dynamic_StaticReader
import Definitions.hex_6a.hex_52.Def_CatalanHashing_Dynamic_ResidentOverlay
import Definitions.hex_f0.hex_93.Def_CatalanHashing_Dynamic_ThreeLaneBuffer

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

namespace CatalanHashing.Dynamic.SplitStore
open BufferedRows WindowKernels WindowRouting GroupedMemory ThreeLaneBuffer
open scoped Classical

def wrap (m : ℕ) [NeZero m] (i : ℕ) : Fin m := ⟨i%m,Nat.mod_lt _ (NeZero.pos _)⟩

def lane (i : Fin 3) : Fin 4 := ⟨i.val,by omega⟩

def narrow {w b : ℕ} (c : Cell w (b+6)) : Cell w b := (c.1,c.2.setWidth b)
def wide {w b : ℕ} (c : Cell w b) : Cell w (b+6) := (c.1,c.2.setWidth (b+6))

theorem narrow_wide {w b : ℕ} (c : Cell w b) : narrow (wide c) = c := by
  simp [wide,narrow,BitVec.setWidth_setWidth_of_le _ (by omega : b ≤ b+6)]

theorem static_width {w b : ℕ} (c : Cell w 6) :
    narrowStatic (widenStatic (b:=b) c) = c := by
  simp [narrowStatic,widenStatic,BitVec.setWidth_setWidth_of_le _ (by omega : 6 ≤ b+6)]

def pack {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (main : Memory (G*S) w 6)
    (aux : Image G w b) (del : Fin G → Cell w (b+6)) : Memory (slots G S) w (b+6) :=
  assemble (fun i => widenStatic (main (wrap _ i))) fun r l =>
    if h : l.val < 3 then wide (aux (wrap G r,⟨l.val,h⟩)) else del (wrap G r)

def addr {G S : ℕ} (hm : 0 < slots G S) (p : Address G) : Fin (slots G S) :=
  sideAddr G S hm p.1.val (lane p.2)

theorem main_read {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (main : Memory (G*S) w 6)
    (aux : Image G w b) (del : Fin G → Cell w (b+6)) (hm : 0 < slots G S) (hs : 0 < S) (i : ℕ) :
    pack main aux del (mainAddr G S hm i) = widenStatic (main (wrap _ i)) := by
  rw [pack,assemble_main _ _ _ hs]
  simp [wrap]

theorem aux_read {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (main : Memory (G*S) w 6)
    (aux : Image G w b) (del : Fin G → Cell w (b+6)) (hm : 0 < slots G S) (p : Address G) :
    pack main aux del (addr hm p) = wide (aux p) := by
  rw [pack,addr,assemble_side]
  simp [lane,wrap,Nat.mod_eq_of_lt p.1.isLt,p.2.isLt]

theorem fourth_read {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (main : Memory (G*S) w 6)
    (aux : Image G w b) (del : Fin G → Cell w (b+6)) (hm : 0 < slots G S) (i : ℕ) :
    pack main aux del (sideAddr G S hm i 3) = del (wrap G i) := by
  rw [pack,assemble_side]
  simp [wrap]

def label {G S : ℕ} (p : Fin (slots G S)) : Option (ℕ × Fin 4) :=
  assemble (fun _ => none) (fun r l => some (r,l)) p

private theorem label_aux {G S : ℕ} (hm : 0 < slots G S) (a : Address G) :
    label (addr hm a) = some (a.1.val,lane a.2) := by
  rw [label,addr,assemble_side,Nat.mod_eq_of_lt a.1.isLt]

theorem addr_inj {G S : ℕ} (hm : 0 < slots G S) : Function.Injective (@addr G S hm) := by
  intro a b h
  have eq := congrArg label h
  rw [label_aux,label_aux] at eq
  obtain ⟨row,col⟩ := Prod.mk.inj (Option.some.inj eq)
  exact Prod.ext (Fin.ext row) (Fin.ext (congrArg (fun l : Fin 4 => l.val) col))

private theorem side_inj {G S : ℕ} (hm : 0 < slots G S) (a b : Fin G) (l l' : Fin 4)
    (eq : sideAddr G S hm a.val l = sideAddr G S hm b.val l') : a=b ∧ l=l' := by
  have p := congrArg label eq
  simp only [label,assemble_side,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt,Option.some.injEq,Prod.mk.injEq] at p
  exact ⟨Fin.ext p.1,p.2⟩

private theorem address_cases {G S : ℕ} (hm : 0 < slots G S) (hs : 0 < S) (p : Fin (slots G S)) :
    (∃ i : Fin (G*S), p = mainAddr G S hm i.val) ∨
      ∃ r : Fin G, ∃ l : Fin 4, p = sideAddr G S hm r.val l := by
  let row := p.val/(S+4)
  let pos := p.val%(S+4)
  have hr : row < G := (Nat.div_lt_iff_lt_mul (by omega : 0<S+4)).mpr p.isLt
  have hp : pos < S+4 := Nat.mod_lt _ (by omega)
  have eq : p.val = row*(S+4)+pos := by simpa [row,pos,Nat.mul_comm] using (Nat.div_add_mod p.val (S+4)).symm
  by_cases isMain : pos < S
  · left
    have bound := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at bound
    refine ⟨⟨row*S+pos,by omega⟩,Fin.ext ?_⟩
    have div : (row*S+pos)/S = row := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt isMain,Nat.zero_add]
    have loc : mainPos S (row*S+pos) = p.val := by unfold mainPos; rw [div,eq]; ring
    change p.val = mainPos S (row*S+pos) % slots G S
    rw [loc,Nat.mod_eq_of_lt p.isLt]
  · right
    let l : Fin 4 := ⟨pos-S,by omega⟩
    refine ⟨⟨row,hr⟩,l,Fin.ext ?_⟩
    have loc : sidePos S row l = p.val := by unfold sidePos; rw [eq]; dsimp [l]; omega
    change p.val = sidePos S row l % slots G S
    rw [loc,Nat.mod_eq_of_lt p.isLt]

private theorem main_ne_side {G S : ℕ} (hm : 0 < slots G S) (hs : 0 < S) (i r : ℕ) (l : Fin 4) :
    mainAddr G S hm i ≠ sideAddr G S hm r l := by
  intro h
  have eq := congrArg label h
  simpa [label,assemble_main _ _ _ hs,assemble_side] using eq

theorem pack_update {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (main : Memory (G*S) w 6)
    (aux : Image G w b) (del : Fin G → Cell w (b+6)) (hm : 0 < slots G S) (hs : 0 < S)
    (a : Address G) (x : Cell w b) :
    Function.update (pack main aux del) (addr hm a) (wide x) =
      pack main (Function.update aux a x) del := by
  funext p
  rcases address_cases hm hs p with ⟨i,rfl⟩ | ⟨r,l,rfl⟩
  · have ne : mainAddr G S hm i.val ≠ addr hm a := main_ne_side hm hs _ _ _
    rw [Function.update_of_ne ne]; simp [main_read _ _ _ _ hs]
  · by_cases lt : l.val < 3
    · let q : Address G := (r,⟨l.val,lt⟩)
      change Function.update (pack main aux del) (addr hm a) (wide x) (addr hm q) =
        pack main (Function.update aux a x) del (addr hm q)
      by_cases eq : q = a
      · subst a
        simp [aux_read]
      · rw [Function.update_of_ne (fun e => eq (addr_inj hm e))]
        simp [aux_read,Function.update_of_ne eq]
    · have last : l = 3 := Fin.ext (by change l.val = 3; have := l.isLt; omega)
      subst l
      have ne : sideAddr G S hm r.val 3 ≠ addr hm a := by
        intro e
        have cl := (side_inj hm r a.1 _ _ e).2
        have := congrArg Fin.val cl
        change 3=a.2.val at this
        omega
      rw [Function.update_of_ne ne]
      simp [fourth_read]

/-- Embed a native operation in the first three physical side lanes. The
continuation receives the return value and bounded updated globals. -/
def embed {G S w b : ℕ} (hm : 0 < slots G S) (B : ℕ)
    (next : Answer w → GlobalState w → Access (slots G S) w (b+6)) :
    Program G w b → Access (slots G S) w (b+6)
  | .read p f => .read (addr hm p) (fun cell => embed hm B next (f (narrow cell)))
  | .write p c f => .write (addr hm p) (wide c) (embed hm B next f)
  | .sample o f => .sample o (fun n => embed hm B next (f n))
  | .halt v g => next v (g.take B)

theorem embed_eval {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (hm : 0 < slots G S) (hs : 0 < S)
    (cap B : ℕ) (ω : Omega w) (main : Memory (G*S) w 6) (aux : Image G w b)
    (del : Fin G → Cell w (b+6)) (p : Program G w b)
    (next : Answer w → GlobalState w → Access (slots G S) w (b+6)) :
    ((embed hm cap next p).eval B ω (pack main aux del)) =
      let s := p.eval cap ω aux
      let o := (next s.answer s.glob).eval B ω (pack main s.mem del)
      {o with touched := s.touched.image (addr hm) ∪ o.touched} := by
  induction p generalizing aux with
  | read a f ih =>
    simp only [embed,Program.eval,Access.eval,aux_read,narrow_wide,ih,Finset.image_insert,Finset.insert_union]
  | write a c f ih =>
    simp only [embed,Program.eval,Access.eval,pack_update _ _ _ _ hs,ih,Finset.image_insert,Finset.insert_union]
  | sample o f ih => exact ih _ _
  | halt v g => simp [embed,Program.eval]

@[simp] theorem wrap_val {m : ℕ} [NeZero m] (x : Fin m) : wrap m x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem update_fourth {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (main : Memory (G*S) w 6)
    (aux : Image G w b) (del : Fin G → Cell w (b+6)) (hm : 0 < slots G S) (hs : 0 < S)
    (a : Fin G) (x : Cell w (b+6)) :
    Function.update (pack main aux del) (sideAddr G S hm a.val 3) x =
      pack main aux (Function.update del a x) := by
  funext p
  rcases address_cases hm hs p with ⟨i,rfl⟩ | ⟨r,l,rfl⟩
  · rw [Function.update_of_ne (main_ne_side hm hs _ _ _)]; simp [main_read _ _ _ _ hs]
  · by_cases lt : l.val < 3
    · let q : Address G := (r,⟨l.val,lt⟩)
      have ne : addr hm q ≠ sideAddr G S hm a.val 3 := by
        intro eq
        have cl := (side_inj hm r a l 3 eq).2
        have v := congrArg Fin.val cl
        change l.val=3 at v
        omega
      change Function.update (pack main aux del) (sideAddr G S hm a.val 3) x (addr hm q) = pack _ _ _ (addr hm q)
      rw [Function.update_of_ne ne]; simp [aux_read]
    · have last : l = 3 := Fin.ext (by change l.val = 3; have := l.isLt; omega)
      subst l
      by_cases same : r=a
      · subst r; simp [fourth_read]
      · have ne : sideAddr G S hm r.val 3 ≠ sideAddr G S hm a.val 3 := fun eq => same ((side_inj hm r a _ _ eq).1)
        simp [Function.update_of_ne ne,fourth_read,Function.update_of_ne same]

theorem empty_images {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (hm : 0 < slots G S) (hs : 0 < S) :
    pack (initialMemory (G*S) w 6) (zero G w b) (fun _ => (0,0)) =
      initialMemory (slots G S) w (b+6) := by
  funext p
  rcases address_cases hm hs p with ⟨i,rfl⟩ | ⟨r,l,rfl⟩
  · simp [main_read _ _ _ _ hs,initialMemory,widenStatic]
  · rw [pack,assemble_side]
    split <;> simp [initialMemory,wide,zero]

end CatalanHashing.Dynamic.SplitStore

namespace CatalanHashing.Dynamic.DeletionLane
open WindowCharges WindowKernels WindowRouting ResidentOverlay GroupedMemory BufferedRows SplitStore ThreeLaneBuffer

private theorem prefix_until {M w b : ℕ} (mem : Memory M w b) (stop : Cell w b → Bool)
    (xs : List (Fin M)) (d : ℕ) (hd : d < xs.length)
    (yes : stop (mem xs[d]) = true) (no : ∀ j (hj : j < d), stop (mem (xs[j]'(hj.trans hd))) = false) :
    prefixRead mem stop xs = (some (xs[d],mem xs[d]),(xs.take (d+1)).toFinset) := by
  induction xs generalizing d with
  | nil => simp at hd
  | cons p ps ih =>
    cases d with
    | zero => change stop (mem p) = true at yes; simp [prefixRead,yes]
    | succ d =>
      have lt : d < ps.length := by simpa using hd
      have skip : stop (mem p) = false := no 0 (by omega)
      have tail := ih d lt (by simpa using yes) (fun j hj => no (j+1) (by omega))
      simp [prefixRead,skip,tail]

private theorem lane_pos {G S : ℕ} (hm : 0 < slots G S) (t d : ℕ) (lt : d<G) :
    (deletionSlots G S t hm)[d]'(by simp [deletionSlots,lt]) = sideAddr G S hm (t/S+d) 3 := by
  simp [deletionSlots,sideAddr]

theorem append_eval {G S w b : ℕ} [NeZero G] [NeZero (G*S)] {ds : Finset (Key w)} (c : Key w → Fin G)
    (table : Fin G → Option (Key w)) (h : Placed c ds table) (room : ds.card < G)
    (main : Memory (G*S) w 6) (aux : Image G w b) (hm : 0 < slots G S) (hs : 0 < S)
    (t : ℕ) (seed : Word w) (k : Key w) (q : t/S=(c k).val)
    (next : Access (slots G S) w (b+6)) (B : ℕ) (ω : Omega w) :
    let D := gap (fun p => table p ≠ none) (c k)
    let mem := pack main aux (fun i => encode seed (table i))
    let mem' := pack main aux (fun i => encode seed (put c table k i))
    let o := next.eval B ω mem'
    (appendRecord hm t seed k next).eval B ω mem =
      {o with touched := ((deletionSlots G S t hm).take (D+1)).toFinset ∪ o.touched} := by
  classical
  let D := gap (fun p => table p ≠ none) (c k)
  let e := shift (c k) D
  let del := fun p => encode (b:=b+4) seed (table p)
  let mem := pack main aux del
  let xs := deletionSlots G S t hm
  obtain ⟨ht,empty,before⟩ := first_empty h room (c k)
  have n : xs.length = G := by simp [xs,deletionSlots]
  have read (d : ℕ) (hd : d < G) : mem (xs[d]'(by omega)) = encode seed (table (shift (c k) d)) := by
    rw [lane_pos _ _ _ hd]
    dsimp only [mem]
    rw [fourth_read,q]
    rfl
  have inRange : D < xs.length := by omega
  let target := xs[D]'inRange
  have target_addr : target = sideAddr G S hm e.val 3 := by
    rw [show target = sideAddr G S hm (t/S+D) 3 from lane_pos _ _ _ ht,q]
    exact (sideAddr_reduce hm _ _).symm
  have stop := prefix_until mem (fun cell => decide (cell.2=0)) xs D inRange
    (by rw [read D ht,empty]; rfl) (by
      intro j hj
      rw [read j (hj.trans ht)]
      obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp (before j hj)
      simp [hz,encode])
  have ins : Function.update del e (encode seed (some k)) = fun i => encode seed (put c table k i) := by
    funext p
    by_cases same : p=e
    · subst p; simp [put,e,D]
    · simp [Function.update_of_ne same,put,e,D,del] at *
  have changeMem : Function.update mem target (encode seed (some k)) =
      pack main aux (fun i => encode seed (put c table k i)) := by
    rw [target_addr,update_fourth _ _ _ _ hs,ins]
  have member : target ∈ (xs.take (D+1)).toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_iff_getElem.mpr
    refine ⟨D,by simp [n]; omega,?_⟩
    simp [target]
  dsimp only
  change (appendRecord hm t seed k next).eval B ω mem = _
  simp only [appendRecord,Access.eval,←show xs = deletionSlots G S t hm from rfl,stop]
  simp only [Access.eval,←show target = xs[D]'inRange from rfl,changeMem,
    Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left _ member)]
  rfl

end CatalanHashing.Dynamic.DeletionLane

namespace CatalanHashing.Dynamic.WindowStore
open WindowKernels WindowCharges WindowRouting BufferedRows GroupedMemory ThreeLaneBuffer
open ResidentOverlay ResidentSeed SplitStore

/-- Enumerate the possible resident keys when performing a whole-table rebuild.
Only words read and written are charged in this model, so the finite enumeration
can run in transient memory. -/
noncomputable def keyspace (w N : ℕ) : Finset (Key w) :=
  (Finset.range N).biUnion fun n =>
    (Finset.univ : Finset (Fin (n+1) → Word w)).image fun f =>
      ⟨List.ofFn f,by intro h; have l := congrArg List.length h; simp at l⟩

noncomputable def recover {w : ℕ} (read : Key w → Draw w (Answer w)) :
    List (Key w) → Draw w (LiveSet w)
  | [] => .pure []
  | k::ks => (read k).bind fun a => (recover read ks).bind fun s =>
    .pure (match a with | none => s | some v => (k,v)::s)

def bufPrefix {w b : ℕ} (G H : ℕ) (xs : List (Cell w (b+6))) : List (Fin 3 → Cell w b) :=
  ((bufferWords H xs).take G).map fun f l => narrow ((f l).getD (0,0))

noncomputable def rawRead {G S w b : ℕ} [NeZero (G*S)] (P : Buffer G w b)
    (H : ℕ) (k : Key w) (g : GlobalState w) (t : ℕ) (xs : List (Cell w (b+6))) :
    Draw w (Option (Answer w) × Option (Answer w)) :=
  (P.inspect k g.tail (t/S) (bufPrefix G H xs)).bind fun a =>
    (StaticReader.inspect (wrap (G*S) t) k ((mainWords (G*S) H xs).map narrowStatic)).bind fun r =>
      .pure (a,r)

/-- Recover one live value from a full physical image. Boundary rebuilds have
the entire image and can simulate a full query without further ordinary reads. -/
noncomputable def fullLookup {G S w b : ℕ} [NeZero (G*S)] (P : Buffer G w b)
    (H : ℕ) (hm : 0 < slots G S) (g : GlobalState w) (m : Memory (slots G S) w (b+6))
    (k : Key w) : Draw w (Answer w) :=
  .sample (homeObservation (G*S) k) fun t =>
    let xs := ((rounds G S H t hm).map (List.map m)).flatten
    (rawRead (S:=S) P H k g t xs).bind fun a =>
      .pure ((evidence G (g.head?.getD 0) k (fourth H xs) a).decision.getD none)

noncomputable def core {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (P : Buffer G w b)
    (build : LiveSet w → Draw w (Memory (G*S) w 6)) (N H cap : ℕ) (hm : 0 < slots G S) :
    Core G S w (b+4) where
  inspect := rawRead (S:=S) P H
  finish k g _ _ _ := embed hm cap (fun _ rest => .halt none (g.head?.getD 0 :: rest)) (P.ordinary (.query k) g.tail)
  update op g := .sample (homeObservation (G*S) (opKey op)) fun t =>
    let seed := g.head?.getD 0
    embed hm cap (fun old rest =>
      let finish : Access (slots G S) w (b+6) := .halt none (seed::rest)
      match op,old with
      | .delete k,none => appendRecord hm t seed k finish
      | _,_ => finish) (P.ordinary op g.tail)
  rebuild op m g :=
    (recover (fullLookup P H hm g m) (keyspace w N).toList).bind fun old =>
      let freshSet := old.step op
      (build freshSet).bind fun image =>
        .pure (pack image (zero G w b) (fun _ => (0,0)),[seedFor (keys freshSet)])

end CatalanHashing.Dynamic.WindowStore

namespace CatalanHashing.Dynamic.WindowStore
open WindowKernels WindowCharges WindowRouting BufferedRows GroupedMemory ThreeLaneBuffer
open ResidentOverlay ResidentSeed SplitStore
open scoped Classical
variable {w : ℕ}

theorem bind_eval {α β : Type} (d : Draw w α) (k : α → Draw w β) (ω : Omega w) :
    (d.bind k).eval ω = (k (d.eval ω)).eval ω := by
  induction d with
  | pure => rfl
  | sample s next ih => exact ih _

theorem keyspace_iff (N : ℕ) (k : Key w) : k ∈ keyspace w N ↔ k.val.length ≤ N := by
  classical
  constructor
  · intro h
    obtain ⟨n,hn,hh⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hh
    simpa using Finset.mem_range.mp hn
  · intro h
    obtain ⟨xs,hx⟩ := k
    cases xs with
    | nil => contradiction
    | cons a xs =>
      let f : Fin (xs.length+1) → Word w := fun i => (a::xs)[i.val]
      apply Finset.mem_biUnion.mpr
      refine ⟨xs.length,Finset.mem_range.mpr (by change (a::xs).length ≤ N at h; simp at h; omega),?_⟩
      apply Finset.mem_image.mpr
      exact ⟨f,Finset.mem_univ _,Subtype.ext (List.ofFn_getElem (xs:=a::xs))⟩

private theorem lookup_cons (p : Key w × Value w) (s : LiveSet w) (k : Key w) :
    LiveSet.lookup (p::s) k = if p.1 = k then some p.2 else s.lookup k := by
  by_cases h : p.1 = k <;> simp [LiveSet.lookup,h]

private theorem absent (s : LiveSet w) (k : Key w) (h : k ∉ keys s) : s.lookup k = none := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp [keys] at h
    rw [lookup_cons,if_neg (Ne.symm h.1)]
    exact ih (by simpa [keys] using h.2)


theorem lookup_mem (s : LiveSet w) (k : Key w) : (s.lookup k).isSome ↔ k ∈ keys s := by
  induction s with
  | nil => simp [LiveSet.lookup,keys]
  | cons p s ih =>
    rw [lookup_cons]
    by_cases eq : p.1=k <;> simp [eq,keys,ih,Ne.symm]

theorem recover_lookup (reader : Key w → Draw w (Answer w)) (ks : List (Key w)) (ω : Omega w) (k : Key w) :
    ((recover reader ks).eval ω).lookup k = if k ∈ ks then (reader k).eval ω else none := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    simp only [recover,bind_eval,Draw.eval]
    cases ha : (reader a).eval ω with
    | none =>
      by_cases eq : k=a
      · subst a; simp [ha,ih]
      · simp [eq,ih]
    | some v =>
      rw [lookup_cons,ih]
      by_cases eq : k=a
      · subst a; simp [ha]
      · simp [eq,Ne.symm eq]

noncomputable def value (r : Overlay w) (k : Key w) : Answer w :=
  (r.inserted k).or (rawFiltered r k)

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
    · simp [h,ordinary,value,rawFiltered,rawFiltered]
    · by_cases hd : j ∈ r.deleted <;> simpa [value,rawFiltered,ordinary,h,hd] using eq j
  | delete k =>
    rw [lookup_delete]
    by_cases h : j=k
    · simp [h,ordinary,value,rawFiltered,rawFiltered]
    · by_cases hd : j ∈ r.deleted <;> simpa [ordinary,value,rawFiltered,h,hd] using eq j

private theorem fresh_value (s : LiveSet w) (k : Key w) :
    value (fresh s) k = s.lookup k := by simp [fresh,value,rawFiltered,rawFiltered]


theorem reference {N T : ℕ} {ε : ℝ} (half : ε < 1/2) (σ : List (Op w)) (hv : Valid N ε σ)
    (i : ℕ) (hi : i ≤ σ.length) :
    (∀ k, value (stateAt T σ i) k = (liveBefore σ i).lookup k) ∧
    (∀ k ∈ keys (stateAt T σ i).base, (stateAt T σ i).inserted k ≠ none → k ∈ (stateAt T σ i).deleted) ∧
    ((stateAt T σ i).base.volume : ℝ) ≤ (1-ε)*N := by
  induction i with
  | zero =>
    exact ⟨fresh_value [],by simp [stateAt,fresh,keys],by
      have e : (0:ℝ) ≤ (1-ε)*N := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      simpa [stateAt,fresh,LiveSet.volume] using e⟩
  | succ i ih =>
    have lt : i < σ.length := by omega
    obtain ⟨agrees,disjoint,size⟩ := ih lt.le
    have next : liveBefore σ (i+1) = (liveBefore σ i).step σ[i] := by
      rw [liveBefore,List.take_succ_eq_append_getElem lt,List.foldl_append];rfl
    rw [stateAt,List.getElem?_eq_getElem lt]
    dsimp only
    split
    · refine ⟨fun k => next ▸ simulate _ _ agrees _ (hv i lt).1 k,?_,?_⟩
      · intro k hk haveIns
        have baseEq (r : Overlay w) (op : Op w) : (ordinary r op).base = r.base := by cases op <;> rfl
        rw [baseEq] at hk
        cases op : σ[i] with
        | query z => exact disjoint k hk (by simpa [op,ordinary] using haveIns)
        | delete z =>
          by_cases eq : k=z
          · simp [eq,ordinary]
          · exact Finset.mem_insert_of_mem (disjoint k hk (by simpa [op,ordinary,eq] using haveIns))
        | insert z v =>
          by_cases eq : k=z
          · subst z
            have absent : (liveBefore σ i).lookup k = none := by
              have h := (hv i lt).1; simpa [op,OpAdmissible] using h
            by_contra notDeleted
            have v := agrees k
            have stored := (lookup_mem _ k).mpr hk
            simp only [op,ordinary] at notDeleted
            have av : value (stateAt T σ i) k = none := v.trans absent
            simp [value,rawFiltered,notDeleted,Option.or_eq_none_iff] at av
            simp [av.2] at stored
          · exact disjoint k hk (by simpa [op,ordinary,eq] using haveIns)
      · cases σ[i] <;> exact size
    · exact ⟨fresh_value _,by simp [fresh],(hv i lt).2⟩

theorem volume_bound (s : LiveSet w) :
    ∑ x : keys s, residentLength s x ≤ s.volume := by
  let V (s : LiveSet w) (k : Key w) := itemLength k ((s.lookup k).getD [])
  have all (s : LiveSet w) (Z : Finset (Key w)) (hz : Z ⊆ keys s) :
      ∑ k ∈ Z, V s k ≤ s.volume := by
    induction s generalizing Z with
    | nil =>
      have h : Z = ∅ := Finset.subset_empty.mp (by simpa [keys] using hz)
      simp [h,LiveSet.volume]
    | cons p s ih =>
      let R := Z.erase p.1
      have sub : R ⊆ keys s := by
        intro k hk
        have h := Finset.mem_erase.mp hk
        have h' := hz h.2
        simpa [keys,h.1] using h'
      have same : ∑ k ∈ R, V (p::s) k = ∑ k ∈ R, V s k := Finset.sum_congr rfl (fun k hk => by
        simp [V,lookup_cons,Ne.symm (Finset.mem_erase.mp hk).1])
      have bound := ih R sub
      have next : LiveSet.volume (p::s) = itemLength p.1 p.2 + LiveSet.volume s := by simp [LiveSet.volume]
      by_cases mem : p.1 ∈ Z
      · have he := Finset.sum_erase_add Z (V (p::s)) mem
        change (∑ k ∈ R, _) + _ = _ at he
        rw [same] at he
        have val : V (p::s) p.1 = itemLength p.1 p.2 := by simp [V,lookup_cons]
        rw [val] at he
        rw [←he,next,Nat.add_comm]
        exact Nat.add_le_add_left bound _
      · have eq : R = Z := Finset.erase_eq_of_notMem mem
        rw [←eq,same,next]
        omega
  change (∑ x : keys s, V s x.val) ≤ _
  rw [Finset.sum_coe_sort (keys s) (V s)]
  exact all s (keys s) (by rfl)


theorem counts (s : LiveSet w) :
    (keys s).card ≤ s.volume ∧ ∀ k ∈ keys s, k.val.length ≤ s.volume := by
  induction s with
  | nil => simp [keys, LiveSet.volume]
  | cons p s ih =>
    have pos := List.length_pos_iff.mpr p.1.property
    have ins : keys (p::s) = insert p.1 (keys s) := by simp [keys]
    have vol : LiveSet.volume (p::s) = p.1.val.length + p.2.length + LiveSet.volume s := by
      simp [LiveSet.volume,itemLength]
    rw [ins,vol]
    constructor
    · have := Finset.card_insert_le p.1 (keys s)
      omega
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · omega
      · have := ih.2 k h
        omega


theorem keys_ext {s r : LiveSet w} (h : ∀ k, s.lookup k = r.lookup k) : keys s = keys r := by
  ext k
  rw [←lookup_mem,←lookup_mem,h]

theorem step_ext {s r : LiveSet w} (h : ∀ k, s.lookup k = r.lookup k) (op : Op w)
    (valid : OpAdmissible r op) : ∀ k, (s.step op).lookup k = (r.step op).lookup k := by
  cases op with
  | query => exact h
  | delete k =>
    intro z
    rw [lookup_delete,lookup_delete,h]
  | insert k v =>
    intro z
    rw [lookup_insert _ _ _ _ ((h k).trans valid),lookup_insert _ _ _ _ valid,h]

noncomputable def stored (m : ℕ) [NeZero m] (s : LiveSet w) (ω : Omega w) : Memory m w 6 :=
  let canonicalKey := fun x : keys s => canonical m (ω (0,x.val))
  StaticReader.render s canonicalKey (arch m (residentLength s) (fun x => ω (0,x.val)))

/-- A rebuild may enumerate live keys in a different order. ARCH depends only
on their set and values, including the tie ordering determined by the finset. -/
theorem stored_ext (m : ℕ) [NeZero m] {s r : LiveSet w} (h : ∀ k, s.lookup k = r.lookup k) (ω : Omega w) :
    stored m s ω = stored m r ω := by
  let render (K : Finset (Key w)) (get : Key w → Answer w) : Memory m w 6 := fun d =>
    let c := fun x : K => canonical m (ω (0,x.val))
    let len := fun x : K => itemLength x.val ((get x.val).getD [])
    let oc := arch m len (fun x : K => ω (0,x.val))
    let word (x : K) (j : ℕ) := ((StaticReader.payload x.val ((get x.val).getD []))[j]?).getD (0,false)
    let sym := ((oc d).map fun p => word p.1 p.2).getD (0,false)
    (sym.1,StaticReader.packFlags ⟨tagOf len oc d,decide (homeBit c d),decide (stopBit c oc d),sym.2⟩)
  change render (keys s) s.lookup = render (keys r) r.lookup
  rw [keys_ext h,funext h]

theorem mass_ext {s r : LiveSet w} (h : ∀ k, s.lookup k = r.lookup k) :
    (∑ x : keys s, residentLength s x) = ∑ y : keys r, residentLength r y := by
  let mass (K : Finset (Key w)) (get : Key w → Answer w) := ∑ x : K, itemLength x.val ((get x.val).getD [])
  change mass (keys s) s.lookup = mass (keys r) r.lookup
  rw [keys_ext h,funext h]

theorem before_succ {M b : ℕ} (K : Kernels M w b) (T B : ℕ) (ω : Omega w) (v : ℕ)
    (mem : Memory M w b) (g : GlobalState w) (σ : List (Op w)) (i : ℕ) (hi : i < σ.length) :
    let p := before K T B ω v mem g σ i
    let o := step K T B p.1 ω σ[i] p.2.1 p.2.2
    before K T B ω v mem g σ (i+1) = (p.1+σ[i].rebuildWords,o.mem,o.glob) := by
  induction σ generalizing v mem g i with
  | nil => simp at hi
  | cons op ops ih =>
    cases i with
    | zero => cases ops <;> rfl
    | succ i =>
      exact ih _ _ _ i (by simpa using hi)

theorem before_volume {M b : ℕ} (K : Kernels M w b) (T B : ℕ) (ω : Omega w) (σ : List (Op w)) (i : ℕ)
    (hi : i ≤ σ.length) : (before K T B ω 0 (initialMemory _ _ _) [] σ i).1 = rebuildPrefix σ i := by
  induction i with
  | zero => simp [before,rebuildPrefix]; cases σ <;> rfl
  | succ i ih =>
    have lt : i < σ.length := by omega
    rw [before_succ _ _ _ _ _ _ _ _ _ lt]
    simp [rebuildPrefix,Finset.sum_range_succ,List.getElem?_eq_getElem lt,ih lt.le]
end CatalanHashing.Dynamic.WindowStore

namespace CatalanHashing.Dynamic.WindowStore
open WindowKernels WindowCharges WindowRouting BufferedRows GroupedMemory ThreeLaneBuffer
open ResidentOverlay ResidentSeed SplitStore StaticReader
open scoped Classical

def BuildSpec {m w : ℕ} [NeZero m] (build : LiveSet w → Draw w (Memory m w 6)) : Prop :=
  ∀ s, (∑ x : keys s, residentLength s x) < m → ∀ ω : Omega w,
    (build s).eval ω = stored m s ω ∧ ∀ k : Key w, ∀ n ≤ m,
      let t := canonical m (ω (0,k))
      let out := (StaticReader.inspect t k ((List.range n).map fun d => stored m s ω (shift t d))).eval ω
      (∀ a, out = some a → a = s.lookup k) ∧ (archScan m s k ω ≤ n ∨ m ≤ n → out.isSome)

theorem home_eq {m w : ℕ} [NeZero m] (ω : Omega w) (k : Key w) :
    home m ω k = (canonical m (ω (0,k))).val := by
  change min _ _ = min _ _
  rw [min_comm]
  rfl

theorem raw_projection {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (P : Buffer G w b)
    (H : ℕ) (hm : 0 < slots G S) (hs : 0 < S) (hH : 0 < H)
    (main : Memory (G*S) w 6) (aux : Image G w b) (del : Fin G → Cell w (b+6))
    (k : Key w) (g : GlobalState w) (ω : Omega w) (j : ℕ) (hj : j<G*S) :
    let t := home (G*S) ω k
    let xs := snap (pack main aux del) H t hm j hj
    let q := canonical G (ω (0,k))
    let z := canonical (G*S) (ω (0,k))
    (rawRead (S:=S) P H k g t xs).eval ω =
      ((P.inspect k g.tail q.val (scan aux q (min G (j+1)))).eval ω,
       (StaticReader.inspect z k ((List.range (min (G*S) ((j+1)*H))).map fun d => main (shift z d))).eval ω) := by
  let t := home (G*S) ω k
  let q := canonical G (ω (0,k))
  let z := canonical (G*S) (ω (0,k))
  let mem := pack main aux del
  let xs := snap mem H t hm j hj
  have eq : t=z.val := home_eq ω k
  have grp : t/S=q.val := group_home S hs ω k
  have reading (d : ℕ) (l : Fin 3) : mem (sideAddr G S hm (t/S+d) ⟨l.val,by omega⟩) =
      wide (aux (shift q d,l)) := by
    rw [grp]
    change mem (sideAddr G S hm (q.val+d) (lane l)) = _
    rw [← sideAddr_reduce]
    exact aux_read main aux del hm (shift q d,l)
  have auxeq : bufPrefix G H xs = scan aux q (min G (j+1)) := by
    unfold bufPrefix
    rw [buffer_projection,←List.map_take,List.take_range]
    simp only [scan,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro d _
    funext l
    simp [reading,narrow_wide]
  have maineq : ((mainWords (G*S) H xs).map narrowStatic) =
      (List.range (min (G*S) ((j+1)*H))).map fun d => main (shift z d) := by
    rw [main_projection _ _ _ _ _ _ hH,List.map_map]
    apply List.map_congr_left
    intro d _
    simp only [Function.comp_apply,mem,main_read _ _ _ _ hs,static_width]
    rw [eq]
    rfl
  dsimp only
  change (rawRead (S:=S) P H k g t xs).eval ω = _
  simp only [rawRead,bind_eval,Draw.eval,auxeq,maineq,grp,eq,wrap_val]
  rw [←eq,grp]

theorem deletion_projection {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (H : ℕ) (hm : 0 < slots G S)
    (hs : 0 < S) (main : Memory (G*S) w 6) (aux : Image G w b) (r : Overlay w)
    (tab : Fin G → Option (Key w)) (seed : Word w) (k : Key w) (ω : Omega w)
    (placed : DeletionLane.Placed (fun z => canonical G (ω (0,z))) (records r) tab)
    (j : ℕ) (hj : j<G*S) :
    let mem := pack main aux (fun p => encode seed (tab p))
    let t := home (G*S) ω k
    let q := canonical G (ω (0,k))
    fourth H (snap mem H t hm j hj) = view (b:=b+4) r (DeletionLane.occ _ tab) seed q (j+1) := by
  dsimp only
  rw [fourth_projection]
  unfold view
  apply List.map_congr_left
  intro d _
  rw [fourth_read,group_home S hs,DeletionLane.forget_occ placed]
  rfl

theorem last_view {G S w b : ℕ} (mem : Memory (slots G S) w b) (H t : ℕ) (hm : 0 < slots G S)
    (positive : 0 < G*S) :
    ((rounds G S H t hm).map (List.map mem)).flatten =
      snap mem H t hm (G*S-1) (by omega) := by
  rw [snap_rows,show G*S-1+1=G*S by omega]
  simp [rounds,Function.comp_def]

end CatalanHashing.Dynamic.WindowStore

open MeasureTheory CatalanHashing.Dynamic WindowRouting WindowCharges WindowKernels BufferedRows
open ThreeLaneBuffer SplitStore WindowStore ResidentOverlay ResidentSeed GroupedMemory
open scoped NNReal ENNReal Classical
namespace WindowReplay

private def NativeLookup {G w b : ℕ} [NeZero G] (P : Buffer G w b) (ω : Omega w) (r : Overlay w)
    (ns : Image G w b × GlobalState w) : Prop :=
  ∀ k : Key w, let t := canonical G (ω (0,k))
    ∀ n ≤ G, let a := (P.inspect k ns.2 t.val (scan ns.1 t n)).eval ω
      (∀ v, a = some v → v = r.inserted k) ∧ (n=G → a.isSome)

private structure Rep {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (ω : Omega w)
    (r : Overlay w) (ns : Image G w b × GlobalState w)
    (mem : Memory (slots G S) w (b+6)) (g : GlobalState w) : Prop where
  globals : g.tail = ns.2
  seed : r.base ≠ [] → g.head?.getD 0 = seedFor (keys r.base)
  image : ∃ tab : Fin G → Option (Key w),
    DeletionLane.Placed (fun k => canonical G (ω (0,k))) (records r) tab ∧
    mem = pack (stored (G*S) r.base ω) ns.1 (fun i => encode (g.head?.getD 0) (tab i))

private theorem choose_build {m w : ℕ} [NeZero m] :
    ∃ bld : LiveSet w → Draw w (Memory m w 6), BuildSpec bld := by
  classical
  let bld (s : LiveSet w) : Draw w (Memory m w 6) :=
    if h : (∑ x : keys s, residentLength s x) < m then (immutable_arch_reader s h).choose else .pure (initialMemory m w 6)
  refine ⟨bld,?_⟩
  intro s h ω
  have proof := (immutable_arch_reader s h).choose_spec ω
  refine ⟨by simpa only [bld,dif_pos h,stored] using proof.1,?_⟩
  intro k n hn
  have e := proof.2 k n hn
  simpa only [proof.1,stored] using e

private theorem raw_laws {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (P : Buffer G w b)
    (bld : LiveSet w → Draw w (Memory (G*S) w 6)) (hb : BuildSpec bld)
    (H : ℕ) (hm : 0 < slots G S) (hs : 0<S) (hH : 0<H)
    (ω : Omega w) (r : Overlay w) (ns : Image G w b × GlobalState w)
    (mem : Memory (slots G S) w (b+6)) (g : GlobalState w) (rep : Rep ω r ns mem g)
    (nb : NativeLookup P ω r ns) (room : (∑ x : keys r.base, residentLength r.base x) < G*S)
    (k : Key w) (j : ℕ) (hj : j<G*S) :
    let t := home (G*S) ω k
    let xs := snap mem H t hm j hj
    let a := (rawRead (S:=S) P H k g t xs).eval ω
    (∀ v, a.1 = some v → v = r.inserted k) ∧
    (∀ v, a.2 = some v → v = r.base.lookup k) ∧
    (G*S ≤ j+1 → a.1.isSome ∧ a.2.isSome) ∧
    (archScan (G*S) r.base k ω ≤ (j+1)*H → a.2.isSome) ∧
    a.1 = (P.inspect k ns.2 (canonical G (ω (0,k))).val
      (scan ns.1 (canonical G (ω (0,k))) (min G (j+1)))).eval ω := by
  obtain ⟨tab,_,eq⟩ := rep.image
  dsimp only
  rw [eq,raw_projection _ _ _ hs hH,rep.globals]
  have native := nb k (min G (j+1)) (min_le_left ..)
  have main := (hb r.base room ω).2 k (min (G*S) ((j+1)*H)) (min_le_left ..)
  have compare (low : archScan (G*S) r.base k ω ≤ (j+1)*H) :
      archScan (G*S) r.base k ω ≤ min (G*S) ((j+1)*H) ∨ G*S ≤ min (G*S) ((j+1)*H) := by
    omega
  refine ⟨native.1,main.1,?_,fun h => main.2 (compare h),rfl⟩
  intro full
  have g := Nat.le_mul_of_pos_right G hs
  have nn := Nat.le_mul_of_pos_right (j+1) hH
  exact ⟨native.2 (by omega),main.2 (Or.inr (by omega))⟩

private theorem decision_value {w : ℕ} {e : Evidence w} {ins res : Answer w}
    (agree : e.agrees ins res) (hi : e.inserted.isSome)
    (endR : e.resident.isSome ∨ (e.clear && e.descriptorHit) = true) :
    e.decision = some (ins.or res) := by
  cases h : e.inserted with
  | none => simp [h] at hi
  | some a =>
    rw [←agree.1 _ h]
    cases a with
    | some v => simp [Evidence.decision,h]
    | none =>
      simp only [Evidence.decision,h,Option.none_or]
      split
      next hit => simp [agree.2.2 hit]
      next miss =>
        have isSome := endR.resolve_right miss
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp isSome
        rw [hv,agree.2.1 _ hv]

private theorem full_value {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (P : Buffer G w b)
    (bld : LiveSet w → Draw w (Memory (G*S) w 6)) (hb : BuildSpec bld)
    (H : ℕ) (hm : 0<slots G S) (hs : 0<S) (hH : 0<H)
    (ω : Omega w) (r : Overlay w) (ns : Image G w b × GlobalState w)
    (mem : Memory (slots G S) w (b+6)) (g : GlobalState w) (rep : Rep ω r ns mem g)
    (nb : NativeLookup P ω r ns) (room : (∑ x : keys r.base, residentLength r.base x) < G*S)
    (seedOK : Set.InjOn (fingerprint (seedFor (keys r.base))) (keys r.base : Set _)) (k : Key w) :
    (fullLookup P H hm g mem k).eval ω = value r k := by
  let t := home (G*S) ω k
  let last := G*S-1
  have pos := NeZero.pos (G*S)
  have hj : last < G*S := by dsimp [last]; omega
  let cells := snap mem H t hm last hj
  let a := (rawRead (S:=S) P H k g t cells).eval ω
  let seed := g.head?.getD 0
  have adj : last+1 = G*S := by dsimp [last]; omega
  have f := raw_laws P bld hb H hm hs hH ω r ns mem g rep nb room k last hj
  obtain ⟨tab,placed,eq⟩ := rep.image
  have lookupEq : fourth H cells = view (b:=b+4) r (DeletionLane.occ _ tab) seed
      (canonical G (ω (0,k))) (last+1) := by
    dsimp only [cells]
    rw [eq]
    exact deletion_projection H hm hs _ _ r tab seed k ω placed last hj
  have unique : Set.InjOn (fingerprint seed) (keys r.base : Set _) := by
    by_cases empty : r.base=[]
    · simp [empty,keys]
    · rw [show seed = _ from rep.seed empty]; exact seedOK
  have mask := resident_deletion_prefix (b:=b+4) unique (fun z => canonical G (ω (0,z)))
    _ (DeletionLane.typed placed) k (last+1) a f.1 f.2.1
  have complete := f.2.2.1 adj.ge
  have good := mask.2 (Or.inl ((Nat.le_mul_of_pos_right G hs).trans adj.ge)) (fun _ => complete.2)
  have outcome := decision_value mask.1 (by exact complete.1) good
  have obs : (homeObservation (G*S) k).eval ω = t := rfl
  simp only [fullLookup,Draw.eval,obs,bind_eval,last_view _ _ _ _ pos]
  change (evidence G seed k (fourth H cells) a).decision.getD none = _
  rw [lookupEq,outcome]
  rfl

variable {w : ℕ}
private theorem window_size {T N : ℕ} {ε : ℝ} (he : ε<1/2)
    (σ : List (Op w)) (hv : Valid N ε σ) (i : ℕ) (hi : i≤σ.length) :
    ((stateAt T σ i).base.volume : ℝ) ≤ (1-ε)*N ∧
    (stateAt T σ i).deleted.card ≤ rebuildPrefix σ i % T := by
  induction i with
  | zero =>
    simp [stateAt,fresh,LiveSet.volume,rebuildPrefix,mul_nonneg (by linarith : 0≤1-ε) (Nat.cast_nonneg N)]
  | succ i ih =>
    have lt : i < σ.length := by omega
    obtain ⟨hbase,hold⟩ := ih lt.le
    have next : rebuildPrefix σ (i+1) = rebuildPrefix σ i + σ[i].rebuildWords := by
      simp [rebuildPrefix,Finset.sum_range_succ,List.getElem?_eq_getElem lt]
    simp only [stateAt,List.getElem?_eq_getElem lt]
    split
    next same =>
      have eq : rebuildPrefix σ (i+1) % T = rebuildPrefix σ i % T + σ[i].rebuildWords := by
        unfold rebuildEpoch at same
        have a := Nat.mod_add_div (rebuildPrefix σ i) T
        have z := Nat.mod_add_div (rebuildPrefix σ (i+1)) T
        rw [←same] at z
        omega
      rw [eq]
      cases h : σ[i] with
      | query k => exact ⟨hbase,by simpa [ordinary,Op.rebuildWords] using hold⟩
      | insert k v => exact ⟨hbase,hold.trans (Nat.le_add_right ..)⟩
      | delete k =>
        have hh := Finset.card_insert_le k (stateAt T σ i).deleted
        have hk := List.length_pos_iff.mpr k.property
        refine ⟨hbase,?_⟩
        simp only [ordinary,Op.rebuildWords]
        omega
    next => exact ⟨(hv i lt).2,Nat.zero_le _⟩



private theorem prog_cap {G w b : ℕ} (B : ℕ) (ω : Omega w) (p : Program G w b) (m : Image G w b) :
    (p.eval B ω m).glob.length ≤ B := by
  induction p generalizing m with
  | read _ _ ih => exact ih _ m
  | write _ _ _ ih => exact ih _
  | sample _ _ ih => exact ih _ m
  | halt _ _ => simp [Program.eval]

private theorem original_empty {m w : ℕ} [NeZero m] (ω : Omega w) :
    stored m [] ω = initialMemory m w 6 := by
  classical
  letI : IsEmpty (keys ([] : LiveSet w)) := ⟨fun z => by simpa [keys] using z.property⟩
  have order : archOrder m (residentLength ([] : LiveSet w)) (fun x => ω (0,x.val)) = [] :=
    by cases (archOrder m (residentLength ([] : LiveSet w)) (fun x => ω (0,x.val))) with
       | nil => rfl
       | cons x _ => exact isEmptyElim x
  funext d
  simp [stored,StaticReader.render,arch,order,bottomUp,tagOf,homeBit,stopBit,
    StaticReader.packFlags,initialMemory]

private theorem rep_initial {G S w b : ℕ} [NeZero G] [NeZero (G*S)] (ω : Omega w)
    (hm : 0<slots G S) (hs : 0<S) :
    Rep ω (fresh []) (zero G w b,[]) (initialMemory (slots G S) w (b+6)) [] := by
  refine ⟨rfl,by simp [fresh],?_⟩
  refine ⟨fun _ => none,?_,?_⟩
  · simpa [fresh,records,keys] using
      (DeletionLane.empty_placed (fun z : Key w => canonical G (ω (0,z))))
  · simpa [fresh,original_empty,encode] using (empty_images (w:=w) (b:=b) hm hs).symm

private theorem record_room {G T N : ℕ} {ε : ℝ} (half : ε < 1/2) (σ : List (Op w)) (hv : Valid N ε σ)
    (ht : 0<T) (lo : 64*T ≤ G) (i : Fin σ.length) (k : Key w) :
    (insert k (records (stateAt T σ i))).card < G := by
  have h := (window_size (T:=T) half σ hv i i.isLt.le).2
  have less := Nat.mod_lt (rebuildPrefix σ i) ht
  have inc := Finset.card_insert_le k (records (stateAt T σ i))
  have subset : (records (stateAt T σ i)).card ≤ (stateAt T σ i).deleted.card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

private theorem logical_delete {r : Overlay w} {s : LiveSet w} (agrees : ∀ z, value r z=s.lookup z)
    (disjoint : ∀ z ∈ keys r.base, r.inserted z ≠ none → z ∈ r.deleted)
    (k : Key w) (present : (s.lookup k).isSome) :
    (r.inserted k = none → k ∈ keys r.base ∧ k ∉ r.deleted ∧ records (ordinary r (.delete k)) = insert k (records r)) ∧
    (r.inserted k ≠ none → records (ordinary r (.delete k)) = records r) := by
  constructor
  · intro miss
    have old := agrees k
    simp only [value,miss,Option.none_or,rawFiltered] at old
    have dead : k ∉ r.deleted := by
      intro hk
      rw [if_pos hk] at old
      simp [←old] at present
    rw [if_neg dead] at old
    have hk : k ∈ keys r.base := by
      by_contra h
      have absent : r.base.lookup k = none := by
        cases eq : r.base.lookup k with
        | none => rfl
        | some v => exact (h ((WindowStore.lookup_mem _ _).mp (by simp [eq]))).elim
      simp [←old,absent] at present
    refine ⟨hk,dead,?_⟩
    ext z
    by_cases eq : z=k <;> simp [records,ordinary,eq,hk]
  · intro live
    ext z
    by_cases eq : z=k
    · subst z
      by_cases base : k ∈ keys r.base
      · simp [ordinary,records,base,disjoint _ base live]
      · simp [ordinary,records,base]
    · simp [ordinary,records,eq]

section Simulation
variable {G S b : ℕ} [NeZero G] [NeZero (G*S)]
variable (P : Buffer G w b) (bld : LiveSet w → Draw w (Memory (G*S) w 6))
variable (N H cap B : ℕ) (hm : 0 < slots G S) (hs : 0 < S) (hcap : cap+1 ≤ B)
variable (ω : Omega w)

private theorem packed_rep (r r' : Overlay w) (base : r'.base = r.base)
    (seed : Word w) (validSeed : r.base ≠ [] → seed = seedFor (keys r.base))
    (tab : Fin G → Option (Key w)) (pl : DeletionLane.Placed (fun k => canonical G (ω (0,k))) (records r') tab)
    (m : Image G w b) (g : GlobalState w) :
    Rep ω r' (m,g) (pack (stored (G*S) r.base ω) m (fun i => encode seed (tab i))) (seed::g) := by
  refine ⟨rfl,by simpa [base] using validSeed,tab,pl,?_⟩
  simp [base]

include hs hcap in
private theorem update_run (r : Overlay w) (live : LiveSet w) (ns : Image G w b × GlobalState w)
    (mem : Memory (slots G S) w (b+6)) (g : GlobalState w) (rep : Rep ω r ns mem g)
    (op : Op w) (legal : OpAdmissible live op) (agree : ∀ k, value r k = live.lookup k)
    (disj : ∀ k ∈ keys r.base, r.inserted k ≠ none → k ∈ r.deleted)
    (old : ∀ k, op = .delete k → ((P.ordinary op ns.2).eval cap ω ns.1).answer = r.inserted k)
    (room : (insert (opKey op) (records r)).card < G) :
    let o := (((core P bld N H cap hm).update op g).eval B ω mem)
    let s := (P.ordinary op ns.2).eval cap ω ns.1
    Rep ω (ordinary r op) (s.mem,s.glob) o.mem o.glob ∧
    o.touched ⊆ s.touched.image (addr hm) ∪
      ((deletionSlots G S (home (G*S) ω (opKey op)) hm).take
        (descriptorDistance G (records r) (opKey op) ω + 1)).toFinset := by
  classical
  let seed := g.head?.getD 0
  let c := fun k : Key w => canonical G (ω (0,k))
  obtain ⟨tab,pl,meq⟩ := rep.image
  let main := stored (G*S) r.base ω
  let t := home (G*S) ω (opKey op)
  let p := P.ordinary op ns.2
  let s := p.eval cap ω ns.1
  let finish : Access (slots G S) w (b+6) := .halt none (seed::s.glob)
  have trunc : (seed::s.glob).take B = seed::s.glob := List.take_of_length_le (by
    have z := prog_cap cap ω p ns.1
    change s.glob.length ≤ cap at z
    simp; omega)
  have halt : finish.eval B ω (pack main s.mem (fun j => encode seed (tab j))) =
      ⟨none,pack main s.mem (fun j => encode seed (tab j)),seed::s.glob,∅⟩ := by simp [finish,Access.eval,trunc]
  have obs : (homeObservation (G*S) (opKey op)).eval ω = t := rfl
  dsimp only
  simp only [core,Access.eval,obs,meq,rep.globals,embed_eval hm hs]
  let follow := match op,s.answer with
    | .delete k,none => appendRecord hm t seed k finish
    | _,_ => finish
  let result := follow.eval B ω (pack main s.mem (fun j => encode seed (tab j)))
  change Rep ω (ordinary r op) (s.mem,s.glob) result.mem result.glob ∧
    s.touched.image (addr hm) ∪ result.touched ⊆ s.touched.image (addr hm) ∪ _
  dsimp only [result,follow]
  have extend (key : Key w) (eq : op = .delete key) (miss : s.answer = none) :
      Rep ω (ordinary r op) (s.mem,s.glob)
        (pack main s.mem (fun i => encode seed (DeletionLane.put c tab key i))) (seed::s.glob) := by
    have facts := logical_delete agree disj key (by subst op; exact legal)
    have h := facts.1 ((old key eq).symm.trans miss)
    have fresh : key ∉ records r := fun hk => h.2.1 (Finset.mem_inter.mp hk).1
    apply packed_rep ω r _ (by subst op; rfl) seed rep.seed
    rw [eq,h.2.2]
    apply DeletionLane.put_placed pl _ key fresh
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.subset_insert _ _)) (by simpa [eq,opKey] using room)
  have keep (base : (ordinary r op).base=r.base) (rec : records (ordinary r op)=records r) :
      Rep ω (ordinary r op) (s.mem,s.glob) (pack main s.mem (fun i => encode seed (tab i))) (seed::s.glob) :=
    packed_rep ω r _ base seed rep.seed tab (rec ▸ pl) _ _
  cases eq : op with
  | query k => simpa only [eq,finish,Access.eval,trunc,Finset.union_empty] using
      And.intro (keep (by rw [eq]; rfl) (by rw [eq]; rfl)) (Finset.subset_union_left (s₂:=_))
  | insert k v =>
    simpa only [eq,finish,Access.eval,trunc,Finset.union_empty] using
      And.intro (keep (by rw [eq]; rfl) (by rw [eq]; rfl)) (Finset.subset_union_left (s₂:=_))
  | delete k =>
    have actual := old k eq
    change s.answer = _ at actual
    have facts := logical_delete agree disj k (by simpa [eq,OpAdmissible] using legal)
    cases ans : s.answer with
    | some v =>
      have recEq := facts.2 (by rw [←actual,ans]; simp)
      simpa only [eq,ans,finish,Access.eval,trunc,Finset.union_empty] using
        And.intro (keep (by rw [eq]; rfl) (by rw [eq]; exact recEq)) (Finset.subset_union_left (s₂:=_))
    | none =>
      have less : (insert k (records r)).card < G := by simpa [eq,opKey] using room
      have eqt : t / S = (c k).val := by simpa [t,eq,opKey,c] using group_home (G:=G) S hs ω k
      have emp := DeletionLane.append_eval c tab pl
        ((Finset.card_le_card (Finset.subset_insert k _)).trans_lt less) main s.mem hm hs t seed k eqt finish B ω
      have occ_eq : (fun z => tab z ≠ none) = Occupied (DeletionLane.occ (records r) tab) := by
        funext z
        rw [←DeletionLane.forget_occ pl z]
        cases hz : DeletionLane.occ (records r) tab z <;> simp [Occupied,hz]
      have dist := (descriptor_probe_comparison (records r) k ω less).2 _ (DeletionLane.typed pl)
      change gap (Occupied _) (c k) = _ at dist
      dsimp only
      change _ ∧ _ 
      dsimp only at emp
      rw [emp]
      simp only [finish,Access.eval,trunc,Finset.union_empty,occ_eq,dist]
      exact ⟨by simpa only [eq] using extend k eq ans,by simp [t,eq,opKey]⟩
end Simulation


section Rebuild
variable {G S b : ℕ} [NeZero G] [NeZero (G*S)] (P : Buffer G w b)
    (bld : LiveSet w → Draw w (Memory (G*S) w 6)) (hb : BuildSpec bld)
    (N H cap B : ℕ) (hm : 0<slots G S) (hs : 0<S) (hH : 0<H) (hB : 0<B)

include hb hs hH hB in
private theorem rebuild_run (ω : Omega w) (r : Overlay w) (live : LiveSet w)
    (ns : Image G w b × GlobalState w) (mem : Memory (slots G S) w (b+6)) (g : GlobalState w)
    (rep : Rep ω r ns mem g) (native : NativeLookup P ω r ns)
    (room : (∑ x : keys r.base, residentLength r.base x) < G*S)
    (seedOK : Set.InjOn (fingerprint (seedFor (keys r.base))) (keys r.base : Set _))
    (agree : ∀ k, value r k=live.lookup k) (vol : live.volume ≤ N) (op : Op w) (legal : OpAdmissible live op)
    (newRoom : (∑ x : keys (live.step op), residentLength (live.step op) x) < G*S) :
    let o := ((core P bld N H cap hm).rebuild op mem g).eval ω
    Rep ω (fresh (live.step op)) (zero G w b,[]) o.1 (o.2.take B) := by
  let reader := fullLookup P H hm g mem
  let old := (recover reader (keyspace w N).toList).eval ω
  have lookup (k : Key w) : old.lookup k = live.lookup k := by
    change ((recover reader _).eval ω).lookup k = _
    rw [recover_lookup]
    by_cases inRange : k ∈ (keyspace w N).toList
    · rw [if_pos inRange]
      exact (full_value P bld hb H hm hs hH ω _ _ _ _ rep native room seedOK k).trans (agree k)
    · rw [if_neg inRange]
      cases had : live.lookup k with
      | none => rfl
      | some v =>
        have hk := (WindowStore.lookup_mem live k).mp (by simp [had])
        exact (inRange (Finset.mem_toList.mpr ((keyspace_iff N k).mpr ((counts live).2 _ hk |>.trans vol)))).elim
  have next := step_ext lookup op legal
  have built := (hb (old.step op) ((mass_ext next).trans_lt newRoom) ω).1
  have storedEq := stored_ext (G*S) next ω
  have keysEq := keys_ext next
  dsimp only
  simp only [core,bind_eval,Draw.eval]
  change Rep ω _ _ (pack ((bld (old.step op)).eval ω) _ _) ([seedFor (keys (old.step op))].take B)
  rw [built,storedEq,keysEq,List.take_of_length_le (by simp; omega : [seedFor (keys (live.step op))].length ≤ B)]
  refine ⟨rfl,fun _ => rfl,fun _ => none,?_,?_⟩
  · simpa [fresh,records] using (DeletionLane.empty_placed (fun k : Key w => canonical G (ω (0,k))))
  · rfl
end Rebuild

private theorem eqnext (σ : List (Op w)) (i : Fin σ.length) :
    rebuildPrefix σ (i.val+1)=rebuildPrefix σ i+σ[i].rebuildWords := by
  simp [rebuildPrefix,Finset.sum_range_succ,List.getElem?_eq_getElem i.isLt]


section Replay
variable {G S b : ℕ} [NeZero G] [NeZero (G*S)]
variable (P : Buffer G w b) (bld : LiveSet w → Draw w (Memory (G*S) w 6)) (hb : BuildSpec bld)
variable (N H T cap B : ℕ) (hm : 0<slots G S) (hs : 0<S) (hH : 0<H) (hcap : cap+1≤B)

private theorem ordinary_effect (ω : Omega w) (op : Op w) (mem : Memory (slots G S) w (b+6)) (g : GlobalState w) :
    let C := core P bld N H cap hm
    let o := ((((C.tables H).kernels H hm).ordinary op g).eval B ω mem)
    let u := (C.update op g).eval B ω mem
    o.mem=u.mem ∧ o.glob=u.glob := by cases op <;> exact ⟨rfl,rfl⟩

private theorem capacity_of {ε : ℝ} (he : 0<ε)
    (density : (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ)) (s : LiveSet w)
    (h : (s.volume : ℝ) ≤ (1-ε)*N) : (∑ x : keys s, residentLength s x) < G*S := by
  have pos : (0:ℝ) < (G*S : ℕ) := by exact_mod_cast NeZero.pos (G*S)
  have less : (s.volume:ℝ)<(G*S : ℕ) := by nlinarith [mul_pos he pos]
  exact (volume_bound s).trans_lt (by exact_mod_cast less)

private theorem live_limit {ε : ℝ} (he : 0<ε) (σ : List (Op w)) (hv : Valid N ε σ)
    (i : ℕ) (hi : i ≤ σ.length) : (liveBefore σ i).volume ≤ N := by
  cases i with
  | zero => simp [liveBefore,LiveSet.volume]
  | succ i =>
    have v := (hv i (by omega)).2
    exact_mod_cast (show ((liveBefore σ (i+1)).volume : ℝ) ≤ N by
      nlinarith [mul_nonneg he.le (Nat.cast_nonneg N)])

include hs hH hb hcap in
private theorem replay {ε : ℝ} (he : 0<ε) (half : ε<1/2)
    (density : (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ)) (ht : 0<T) (groups : 64*T ≤ G)
    (σ : List (Op w)) (hv : Valid N ε σ) (ω : Omega w)
    (ok : ∀ i : Fin σ.length, nativeAt P T cap σ ω i)
    (seedOK : ∀ i : Fin σ.length, let s := (stateAt T σ i).base
      Set.InjOn (fingerprint (seedFor (keys s))) (keys s : Set _))
    (i : ℕ) (hi : i ≤ σ.length) :
    let K := ((core P bld N H cap hm).tables H).kernels H hm
    let p := before K T B ω 0 (initialMemory _ _ _) [] σ i
    Rep ω (stateAt T σ i) (P.before T cap ω σ i) p.2.1 p.2.2 := by
  let C := core P bld N H cap hm
  let K := (C.tables H).kernels H hm
  induction i with
  | zero =>
    have start : before K T B ω 0 (initialMemory _ _ _) [] σ 0 =
        (0,initialMemory _ _ _,[]) := by cases σ <;> rfl
    change Rep ω (fresh []) (zero G w b,[]) (before K T B ω 0 (initialMemory _ _ _) [] σ 0).2.1 _
    rw [start]
    exact rep_initial ω hm hs
  | succ i ih =>
    have lt : i<σ.length := by omega
    let ix : Fin σ.length := ⟨i,lt⟩
    let p := before K T B ω 0 (initialMemory _ _ _) [] σ i
    let r := stateAt T σ i
    let ns := P.before T cap ω σ i
    let op := σ[i]
    let live := liveBefore σ i
    have rep : Rep ω r ns p.2.1 p.2.2 := ih lt.le
    have ok' := ok ix
    have nread : NativeLookup P ω r ns := ok'.1
    have old (k : Key w) (eq : op=.delete k) :
        ((P.ordinary op ns.2).eval cap ω ns.1).answer=r.inserted k := by
      have out := ok'.2 k eq
      simpa only [eq] using out
    have ctx := reference (T:=T) half σ hv i lt.le
    have pref := eqnext σ ix
    have vol : p.1=rebuildPrefix σ i := before_volume K T B ω σ i lt.le
    have crit : (p.1/T=(p.1+op.rebuildWords)/T) ↔ rebuildEpoch T σ i=rebuildEpoch T σ (i+1) := by
      rw [vol]; unfold rebuildEpoch; rw [pref]; rfl
    have liveSucc : liveBefore σ (i+1)=live.step op := by
      rw [liveBefore,List.take_succ_eq_append_getElem lt,List.foldl_append];rfl
    change Rep ω (stateAt T σ (i+1)) (P.before T cap ω σ (i+1))
      (before K T B ω 0 (initialMemory _ _ _) [] σ (i+1)).2.1 _
    rw [before_succ _ _ _ _ _ _ _ _ _ lt]
    simp only [stateAt,Buffer.before,List.getElem?_eq_getElem lt]
    by_cases same : rebuildEpoch T σ i=rebuildEpoch T σ (i+1)
    · simp only [if_pos same]
      let o := ((K.ordinary op p.2.2).eval B ω p.2.1)
      change Rep ω (ordinary r op) _ (step K T B p.1 ω op p.2.1 p.2.2).mem _
      rw [step,if_pos (crit.mpr same)]
      have eff := ordinary_effect P bld N H cap B hm ω op p.2.1 p.2.2
      rw [show o.mem=_ from eff.1,show o.glob=_ from eff.2]
      exact (update_run P bld N H cap B hm hs hcap ω r live ns p.2.1 p.2.2 rep op (hv i lt).1 ctx.1
        ctx.2.1 old (record_room half σ hv ht groups ix (opKey op))).1
    · simp only [if_neg same,liveSucc]
      change Rep ω (fresh (live.step op)) _ (step K T B p.1 ω op p.2.1 p.2.2).mem _
      rw [step,if_neg (fun h => same (crit.mp h))]
      exact rebuild_run P bld hb N H cap B hm hs hH (by omega) ω r live ns _ _ rep nread
        (capacity_of N he density _ ctx.2.2) (seedOK ix) ctx.1 (live_limit N he σ hv i lt.le) op (hv i lt).1
        (capacity_of N he density _ (liveSucc ▸ (hv i lt).2))
end Replay

section Prefixes
variable {G S b : ℕ} [NeZero G] [NeZero (G*S)] (P : Buffer G w b)
    (bld : LiveSet w → Draw w (Memory (G*S) w 6)) (hb : BuildSpec bld)
    (N H T cap B : ℕ) (hm : 0<slots G S) (hs : 0<S) (hH : 0<H)
variable (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length)

include hb hs hH in
private theorem query_raw (rep : Rep ω (stateAt T σ i) (P.before T cap ω σ i) ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2)
    (native : NativeLookup P ω (stateAt T σ i) (P.before T cap ω σ i))
    (room : (∑ x : keys ((stateAt T σ i)).base, residentLength ((stateAt T σ i)).base x)< G*S) (k : Key w)
    (droom : (insert k (records (stateAt T σ i))).card < G) : rawAt (core P bld N H cap hm) H hm T B σ ω i k := by
  obtain ⟨tab,pl,eq⟩ := rep.image
  refine ⟨rep.seed,droom,DeletionLane.occ _ tab,DeletionLane.typed pl,?_⟩
  intro j hj
  have lt : j<G*S := by simpa [Core.snapshot,prefixes_count] using hj
  have laws := raw_laws P bld hb H hm hs hH ω _ _ _ _ rep native room k j lt
  refine ⟨?_,laws.1,laws.2.1,fun h => ⟨(laws.2.2.1 h).1,fun _ => (laws.2.2.1 h).2⟩⟩
  change fourth H (snap ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 H (home (G*S) ω k) hm j lt) = _
  rw [eq]
  exact deletion_projection H hm hs _ _ _ tab _ k ω pl j lt

include hs in
private theorem native_cover (k : Key w) (X : Finset (Address G)) (u : ℕ)
    (h : ∀ p ∈ X, ∃ d<u, p.1=shift (canonical G (ω (0,k))) d) :
    Covered G S (home (G*S) ω k) 0 u (X.image (addr hm)) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d,hd,eq⟩ := h p hp
  refine Or.inr ⟨d,hd,lane p.2,?_⟩
  unfold addr
  rw [eq,group_home S hs]
  exact congrArg Fin.val (sideAddr_reduce hm _ _)

private theorem extend_cover (t u J D : ℕ) (hd : D ≤ J) (xs Y : Finset (Fin (slots G S)))
    (base : Covered G S t 0 u xs) (sub : Y ⊆ xs ∪ ((deletionSlots G S t hm).take (D+1)).toFinset) :
    Covered G S t (0+(J+1)*H) (u+J+1) Y := by
  intro x hx
  rcases Finset.mem_union.mp (sub hx) with h | h
  · rcases base x h with ⟨d,hd,_⟩ | ⟨d,hd,l,eq⟩
    · omega
    · exact Or.inr ⟨d,by omega,l,eq⟩
  · simp only [List.mem_toFinset,deletionSlots,←List.map_take,List.take_range,List.mem_map,List.mem_range] at h
    obtain ⟨d,lt,rfl⟩ := h
    exact Or.inr ⟨d,by omega,3,rfl⟩

private theorem finish_touched (k : Key w) (seen : List (Cell w (b+6))) (a : Answer w)
    (rep : Rep ω (stateAt T σ i) (P.before T cap ω σ i) ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2) (hs : 0<S) :
    ((((core P bld N H cap hm)).finish k ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2 (home (G*S) ω k) seen a).eval B ω ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1).touched =
      (((P.ordinary (.query k) ((P.before T cap ω σ i)).2).eval cap ω ((P.before T cap ω σ i)).1).touched.image (addr hm)) := by
  obtain ⟨tab,_,eq⟩ := rep.image
  let g := (before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i).2.2
  rw [eq]
  change ((embed hm cap (fun _ rest => .halt none (g.head?.getD 0 :: rest)) (P.ordinary (.query k) g.tail)).eval B ω (pack _ _ _)).touched = _
  rw [embed_eval hm hs,show g.tail = _ from rep.globals]
  simp [Access.eval]

include hs hH hb in
private theorem query_deadlines (rep : Rep ω (stateAt T σ i) (P.before T cap ω σ i) ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2)
    (native : NativeLookup P ω (stateAt T σ i) (P.before T cap ω σ i))
    (room : (∑ x : keys ((stateAt T σ i)).base, residentLength ((stateAt T σ i)).base x)< G*S)
    (agree : ∀ k, value (stateAt T σ i) k = (liveBefore σ i).lookup k)
    (k : Key w) (eq : σ[i]=.query k) (u β : ℕ) (cost : nativeCost P T cap σ ω i u β) :
    rawCostAt (core P bld N H cap hm) H hm T B σ ω i 0 u β 1 := by
  let t := home (G*S) ω k
  have hx := cost.1
  simp only [eq,opKey] at hx
  have cover := native_cover (S:=S) hm hs ω k _ u hx
  have deadline' := cost.2
  simp only [eq,opKey] at deadline'
  unfold rawCostAt
  simp only [eq,Core.snapshot]
  constructor
  · rw [finish_touched]
    exacts [cover,rep,hs]
  · intro j hj
    have lt : j<G*S := by simpa [prefixes_count] using hj
    have laws := raw_laws P bld hb H hm hs hH ω _ _ _ _ rep native room k j lt
    constructor
    · intro bj
      change ((rawRead (S:=S) P H k ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2 t (snap ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 H t hm j lt)).eval ω).1.isSome
      rw [laws.2.2.2.2]
      by_cases passed : G ≤ j+1
      · exact (native k _ (min_le_left ..)).2 (min_eq_left passed)
      · exact deadline' trivial (min G (j+1)) (min_le_left ..) (by omega)
    · intro noins unmarked wait
      have condition : k ∉ keys ((stateAt T σ i)).base ∨ ((stateAt T σ i)).base.lookup k=(liveBefore σ i).lookup k := by
        by_cases hk : k ∈ keys ((stateAt T σ i)).base
        · right
          have alive : k ∉ ((stateAt T σ i)).deleted := fun dz => unmarked (Finset.mem_inter.mpr ⟨dz,hk⟩)
          simpa [value,noins,rawFiltered,alive] using agree k
        · exact Or.inl hk
      have X : staticCharge (G*S) (stateAt T σ i) (liveBefore σ i) (.query k) ω = archScan (G*S) ((stateAt T σ i)).base k ω := by
        simp [staticCharge,NeZero.pos (G*S),condition]
      rw [X,one_mul] at wait
      apply laws.2.2.2.1
      exact (Nat.div_lt_iff_lt_mul hH).mp (by omega : archScan (G*S) ((stateAt T σ i)).base k ω / H < j+1) |>.le
end Prefixes



section Updates
variable {G S b : ℕ} [NeZero G] [NeZero (G*S)] (P : Buffer G w b)
    (bld : LiveSet w → Draw w (Memory (G*S) w 6))
    (N H T cap B : ℕ) (hm : 0<slots G S) (hs : 0<S) (hcap : cap+1≤B)
variable (σ : List (Op w)) (ω : Omega w) (i : Fin σ.length)

include hs hcap in
private theorem update_cover (rep : Rep ω (stateAt T σ i) (P.before T cap ω σ i) ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2)
    (native : nativeAt P T cap σ ω i)
    (agree : ∀ k, value (stateAt T σ i) k = (liveBefore σ i).lookup k)
    (disj : ∀ k ∈ keys ((stateAt T σ i)).base, ((stateAt T σ i)).inserted k ≠ none → k ∈ ((stateAt T σ i)).deleted)
    (legal : OpAdmissible (liveBefore σ i) σ[i]) (room : (insert (opKey σ[i]) (records (stateAt T σ i))).card<G)
    (same : rebuildEpoch T σ i=rebuildEpoch T σ (i.val+1)) (nonquery : ∀ k, σ[i] ≠ .query k)
    (u β : ℕ) (cost : nativeCost P T cap σ ω i u β) : rawCostAt (core P bld N H cap hm) H hm T B σ ω i 0 u β 1 := by
  let op := σ[i]
  let k := opKey op
  let t := home (G*S) ω k
  let J := deadline G S H 1 (stateAt T σ i) (liveBefore σ i) op ω
  let o := (((core P bld N H cap hm)).update op ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2).eval B ω ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1
  let s := (P.ordinary op ((P.before T cap ω σ i)).2).eval cap ω ((P.before T cap ω σ i)).1
  have old (x : Key w) (eq : op=.delete x) : s.answer = ((stateAt T σ i)).inserted x := by
    change ((P.ordinary op ((P.before T cap ω σ i)).2).eval cap ω ((P.before T cap ω σ i)).1).answer = _
    rw [eq]
    exact native.2 x eq
  have sub := (update_run P bld N H cap B hm hs hcap ω (stateAt T σ i) _ _ _ _ rep op legal agree disj old room).2
  have covers : Covered G S t 0 u (s.touched.image (addr hm)) := native_cover hm hs ω k _ u cost.1
  have dj : descriptorDistance G (records (stateAt T σ i)) k ω ≤ J := by
    dsimp only [J,deadline,k]; rw [one_mul]; exact (Nat.le_add_left _ _).trans (Nat.le_succ _)
  have bound := extend_cover H hm t u J _ dj _ _ covers sub
  have crit : ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).1/T=(((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).1+op.rebuildWords)/T := by
    rw [before_volume _ _ _ _ _ _ i.isLt.le]
    unfold rebuildEpoch at same
    rw [eqnext σ i] at same
    exact same
  have eqout : (step (((core P bld N H cap hm).tables H).kernels H hm) T B ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).1 ω op ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2).touched=o.touched := by
    rw [step,if_pos crit]
    change ((((((core P bld N H cap hm).tables H).kernels H hm)).ordinary op ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2).eval B ω ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1).touched =
      ((((core P bld N H cap hm)).update op ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2).eval B ω ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1).touched
    cases e : op with
    | query z => exact (nonquery z e).elim
    | insert z v => rfl
    | delete z => rfl
  have small : t < G*S := by rw [show t = (canonical (G*S) (ω (0,k))).val from home_eq ω k]; exact Fin.isLt _
  have sol : ∃ x < G*S, Covered G S x (0+(J+1)*H) (u+J+1)
      (step (((core P bld N H cap hm).tables H).kernels H hm) T B ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).1 ω op ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.1 ((before (((core P bld N H cap hm).tables H).kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i)).2.2).touched := ⟨t,small,eqout ▸ bound⟩
  unfold rawCostAt
  cases e : σ[i] with
  | query z => exact (nonquery z e).elim
  | delete z => simpa only [J,op,e] using sol
  | insert z v => simpa only [J,op,e] using sol
end Updates

private theorem rescale (s : LiveSet w) (op : Op w) (ε δ : ℝ) :
    (1/ε) * budget 1 δ s op = budget ε δ s op := by
  cases op with
  | insert k v => simp [budget,div_eq_mul_inv,mul_comm]
  | query k => cases e : s.lookup k <;> simp [budget,e,div_eq_mul_inv,mul_comm]
  | delete k => cases e : s.lookup k <;> simp [budget,e,div_eq_mul_inv,mul_comm]

private theorem transfer_cost {N : ℕ} {ε δ : ℝ} (he : 0<ε) (half : ε<1/2)
    (A : ℝ≥0) (σ : List (Op w)) (I : Finset (Fin σ.length))
    (s : Fin σ.length → Finset (Key w)) (u β : Fin σ.length → Omega w → ℕ)
    (av : (∫⁻ ω, ∑ i ∈ I, ((u i ω + β i ω + 1 : ℕ) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
      (A : ℝ≥0∞)*∑ i ∈ I, ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i])) :
    (∫⁻ ω, ∑ i ∈ I, (goodCharge N (s i) ω (0+1+⌈1/ε⌉₊*(u i ω+β i ω+1)) : ℝ≥0∞)
      ∂(omegaMeasure w)) ≤ ((3*A : ℝ≥0) : ℝ≥0∞)*∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  let H := ⌈1/ε⌉₊
  let factor := ENNReal.ofReal (1/ε)
  have hu : (1:ℝ) ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
  have hh := Nat.ceil_lt_add_one (a:=1/ε) (by positivity)
  have scale : ((1+H : ℕ) : ℝ≥0∞) ≤ 3*factor := by
    have rel : (1:ℝ)+(H:ℝ) ≤ 3*(1/ε) := by dsimp only [H]; linarith
    simpa [factor,ENNReal.ofReal_add,ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal rel
  have point (ω : Omega w) (i : Fin σ.length) :
      (goodCharge N (s i) ω (0+1+H*(u i ω+β i ω+1)) : ℝ≥0∞) ≤
        (3*factor)*((u i ω+β i ω+1 : ℕ) : ℝ≥0∞) := by
    have hn : goodCharge N (s i) ω (0+1+H*(u i ω+β i ω+1)) ≤ (1+H)*(u i ω+β i ω+1) := by
      unfold goodCharge
      split <;> simp [Nat.add_mul] <;> omega
    exact (show (_ : ℝ≥0∞) ≤ (((1+H)*(u i ω+β i ω+1) : ℕ) : ℝ≥0∞) by exact_mod_cast hn).trans
      (by rw [Nat.cast_mul]; exact mul_le_mul_left scale _)
  have budgetEq (i : Fin σ.length) : factor*ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i]) =
      ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
    rw [←rescale (liveBefore σ i) σ[i] ε δ,ENNReal.ofReal_mul (by positivity : 0 ≤ 1/ε)]
  calc
    _ ≤ ∫⁻ ω, (3*factor) * ∑ i ∈ I, ((u i ω + β i ω + 1 : ℕ) : ℝ≥0∞) ∂(omegaMeasure w) := by
      apply lintegral_mono; intro ω
      dsimp only
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => point ω i)
    _ = (3*factor)*_ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    _ ≤ (3*factor) * ((A:ℝ≥0∞)*_) := mul_le_mul_right av _
    _ = ((3*A : ℝ≥0) : ℝ≥0∞)*∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
      simp only [ENNReal.coe_mul,ENNReal.coe_ofNat]
      rw [show (3*factor)*((A:ℝ≥0∞)*∑ i ∈ I, ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i])) =
        (3*(A:ℝ≥0∞))*(factor*∑ i ∈ I, ENNReal.ofReal (budget 1 δ (liveBefore σ i) σ[i])) by ring,
        Finset.mul_sum]
      simp only [budgetEq]

private theorem width {cw N w : ℕ} (n : 1 < N)
    (hw : ((cw+4 : ℕ) : ℝ)*Real.logb 2 N ≤ w) :
    (cw : ℝ)*Real.logb 2 N ≤ w ∧ 0 < w ∧ N*N*N < 2^w := by
  have nr : (1:ℝ) < N := by exact_mod_cast n
  have lg := Real.logb_pos (by norm_num : (1:ℝ)<2) nr
  push_cast at hw
  have a : (cw:ℝ)*Real.logb 2 N ≤ w := by nlinarith
  have pw : 0 < (w:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg cw : (0:ℝ)≤cw) lg.le]
  have small : Real.logb 2 ((N:ℝ)^3) < w := by
    rw [Real.logb_pow]
    norm_num
    nlinarith [mul_nonneg (Nat.cast_nonneg cw : (0:ℝ)≤cw) lg.le]
  have bound := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity : 0<(N:ℝ)^3)).mp small
  rw [Real.rpow_natCast] at bound
  exact ⟨a,by exact_mod_cast pw,by simpa [pow_succ] using (show N^3 < 2^w by exact_mod_cast bound)⟩


end WindowReplay
open WindowReplay

theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg F : ℕ, 4096 ≤ L ∧ 1 ≤ F ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, ∀ powG : (∃ k : ℕ, G = 2^k), 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        letI : NeZero G := ⟨by obtain ⟨k,rfl⟩ := powG; positivity⟩
        ∃ C : Core G S w b,
          let hm : 0 < slots G S := by
            unfold slots
            obtain ⟨k,rfl⟩ := powG
            positivity
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, ∀ k : Key w, σ[i] = .query k →
              rawAt C ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i k) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u β : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) →
                    rawCostAt C ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i
                      (a i ω) (u i ω) (β i ω)
                      F) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i).base) ω
                    (a i ω + 1 + ⌈1/ε⌉₊ * (u i ω + β i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  intro δ hd
  obtain ⟨A,cw,b,cg,low⟩ := three_lane_low_load δ hd
  refine ⟨3*A,4096,cw+4,b+4,cg+1,1,le_rfl,le_rfl,?_⟩
  intro N hN ε he half large w hw G S pow hs groups _ slotsN density
  letI : NeZero G := ⟨by obtain ⟨j,rfl⟩ := pow; positivity⟩
  letI : NeZero (G*S) := ⟨(Nat.mul_pos (NeZero.pos G) hs).ne'⟩
  have hm : 0<slots G S := Nat.mul_pos (NeZero.pos G) (by omega : 0<S+4)
  let T := ⌈ε*N/4096⌉₊
  let H := ⌈1/ε⌉₊
  let cap := globalAllowance N cg
  let B := globalAllowance N (cg+1)
  have ht : 0<T := Nat.ceil_pos.mpr (by positivity)
  have hH : 0<H := Nat.ceil_pos.mpr (by positivity)
  have hcap : cap+1≤B := by
    dsimp [cap,B,globalAllowance]; rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity : 0 < (Nat.clog 2 N+1)^2)) _
  have gn : G≤N := (Nat.le_mul_of_pos_right G (by omega : 0<S+4)).trans slotsN
  have n : 1<N := by
    by_contra! fail
    have eq : N=1 := by omega
    rw [eq,Nat.cast_one,mul_one] at large; norm_num at large; linarith
  obtain ⟨wc,wp,capacity⟩ := width n hw
  obtain ⟨P,impl⟩ := low N hN w wc G pow gn T ht groups
  obtain ⟨bld,hb⟩ := choose_build (m:=G*S) (w:=w)
  refine ⟨core P bld N H cap hm,?_⟩
  dsimp only
  intro σ hv
  obtain ⟨images,costs⟩ := impl ε he half σ hv
  have seedOK (i : Fin σ.length) : let s := (stateAt T σ i).base
      Set.InjOn (fingerprint (seedFor (keys s))) (keys s : Set _) := by
    let s := (stateAt T σ i).base
    have size := (reference (T:=T) half σ hv i i.isLt.le).2.2
    have vn : s.volume ≤ N := by
      exact_mod_cast (show (s.volume:ℝ) ≤ N by
        change (s.volume:ℝ) ≤ _ at size
        nlinarith [mul_nonneg he.le (Nat.cast_nonneg N)])
    obtain ⟨sz,lens⟩ := counts s
    exact resident_perfect_seed (n:=N) wp _ (fun k hk => (lens k hk).trans vn)
      ((Nat.mul_le_mul_right N (Nat.mul_le_mul (sz.trans vn) (sz.trans vn))).trans_lt capacity)
  constructor
  · filter_upwards [images] with ω physical
    intro i k _
    have rep := replay P bld hb N H T cap B hm hs hH hcap he half density ht groups σ hv ω physical seedOK i i.isLt.le
    have ctx := reference (T:=T) half σ hv i i.isLt.le
    exact query_raw P bld hb N H T cap B hm hs hH σ ω i rep (physical i).1
      (capacity_of N he density _ ctx.2.2) k (record_room half σ hv ht groups i k)
  · intro e mass
    obtain ⟨u,β,cost,av⟩ := costs e mass
    refine ⟨fun _ _ => 0,u,β,?_,transfer_cost he half A σ _ _ u β av⟩
    filter_upwards [images,cost] with ω physical bound
    intro i hi _
    have rep := replay P bld hb N H T cap B hm hs hH hcap he half density ht groups σ hv ω physical seedOK i i.isLt.le
    have ctx := reference (T:=T) half σ hv i i.isLt.le
    by_cases isQuery : ∃ k, σ[i]=.query k
    · obtain ⟨k,eq⟩ := isQuery
      exact query_deadlines P bld hb N H T cap B hm hs hH σ ω i rep (physical i).1
        (capacity_of N he density _ ctx.2.2) ctx.1 k eq _ _ (bound i hi)
    · have ordinary := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      exact update_cover P bld N H T cap B hm hs hcap σ ω i rep (physical i) ctx.1 ctx.2.1
        (hv i i.isLt).1 (record_room half σ hv ht groups i _) ordinary
        (fun k eq => isQuery ⟨k,eq⟩) _ _ (bound i hi)

