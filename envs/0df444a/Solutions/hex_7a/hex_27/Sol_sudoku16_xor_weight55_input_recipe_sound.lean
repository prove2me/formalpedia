-- Prove2me | solution 1 for sudoku16_xor_weight55_input_recipe_sound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:53:39.112654+00:00
-- url     : https://prove2.me/submissions/f53bf8ae-ec09-4140-8973-a3bd9729461c

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Mathlib.Tactic.IntervalCases
open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Incidence Xor84PublicCases.Xor84ShortPanel
open Weight55CNF
namespace ReplayGeom
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem allPairs : ∀ j : Pair, j ∈ pairs := by decide
theorem allCells : ∀ t : Cell, t ∈ cells := by decide
theorem subsets_mem {u : Finset Pair} {n : Nat} : u.card = n → u ∈ subsets n := by
  intro h
  let l := pairs.filter fun j => decide (j ∈ u)
  have eq : l.toFinset = u := by ext j; simp [l, allPairs]
  have sub : l.Sublist pairs := List.filter_sublist
  exact List.mem_map.mpr ⟨l, List.mem_sublistsLen.mpr ⟨sub, by
    rw [← List.toFinset_card_of_nodup (sub.nodup (by decide)), eq, h]⟩, eq⟩

theorem keep {c : List Int} {xs : List (List Int)} (h : c ∈ xs) : c ∈ unique xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [unique]
    split
    next eq =>
      apply ih
      rcases List.mem_cons.mp h with rfl|other
      · cases xs <;> simp_all
      · exact other
    next ne =>
      rcases List.mem_cons.mp h with rfl|other
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih other)

private theorem literalIndex (b : Bool) (p : Cell) : literal (dimacsLit b p) = (idx p, b) := by
  cases b
  · change (((-((idx p : Int) + 1)).natAbs - 1, decide (0 < -((idx p : Int) + 1))) : Nat × Bool) = _
    rw [Int.natAbs_neg]
    simp [Int.natAbs_add_of_nonneg]
  · simp [literal, dimacsLit, Int.natAbs_add_of_nonneg]

theorem rawHit {a} (h : formula.Sat a) (r : Raw) (hr : r ∈ clauses edges) :
    ∃ p ∈ r.2, selectedBit a p = r.1 := by
  by_cases trivial : ∃ p ∈ r.2, outer p = anchor ∧ canonical.testBit (pairIndex (inner p)) = r.1
  · obtain ⟨p,hp,hk,bit⟩ := trivial
    exact ⟨p,hp,by simp [selectedBit,hk,bit]⟩
  let l := ((r.2.filter fun p => outer p ≠ anchor).image (dimacsLit r.1)).sort (· ≤ ·)
  have inDimacs : l ∈ dimacs := keep (List.mem_mergeSort.mpr (List.mem_filterMap.mpr
    ⟨r, hr, by simp [pack, trivial, l]⟩))
  unfold Std.Sat.CNF.Sat Std.Sat.CNF.eval formula at h
  rw [List.all_toArray] at h
  have yes := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨l, inDimacs, rfl⟩)
  obtain ⟨v, hv, bit⟩ := List.any_eq_true.mp yes
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hi)
  obtain ⟨mem,free⟩ := Finset.mem_filter.mp hp
  exact ⟨p,mem,by simpa [literalIndex,selectedBit,free] using bit⟩

theorem changeHit {a} (h : formula.Sat a) (m : Nat) (t : Cell)
    (hm : m ∈ shortMasks) (ht : retained m t = true) :
    ∃ p ∈ support m t, selectedBit a p = true := by
  apply rawHit h (true, support m t)
  apply List.mem_append.mpr ∘ Or.inl
  refine List.mem_map.mpr ⟨_,List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨m,hm,?_⟩),rfl⟩
  exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨allCells t,ht⟩,rfl⟩

theorem capacity {a} (h : formula.Sat a) {k : Pair} (hk : k ≠ anchor) :
    (rows a k).card ≤ cap k := by
  by_contra! big
  obtain ⟨u, us, sz⟩ := Finset.exists_subset_card_eq (s := rows a k) (n := cap k + 1) (by omega)
  have hi : (false, liftPanel k u) ∈ clauses edges := by
    apply List.mem_append.mpr ∘ Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_filter.mpr ⟨allPairs k, by simpa using hk⟩, List.mem_map.mpr ⟨u, ?_, rfl⟩⟩
    exact List.mem_append.mpr (.inl (subsets_mem sz))
  obtain ⟨p,hp,no⟩ := rawHit h _ hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
  have yes := (Finset.mem_filter.mp (us hj)).2
  simp_all
end ReplayGeom
open ReplayPanel
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem allListed : catalogue.all (fun w => shapes.contains w) = true := by decide +kernel
open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Incidence Xor84PublicCases.Xor84ShortPanel
open Weight55CNF ReplayGeom ReplayPanel
namespace Input55
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def LocalHits (a : Nat → Bool) (k : Pair) := ∀ e ∈ trades, ∃ j ∈ rows a k, e.testBit (pairIndex j) = true

theorem localHit {a} (h : formula.Sat a) (m : Nat) (t : Cell) (k : Pair) (e : Nat)
    (hm : m ∈ shortMasks) (ht : retained m t = true)
    (projection : ∀ p : Cell, m.testBit (idx (shift p t)) = true →
      outer p = k ∧ e.testBit (pairIndex (inner p)) = true) :
    ∃ j ∈ rows a k, e.testBit (pairIndex j) = true := by
  obtain ⟨p, hp, yes⟩ := changeHit h m t hm ht
  obtain ⟨key,bit⟩ := projection p (Finset.mem_filter.mp hp).2
  refine ⟨inner p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,bit⟩
  have eq : slot true (outer p) (inner p) = p := rfl
  rw [← key,eq]
  exact yes

theorem wordBit (l : List Pair) (j : Pair) (hj : j ∈ l) : (word l).testBit (pairIndex j) = true := by
  induction l with
  | nil => simp at hj
  | cons x xs ih =>
    rcases List.mem_cons.mp hj with rfl|tail
    · simp [word,Nat.testBit_or]
    · simp [word,Nat.testBit_or,ih tail]

theorem shapeOf {a k} (hits : LocalHits a k) (hc : (rows a k).card ≤ 5) :
    ∃ w ∈ shapes, ∀ j ∈ rows a k, w.testBit (pairIndex j) = true := by
  obtain ⟨y, sub, card⟩ := Finset.exists_superset_card_eq hc (by decide)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (subsets_mem card)
  have onBoard (j) (hj : j ∈ rows a k) := wordBit l j (List.mem_toFinset.mp (sub hj))
  have hlaw : legal (word l) = true := by
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨j, sel, he⟩ := hits e he
    have b : ((word l) &&& e).testBit (pairIndex j) = true := by
      simp [Nat.testBit_and,he,onBoard j sel]
    apply bne_iff_ne.mpr
    intro bad
    rw [bad] at b
    simp at b
  refine ⟨word l,?_,onBoard⟩
  have inList : word l ∈ catalogue := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,hl,rfl⟩,hlaw⟩
  simpa using List.all_eq_true.mp allListed _ inList

theorem large {a} (h : formula.Sat a) (k : Pair) (u : Nat) (hk : k ≠ anchor)
    (excess : cap k < (pattern u).card) : missingFor u (rows a k) :=
  fun sub => (Nat.not_lt_of_ge ((Finset.card_le_card sub).trans (capacity h hk))) excess

theorem small {a k} (model : ∃ w ∈ shapes, ∀ j ∈ rows a k, w.testBit (pairIndex j) = true)
    (u : Nat) (hu : u < 65536) (no : excluded u = true) : missingFor u (rows a k) := by
  intro sub
  obtain ⟨w,hw,cover⟩ := model
  have ne : (u &&& w) ≠ u := by simpa using List.all_eq_true.mp no w hw
  apply ne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases eq : u.testBit i with
  | false => simp
  | true =>
    have lt : i < 16 := by
      by_contra! high
      have lo := Nat.ge_two_pow_of_testBit eq
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) high
      omega
    let j : Pair := (⟨i/4, by omega⟩,⟨i%4, by omega⟩)
    have ix : pairIndex j = i := by simp [pairIndex,j]; omega
    have hj : j ∈ pattern u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [ix] using eq⟩
    simpa [ix] using cover j (sub hj)

theorem positive {a} (h : formula.Sat a) (m : Nat) (t : Cell) (c : Nat)
    (hm : m ∈ shortMasks) (ht : retained m t = true)
    (check : ∀ p : Cell, m.testBit (idx (shift p t)) = true →
      if outer p = anchor then canonical.testBit (pairIndex (inner p)) = false
      else c.testBit (2 * idx p) = true) : FastRUP.Sat a c := by
  obtain ⟨p,hp,yes⟩ := changeHit h m t hm ht
  have test := check p (Finset.mem_filter.mp hp).2
  by_cases key : outer p = anchor
  · simp [selectedBit,key] at yes
    simp [key,yes] at test
  · exact ⟨2*idx p,by simpa [key] using test,by simpa [FastRUP.holds,selectedBit,key] using yes⟩

theorem negative {a k u} (missing : missingFor u (rows a k)) (hk : k ≠ anchor) (c : Nat)
    (check : ∀ j : Pair, u.testBit (pairIndex j) = true →
      c.testBit (2*idx (slot true k j)+1) = true) : FastRUP.Sat a c := by
  obtain ⟨j,hj,out⟩ := Finset.not_subset.mp missing
  refine ⟨2*idx (slot true k j)+1,check j (Finset.mem_filter.mp hj).2,?_⟩
  have off : a (idx (slot true k j)) = false := by
    simpa [rows,selectedBit,outer,slot,hk] using out
  simp [FastRUP.holds,off,Nat.add_div]

private theorem unpackCell : ∀ p : Cell, cell (idx p) = p := by decide
private theorem undo (p t : Cell) : shift (shift p t) t = p := by
  have xx : ∀ x y : Q, xor4 (xor4 x y) y = x := by decide
  rcases p with ⟨a,b,c,d⟩
  simp [shift, xx]

def Seed (m : Nat) (z : List Nat) :=
  m ∈ shortMasks ∧ ∀ p : Cell, m.testBit (idx p) = true → idx p ∈ z

theorem project {m z} (hs : Seed m z) (t : Cell) (P : Cell → Prop)
    (test : ∀ i ∈ z, P (shift (cell i) t)) :
    ∀ p : Cell, m.testBit (idx (shift p t)) = true → P p := by
  intro p bit
  simpa [unpackCell,undo] using test _ (hs.2 _ bit)

abbrev forLocal (k e : Nat) (p : Cell) := outer p = key k ∧ e.testBit (pairIndex (inner p)) = true

theorem pos' {m z} (hs : Seed m z) (t c : Nat)
    (ht : retained m (cell t) = true)
    (test : z.all (fun i => decide (forPos c (shift (cell i) (cell t)))) = true)
    (a : Nat → Bool) (h : formula.Sat a) : FastRUP.Sat a c :=
  positive h m (cell t) c hs.1 ht
    (project hs _ _ (fun i hi => of_decide_eq_true (List.all_eq_true.mp test i hi)))

theorem local' {m z} (hs : Seed m z) (t k e : Nat)
    (ht : retained m (cell t) = true)
    (test : z.all (fun i => decide (forLocal k e (shift (cell i) (cell t)))) = true)
    (a : Nat → Bool) (h : formula.Sat a) :
    ∃ j ∈ rows a (key k), e.testBit (pairIndex j) = true :=
  localHit h m (cell t) (key k) e hs.1 ht
    (project hs _ _ (fun i hi => of_decide_eq_true (List.all_eq_true.mp test i hi)))

def HasShape (a : Nat → Bool) (k : Nat) := ∃ w ∈ shapes, ∀ j ∈ rows a (key k), w.testBit (pairIndex j) = true
theorem excess' (k u c : Nat) (free : keyFree k = true) (over : isExcess k u = true)
    (check : negCheck k u c = true) (a : Nat → Bool) (h : formula.Sat a) : FastRUP.Sat a c :=
  negative (large h _ u (of_decide_eq_true free) (of_decide_eq_true over)) (of_decide_eq_true free) c (of_decide_eq_true check)

theorem forbidden' (k u c : Nat) (free : keyFree k = true) (lim : decide (u < 65536) = true)
    (ban : excluded u = true) (check : negCheck k u c = true) (a : Nat → Bool)
    (sh : HasShape a k) : FastRUP.Sat a c :=
  negative (small sh u (of_decide_eq_true lim) ban) (of_decide_eq_true free) c (of_decide_eq_true check)

end Input55
open Input55 Weight55CNF ReplayPanel
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace RUPSeeds
def mask0 : Nat := 0x30000000000000003
def zs0 : List Nat := [0, 1, 64, 65]
theorem seed0 : Seed mask0 zs0 := by constructor <;> decide +kernel
def mask1 : Nat := 0x500000000000000000000000000000005
def zs1 : List Nat := [0, 2, 128, 130]
theorem seed1 : Seed mask1 zs1 := by constructor <;> decide +kernel
def mask2 : Nat := 0x9000000000000000000000000000000000000000000000009
def zs2 : List Nat := [0, 3, 192, 195]
theorem seed2 : Seed mask2 zs2 := by constructor <;> decide +kernel
def mask3 : Nat := 0x110011
def zs3 : List Nat := [0, 4, 16, 20]
theorem seed3 : Seed mask3 zs3 := by constructor <;> decide +kernel
def mask4 : Nat := 0x10100000101
def zs4 : List Nat := [0, 8, 32, 40]
theorem seed4 : Seed mask4 zs4 := by constructor <;> decide +kernel
def mask5 : Nat := 0x1001000000001001
def zs5 : List Nat := [0, 12, 48, 60]
theorem seed5 : Seed mask5 zs5 := by constructor <;> decide +kernel
def mask6 : Nat := 0x2100120000000000120021
def zs6 : List Nat := [0, 5, 17, 20, 65, 68, 80, 85]
theorem seed6 : Seed mask6 zs6 := by constructor <;> decide +kernel
def mask7 : Nat := 0x41001400000000000000000000000000140041
def zs7 : List Nat := [0, 6, 18, 20, 130, 132, 144, 150]
theorem seed7 : Seed mask7 zs7 := by constructor <;> decide +kernel
def mask8 : Nat := 0x810018000000000000000000000000000000000000000000180081
def zs8 : List Nat := [0, 7, 19, 20, 195, 196, 208, 215]
theorem seed8 : Seed mask8 zs8 := by constructor <;> decide +kernel
def mask9 : Nat := 0x201000001020000010200000201
def zs9 : List Nat := [0, 9, 33, 40, 65, 72, 96, 105]
theorem seed9 : Seed mask9 zs9 := by constructor <;> decide +kernel
def mask10 : Nat := 0x4010000010400000000000000000000010400000401
def zs10 : List Nat := [0, 10, 34, 40, 130, 136, 160, 170]
theorem seed10 : Seed mask10 zs10 := by constructor <;> decide +kernel
def mask11 : Nat := 0x80100000108000000000000000000000000000000000000010800000801
def zs11 : List Nat := [0, 11, 35, 40, 195, 200, 224, 235]
theorem seed11 : Seed mask11 zs11 := by constructor <;> decide +kernel
def mask12 : Nat := 0x20010000000010021002000000002001
def zs12 : List Nat := [0, 13, 49, 60, 65, 76, 112, 125]
theorem seed12 : Seed mask12 zs12 := by constructor <;> decide +kernel
def mask13 : Nat := 0x400100000000100400000000000000001004000000004001
def zs13 : List Nat := [0, 14, 50, 60, 130, 140, 176, 190]
theorem seed13 : Seed mask13 zs13 := by constructor <;> decide +kernel
def mask14 : Nat := 0x8001000000001008000000000000000000000000000000001008000000008001
def zs14 : List Nat := [0, 15, 51, 60, 195, 204, 240, 255]
theorem seed14 : Seed mask14 zs14 := by constructor <;> decide +kernel
def mask15 : Nat := 0xb000000000000000e000000000000000d0000000000000007
def zs15 : List Nat := [0, 1, 2, 64, 66, 67, 129, 130, 131, 192, 193, 195]
theorem seed15 : Seed mask15 zs15 := by constructor <;> decide +kernel
def mask16 : Nat := 0xd000000000000000b000000000000000e0000000000000007
def zs16 : List Nat := [0, 1, 2, 65, 66, 67, 128, 129, 131, 192, 194, 195]
theorem seed16 : Seed mask16 zs16 := by constructor <;> decide +kernel
def mask17 : Nat := 0x3100320000000000230013
def zs17 : List Nat := [0, 1, 4, 16, 17, 21, 65, 68, 69, 80, 84, 85]
theorem seed17 : Seed mask17 zs17 := by constructor <;> decide +kernel
def mask18 : Nat := 0x301000003020000020300000103
def zs18 : List Nat := [0, 1, 8, 32, 33, 41, 65, 72, 73, 96, 104, 105]
theorem seed18 : Seed mask18 zs18 := by constructor <;> decide +kernel
def mask19 : Nat := 0x30010000000030022003000000001003
def zs19 : List Nat := [0, 1, 12, 48, 49, 61, 65, 76, 77, 112, 124, 125]
theorem seed19 : Seed mask19 zs19 := by constructor <;> decide +kernel
def mask20 : Nat := 0x51005400000000000000000000000000450015
def zs20 : List Nat := [0, 2, 4, 16, 18, 22, 130, 132, 134, 144, 148, 150]
theorem seed20 : Seed mask20 zs20 := by constructor <;> decide +kernel
def mask21 : Nat := 0x5010000050400000000000000000000040500000105
def zs21 : List Nat := [0, 2, 8, 32, 34, 42, 130, 136, 138, 160, 168, 170]
theorem seed21 : Seed mask21 zs21 := by constructor <;> decide +kernel
def mask22 : Nat := 0x500100000000500400000000000000004005000000001005
def zs22 : List Nat := [0, 2, 12, 48, 50, 62, 130, 140, 142, 176, 188, 190]
theorem seed22 : Seed mask22 zs22 := by constructor <;> decide +kernel
def mask23 : Nat := 0x910098000000000000000000000000000000000000000000890019
def zs23 : List Nat := [0, 3, 4, 16, 19, 23, 195, 196, 199, 208, 212, 215]
theorem seed23 : Seed mask23 zs23 := by constructor <;> decide +kernel
def mask24 : Nat := 0x90100000908000000000000000000000000000000000000080900000109
def zs24 : List Nat := [0, 3, 8, 32, 35, 43, 195, 200, 203, 224, 232, 235]
theorem seed24 : Seed mask24 zs24 := by constructor <;> decide +kernel
def mask25 : Nat := 0x9001000000009008000000000000000000000000000000008009000000001009
def zs25 : List Nat := [0, 3, 12, 48, 51, 63, 195, 204, 207, 240, 252, 255]
theorem seed25 : Seed mask25 zs25 := by constructor <;> decide +kernel
def mask26 : Nat := 0x1011111011010111
def zs26 : List Nat := [0, 4, 8, 16, 24, 28, 36, 40, 44, 48, 52, 60]
theorem seed26 : Seed mask26 zs26 := by constructor <;> decide +kernel
def mask27 : Nat := 0x1101101111100111
def zs27 : List Nat := [0, 4, 8, 20, 24, 28, 32, 36, 44, 48, 56, 60]
theorem seed27 : Seed mask27 zs27 := by constructor <;> decide +kernel
end RUPSeeds
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape1 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 1 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 1 1 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 9 1 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 1 1 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 21 1 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 17 1 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 5 1 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 33 1 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 17 1 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 5 1 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 5 1 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 9 1 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 1 1 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 21 1 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 13 1 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 1 1 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 41 1 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 13 1 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 1 1 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 5 1 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 9 1 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 1) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape3 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 3 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 3 3 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 11 3 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 3 3 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 23 3 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 19 3 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 7 3 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 35 3 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 19 3 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 7 3 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 7 3 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 11 3 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 3 3 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 23 3 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 15 3 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 3 3 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 43 3 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 15 3 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 3 3 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 7 3 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 11 3 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 3) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape4 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 4 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 64 4 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 72 4 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 64 4 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 84 4 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 80 4 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 68 4 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 96 4 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 80 4 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 68 4 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 68 4 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 72 4 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 64 4 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 84 4 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 76 4 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 64 4 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 104 4 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 76 4 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 64 4 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 68 4 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 72 4 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 4) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape6 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 6 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 66 6 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 74 6 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 66 6 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 86 6 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 82 6 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 70 6 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 98 6 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 82 6 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 70 6 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 70 6 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 74 6 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 66 6 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 86 6 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 78 6 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 66 6 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 106 6 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 78 6 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 66 6 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 70 6 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 74 6 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 6) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape7 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 7 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 67 7 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 75 7 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 67 7 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 87 7 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 83 7 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 71 7 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 99 7 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 83 7 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 71 7 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 71 7 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 75 7 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 67 7 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 87 7 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 79 7 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 67 7 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 107 7 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 79 7 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 67 7 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 71 7 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 75 7 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 7) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape8 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 8 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 128 8 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 136 8 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 128 8 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 148 8 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 144 8 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 132 8 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 160 8 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 144 8 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 132 8 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 132 8 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 136 8 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 128 8 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 148 8 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 140 8 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 128 8 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 168 8 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 140 8 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 128 8 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 132 8 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 136 8 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 8) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape9 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 9 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 129 9 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 137 9 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 129 9 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 149 9 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 145 9 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 133 9 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 161 9 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 145 9 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 133 9 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 133 9 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 137 9 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 129 9 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 149 9 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 141 9 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 129 9 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 169 9 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 141 9 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 129 9 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 133 9 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 137 9 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 9) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape10 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 10 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 130 10 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 138 10 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 130 10 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 150 10 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 146 10 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 134 10 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 162 10 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 146 10 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 134 10 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 134 10 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 138 10 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 130 10 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 150 10 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 142 10 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 130 10 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 170 10 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 142 10 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 130 10 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 134 10 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 138 10 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 10) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape11 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 11 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 131 11 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 139 11 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 131 11 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 151 11 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 147 11 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 135 11 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 163 11 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 147 11 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 135 11 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 135 11 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 139 11 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 131 11 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 151 11 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 143 11 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 131 11 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 171 11 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 143 11 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 131 11 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 135 11 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 139 11 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 11) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape12 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 12 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 192 12 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 200 12 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 192 12 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 212 12 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 208 12 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 196 12 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 224 12 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 208 12 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 196 12 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 196 12 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 200 12 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 192 12 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 212 12 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 204 12 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 192 12 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 232 12 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 204 12 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 192 12 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 196 12 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 200 12 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 12) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape13 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 13 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 193 13 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 201 13 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 193 13 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 213 13 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 209 13 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 197 13 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 225 13 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 209 13 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 197 13 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 197 13 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 201 13 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 193 13 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 213 13 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 205 13 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 193 13 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 233 13 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 205 13 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 193 13 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 197 13 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 201 13 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 13) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape14 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 14 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 194 14 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 202 14 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 194 14 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 214 14 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 210 14 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 198 14 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 226 14 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 210 14 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 198 14 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 198 14 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 202 14 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 194 14 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 214 14 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 206 14 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 194 14 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 234 14 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 206 14 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 194 14 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 198 14 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 202 14 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 14) (by decide +kernel)
open Input55 Weight55CNF ReplayPanel RUPSeeds
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem shape15 (a : Nat → Bool) (h : formula.Sat a) : HasShape a 15 := by
  apply shapeOf
  · intro e he
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local' seed3 195 15 51 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 203 15 204 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 195 15 1285 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 215 15 1632 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 211 15 2448 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 199 15 2570 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 227 15 13056 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 211 15 20560 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 199 15 24582 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 199 15 32235 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 203 15 32445 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed5 195 15 36873 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed4 215 15 41120 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 207 15 48510 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 195 15 48855 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed3 235 15 52224 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 207 15 55230 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 195 15 56295 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed27 199 15 59355 (by decide +kernel) (by decide +kernel) a h
    · exact local' seed26 203 15 60285 (by decide +kernel) (by decide +kernel) a h
  · exact ReplayGeom.capacity h (k := key 15) (by decide +kernel)

open Input55 Xor55Public FastRUP
private theorem seedOk (k : Nat) (h : k < 28) : Seed (mask k) (zs k) := by
  interval_cases k
  · exact RUPSeeds.seed0
  · exact RUPSeeds.seed1
  · exact RUPSeeds.seed2
  · exact RUPSeeds.seed3
  · exact RUPSeeds.seed4
  · exact RUPSeeds.seed5
  · exact RUPSeeds.seed6
  · exact RUPSeeds.seed7
  · exact RUPSeeds.seed8
  · exact RUPSeeds.seed9
  · exact RUPSeeds.seed10
  · exact RUPSeeds.seed11
  · exact RUPSeeds.seed12
  · exact RUPSeeds.seed13
  · exact RUPSeeds.seed14
  · exact RUPSeeds.seed15
  · exact RUPSeeds.seed16
  · exact RUPSeeds.seed17
  · exact RUPSeeds.seed18
  · exact RUPSeeds.seed19
  · exact RUPSeeds.seed20
  · exact RUPSeeds.seed21
  · exact RUPSeeds.seed22
  · exact RUPSeeds.seed23
  · exact RUPSeeds.seed24
  · exact RUPSeeds.seed25
  · exact RUPSeeds.seed26
  · exact RUPSeeds.seed27
private theorem shapeOk (k : Nat) (lim : 0 < k ∧ k < 16 ∧ k ≠ 2 ∧ k ≠ 5) (a) (h : formula.Sat a) : HasShape a k := by
  obtain ⟨lo,hi,nonAnchor,nonHeavy⟩ := lim
  interval_cases k <;> first | contradiction | skip
  · exact shape1 a h
  · exact shape3 a h
  · exact shape4 a h
  · exact shape6 a h
  · exact shape7 a h
  · exact shape8 a h
  · exact shape9 a h
  · exact shape10 a h
  · exact shape11 a h
  · exact shape12 a h
  · exact shape13 a h
  · exact shape14 a h
  · exact shape15 a h
theorem solution (kind k u c : Nat) (ok : valid kind k u c = true) (a : Nat → Bool)
    (model : formula.Sat a) : FastRUP.Sat a c := by
  unfold valid at ok
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact pos' (seedOk k ok.1.1) u c ok.1.2 ok.2 a model
  · split at ok
    · simp only [Bool.and_eq_true] at ok
      exact excess' k u c ok.1.1 ok.1.2 ok.2 a model
    · simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨⟨limits,free⟩,lim⟩,ban⟩,nc⟩ := ok
      have range := of_decide_eq_true limits
      exact forbidden' k u c free lim ban nc a (shapeOk k range a model)
