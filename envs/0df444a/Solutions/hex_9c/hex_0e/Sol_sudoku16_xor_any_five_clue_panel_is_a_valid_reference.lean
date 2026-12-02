-- Prove2me | solution 1 for sudoku16_xor_any_five_clue_panel_is_a_valid_reference
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:25:08.290047+00:00
-- url     : https://prove2.me/submissions/09ec820b-7fec-44d0-8dc4-836731ad30b1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
-- Sudoku81Scan
section
namespace Sudoku81
/-- Check all binary words whose number of set bits, plus the offset, is at most five. -/
def visitSmall : Nat → Nat → (Nat → Bool) → Bool
  | 0, w, f => if 5 < w then true else f 0
  | n+1, w, f => if 5 < w then true else
      visitSmall n w (fun x => f (2*x)) && visitSmall n (w+1) (fun x => f (2*x+1))
theorem visitSmall_sound (n w : Nat) (f : Nat → Bool)
    (checked : visitSmall n w f = true) (m : Nat) (bound : m < 2^n)
    (weight : w + m.bitIndices.length ≤ 5) : f m = true := by
  induction n generalizing w m f with
  | zero =>
    have eq : m = 0 := by simpa using bound
    subst m
    simpa [visitSmall,show ¬5 < w by omega] using checked
  | succ n ih =>
    have hw : ¬5 < w := by omega
    simp only [visitSmall,if_neg hw,Bool.and_eq_true] at checked
    have divBound : m/2 < 2^n := by rw [Nat.pow_succ] at bound; omega
    by_cases even : m%2 = 0
    · have eq : 2*(m/2) = m := by omega
      have count : (m/2).bitIndices.length = m.bitIndices.length := by
        conv_rhs => rw [← eq, Nat.bitIndices_two_mul, List.length_map]
      have h := ih w (fun x => f (2*x)) checked.1 (m/2) divBound (by omega)
      exact eq ▸ h
    · have eq : 2*(m/2)+1 = m := by omega
      have count : (m/2).bitIndices.length + 1 = m.bitIndices.length := by
        conv_rhs => rw [← eq,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
      have h := ih (w+1) (fun x => f (2*x+1)) checked.2 (m/2) divBound (by omega)
      exact eq ▸ h
end Sudoku81
end

-- Sudoku81Geometry
section
namespace Sudoku81
abbrev Q := Fin 4
abbrev Cell := Q × Q × Q × Q
def xor4 (x y : Q) : Q := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
end Sudoku81
end

-- Sudoku81Panels
section
namespace Sudoku81
abbrev Pair := Q × Q
def panelKey (second : Bool) (p : Cell) : Pair :=
  if second then (p.1, p.2.2.2) else (p.2.1, p.2.2.1)
def slot (second : Bool) (key t : Pair) : Cell :=
  if second then (key.1,t.1,t.2,key.2) else (t.1,key.1,key.2,t.2)
def selected (clues : Finset Cell) (second : Bool) (key : Pair) : Finset Pair :=
  Finset.univ.filter fun t => slot second key t ∈ clues
def moveCell (u v : Q ≃ Q) : Cell ≃ Cell where
  toFun := fun (a,b,c,d) => (a,u b,v c,d)
  invFun := fun (a,b,c,d) => (a,u.symm b,v.symm c,d)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp
end Sudoku81
end

-- Sudoku81Masks
section
namespace Sudoku81
def pairIndex (p : Pair) : Nat := 4 * p.1.val + p.2.val
theorem pairIndex_inj : Function.Injective pairIndex := by
  intro p q eq
  have : ∀ x y : Pair, pairIndex x = pairIndex y → x = y := by decide
  exact this p q eq
private def pack : List Pair → Nat
  | [] => 0
  | p :: ps => 2^(pairIndex p) ||| pack ps
private theorem pack_bit (xs : List Pair) (i : Nat) :
    (pack xs).testBit i = true ↔ ∃ p ∈ xs, pairIndex p = i := by
  induction xs with
  | nil => simp [pack]
  | cons p ps ih =>
    simp only [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (eq | ⟨q,hq,eq⟩)
      · exact ⟨p,Or.inl rfl,eq⟩
      · exact ⟨q,Or.inr hq,eq⟩
    · rintro ⟨q,rfl|hq,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨q,hq,eq⟩
private theorem pack_lt (xs : List Pair) : pack xs < 2 ^ 16 := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    apply Nat.or_lt_two_pow _ ih
    have small : ∀ q : Pair, 2 ^ pairIndex q < (2 : Nat)^16 := by decide
    exact small p
noncomputable def panelMask (s : Finset Pair) : Fin 65536 :=
  ⟨pack s.toList,pack_lt s.toList⟩
theorem panelMask_bit (s : Finset Pair) (p : Pair) :
    (panelMask s).val.testBit (pairIndex p) = true ↔ p ∈ s := by
  change (pack s.toList).testBit _ = true ↔ _
  rw [pack_bit]
  constructor
  · rintro ⟨q,hq,eq⟩
    simpa [← pairIndex_inj eq] using hq
  · exact fun h => ⟨p,Finset.mem_toList.mpr h,rfl⟩
theorem panelMask_pop (s : Finset Pair) : (panelMask s).val.bitIndices.length = s.card := by
  have e : (panelMask s).val.bitIndices.toFinset = s.image pairIndex := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_image]
    change (pack s.toList).testBit i = true ↔ _
    simpa using pack_bit s.toList i
  rw [← List.toFinset_card_of_nodup (Nat.bitIndices_nodup), e,
    Finset.card_image_of_injective _ pairIndex_inj]
end Sudoku81
end

-- Sudoku81Shapes
section
namespace Sudoku81
def witnesses : List (Nat × Nat) := [(51, 458142945), (204, 458154420), (1285, 460108230), (1632, 460492260), (2448, 462254820), (2570, 466006380), (13056, 508277220), (20560, 961450980), (24582, 659468760), (32235, 916244835), (32445, 768768135), (36873, 3629035815), (41120, 2471377380), (48510, 3526199160), (48855, 2620810185), (52224, 1260302820), (55230, 3378722460), (56295, 2022125010), (59355, 2272842285), (60285, 1674157110)]
def shapes : List Nat := [5251, 5254, 5258, 5266, 5282, 5314, 5506, 5762, 6181, 6182, 6188, 6196, 6244, 6308, 6436, 6692, 7204, 7298, 9241, 9242, 9244, 9272, 9304, 9368, 9496, 9752, 10307, 10309, 10313, 10321, 10337, 10433, 10561, 10817, 11288, 11329, 13336, 13442, 14372, 14401, 16681, 16682, 16684, 16696, 16744, 16808, 17027, 17029, 17033, 17041, 17057, 17089, 17192, 17281, 17704, 18049, 18728, 19073, 20776, 21121, 21634, 22564, 24872, 25217, 25624, 26689, 33091, 33094, 33098, 33106, 33122, 33218, 33301, 33302, 33308, 33332, 33364, 33428, 33556, 33602, 34114, 34324, 35138, 35348, 37186, 37396, 38018, 38948, 41282, 41492, 42008, 43073, 49448, 49474, 49684, 49793]
def hitsPanels (m : Nat) := witnesses.all fun e => m &&& e.1 != 0
def shapeTest (m : Nat) := !hitsPanels m || shapes.contains m
theorem checked_shapes : visitSmall 16 0 shapeTest = true := by decide +kernel
end Sudoku81
end

-- Sudoku81Moves
section
namespace Sudoku81
def canonical : Nat := 33091
structure Move where
  mask : Nat
  rows : Nat
  cols : Nat
  digits : Nat
def moves : List Move := [⟨5251,180,180,180⟩, ⟨5254,108,198,198⟩, ⟨5258,216,39,39⟩, ⟨5266,147,108,147⟩, ⟨5282,114,114,216⟩, ⟨5314,225,75,30⟩, ⟨5506,141,216,141⟩, ⟨5762,198,147,57⟩, ⟨6181,156,156,156⟩, ⟨6182,120,210,210⟩, ⟨6188,228,27,27⟩, ⟨6196,177,228,177⟩, ⟨6244,210,135,45⟩, ⟨6308,99,54,201⟩, ⟨6436,135,120,135⟩, ⟨6692,201,99,54⟩, ⟨7204,78,78,228⟩, ⟨7298,75,30,225⟩, ⟨9241,120,120,120⟩, ⟨9242,156,99,99⟩, ⟨9244,228,78,78⟩, ⟨9272,177,177,228⟩, ⟨9304,99,201,54⟩, ⟨9368,210,45,135⟩, ⟨9496,201,156,201⟩, ⟨9752,135,210,45⟩, ⟨10307,180,225,225⟩, ⟨10309,216,141,141⟩, ⟨10313,108,57,57⟩, ⟨10321,114,216,114⟩, ⟨10337,147,147,108⟩, ⟨10433,225,30,75⟩, ⟨10561,198,108,198⟩, ⟨10817,141,114,39⟩, ⟨11288,78,27,177⟩, ⟨11329,75,75,180⟩, ⟨13336,27,228,27⟩, ⟨13442,30,225,75⟩, ⟨14372,27,177,78⟩, ⟨14401,30,180,30⟩, ⟨16681,108,108,108⟩, ⟨16682,216,114,114⟩, ⟨16684,180,75,75⟩, ⟨16696,225,180,225⟩, ⟨16744,147,198,57⟩, ⟨16808,114,39,141⟩, ⟨17027,228,177,177⟩, ⟨17029,156,201,201⟩, ⟨17033,120,45,45⟩, ⟨17041,210,120,210⟩, ⟨17057,99,99,156⟩, ⟨17089,177,78,27⟩, ⟨17192,75,225,30⟩, ⟨17281,78,228,78⟩, ⟨17704,141,141,216⟩, ⟨18049,135,135,120⟩, ⟨18728,198,57,147⟩, ⟨19073,201,54,99⟩, ⟨20776,39,216,39⟩, ⟨21121,54,156,54⟩, ⟨21634,39,141,114⟩, ⟨22564,54,201,99⟩, ⟨24872,57,147,198⟩, ⟨25217,45,210,135⟩, ⟨25624,45,135,210⟩, ⟨26689,57,198,147⟩, ⟨33091,228,228,228⟩, ⟨33094,120,135,135⟩, ⟨33098,156,54,54⟩, ⟨33106,99,156,99⟩, ⟨33122,210,210,120⟩, ⟨33218,177,27,78⟩, ⟨33301,216,216,216⟩, ⟨33302,108,147,147⟩, ⟨33308,180,30,30⟩, ⟨33332,225,225,180⟩, ⟨33364,114,141,39⟩, ⟨33428,147,57,198⟩, ⟨33556,75,180,75⟩, ⟨33602,78,177,27⟩, ⟨34114,201,201,156⟩, ⟨34324,198,198,108⟩, ⟨35138,135,45,210⟩, ⟨35348,141,39,114⟩, ⟨37186,45,120,45⟩, ⟨37396,57,108,57⟩, ⟨38018,57,57,108⟩, ⟨38948,45,45,120⟩, ⟨41282,54,99,201⟩, ⟨41492,39,114,141⟩, ⟨42008,54,54,156⟩, ⟨43073,39,39,216⟩, ⟨49448,30,30,180⟩, ⟨49474,27,78,177⟩, ⟨49684,30,75,225⟩, ⟨49793,27,27,228⟩]
def fromCode (n : Nat) (i : Q) : Q := ⟨(n >>> (2*i.val))%4, Nat.mod_lt _ (by decide)⟩
def Move.Valid (t : Move) : Prop :=
  Function.Bijective (fromCode t.rows) ∧ Function.Bijective (fromCode t.cols) ∧
  Function.Bijective (fromCode t.digits) ∧
  (∀ b c, fromCode t.digits (xor4 b c) = xor4 (fromCode t.rows b) (fromCode t.cols c)) ∧
  (∀ b c, t.mask.testBit (pairIndex (b,c)) =
    canonical.testBit (pairIndex (fromCode t.rows b,fromCode t.cols c)))
instance (t : Move) : Decidable t.Valid := by
  unfold Move.Valid Function.Bijective Function.Injective Function.Surjective; infer_instance
theorem moves_valid (t : Move) (ht : t ∈ moves) : t.Valid := by
  have ok : moves.all (fun u => decide u.Valid) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok t ht)
theorem moves_cover (m : Nat) (hm : m ∈ shapes) : ∃ t ∈ moves, t.mask = m := by
  have ok : shapes.all (fun k => moves.any (fun t => t.mask == k)) = true := by decide +kernel
  simpa using List.any_eq_true.mp (List.all_eq_true.mp ok m hm)
end Sudoku81
end

-- NumericIncidence
section
namespace Xor84Incidence
open Sudoku81
def digit (x k : Nat) : Q := ⟨(x >>> k)%4,Nat.mod_lt _ (by decide)⟩
def cell (x : Nat) : Cell := (digit x 6,digit x 4,digit x 2,digit x 0)
def idx (p : Cell) := 64*p.1.val+16*p.2.1.val+4*p.2.2.1.val+p.2.2.2.val
def shift (p t : Cell) : Cell := (xor4 p.1 t.1,xor4 p.2.1 t.2.1,
  xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
theorem roundtrip : ∀ p : Cell, cell (idx p)=p := by decide +kernel
end Xor84Incidence
end

-- ShortPanelIncidence
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
abbrev shortMasks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
def Hits (s : Finset Cell) : Prop := ∀ m ∈ shortMasks, ∀ t : Cell,
  ∃ p ∈ s, m.testBit (idx (shift p t)) = true
private structure Row where
  panel : Nat
  mask : Nat
  offset : Cell
private def rows : Bool → List Row
  | false => [⟨51,0x30000000000000003,(0,0,0,0)⟩,⟨204,0x30000000000000003,(0,0,0,2)⟩,⟨1285,0x500000000000000000000000000000005,(0,0,0,0)⟩,⟨1632,0x9000000000000000000000000000000000000000000000009,(1,0,0,1)⟩,⟨2448,0x9000000000000000000000000000000000000000000000009,(1,0,0,0)⟩,⟨2570,0x500000000000000000000000000000005,(0,0,0,1)⟩,⟨13056,0x30000000000000003,(2,0,0,0)⟩,⟨20560,0x500000000000000000000000000000005,(1,0,0,0)⟩,⟨24582,0x9000000000000000000000000000000000000000000000009,(0,0,0,1)⟩,⟨32235,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,1)⟩,⟨32445,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,2)⟩,⟨36873,0x9000000000000000000000000000000000000000000000009,(0,0,0,0)⟩,⟨41120,0x500000000000000000000000000000005,(1,0,0,1)⟩,⟨48510,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,3)⟩,⟨48855,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,0)⟩,⟨52224,0x30000000000000003,(2,0,0,2)⟩,⟨55230,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,3)⟩,⟨56295,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,0)⟩,⟨59355,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,1)⟩,⟨60285,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,2)⟩]
  | true => [⟨51,0x110011,(0,0,0,0)⟩,⟨204,0x110011,(0,0,2,0)⟩,⟨1285,0x10100000101,(0,0,0,0)⟩,⟨1632,0x1001000000001001,(0,1,1,0)⟩,⟨2448,0x1001000000001001,(0,1,0,0)⟩,⟨2570,0x10100000101,(0,0,1,0)⟩,⟨13056,0x110011,(0,2,0,0)⟩,⟨20560,0x10100000101,(0,1,0,0)⟩,⟨24582,0x1001000000001001,(0,0,1,0)⟩,⟨32235,0x1011111011010111,(0,0,1,0)⟩,⟨32445,0x1101101111100111,(0,0,2,0)⟩,⟨36873,0x1001000000001001,(0,0,0,0)⟩,⟨41120,0x10100000101,(0,1,1,0)⟩,⟨48510,0x1101101111100111,(0,0,3,0)⟩,⟨48855,0x1011111011010111,(0,0,0,0)⟩,⟨52224,0x110011,(0,2,2,0)⟩,⟨55230,0x1011111011010111,(0,0,3,0)⟩,⟨56295,0x1101101111100111,(0,0,0,0)⟩,⟨59355,0x1101101111100111,(0,0,1,0)⟩,⟨60285,0x1011111011010111,(0,0,2,0)⟩]
private def Correct (b : Bool) (r : Row) : Prop := r.mask ∈ shortMasks ∧
  ∀ p : Cell, r.mask.testBit (idx (shift p r.offset)) = true →
    panelKey b p = (0,0) ∧ r.panel.testBit (pairIndex (panelKey (!b) p)) = true
private instance (b : Bool) (r : Row) : Decidable (Correct b r) := by unfold Correct; infer_instance
private theorem row_sound (b : Bool) (r : Row) (hr : r ∈ rows b) : Correct b r := by
  have check : ∀ d : Bool, (rows d).all (fun t => decide (Correct d t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check b) r hr)
private theorem row_present (b : Bool) (e : Nat × Nat) (he : e ∈ witnesses) :
    ∃ r ∈ rows b, r.panel = e.1 := by
  have check : ∀ d : Bool, witnesses.all (fun e => (rows d).any (fun r => r.panel == e.1)) = true := by decide +kernel
  obtain ⟨r, hr, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp (check b) e he)
  exact ⟨r, hr, beq_iff_eq.mp hw⟩
private theorem assoc (p t u : Cell) : shift p (shift t u) = shift (shift p t) u := by
  have h : ∀ a b c : Q, xor4 a (xor4 b c) = xor4 (xor4 a b) c := by decide +kernel
  simp [shift,h]
private theorem recover (d : Bool) (k : Pair) (p : Cell)
    (h : panelKey d (shift p (slot d k (0,0))) = (0,0)) :
    slot d k (panelKey (!d) (shift p (slot d k (0,0)))) = p := by
  have zero : ∀ a : Q, xor4 a 0 = a := by decide +kernel
  have eq : ∀ a b : Q, xor4 a b = 0 ↔ a = b := by decide +kernel
  rcases k with ⟨j,l⟩
  rcases p with ⟨a,b,c,e⟩
  cases d <;> simp_all [panelKey,slot,shift,zero,eq]
theorem panel_hits_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    hitsPanels (panelMask (selected s b k)).val = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨r,hr,hw⟩ := row_present b e he
  obtain ⟨listed,loc⟩ := row_sound b r hr
  obtain ⟨p,hp,bit⟩ := hits r.mask listed (shift (slot b k (0,0)) r.offset)
  rw [assoc] at bit
  obtain ⟨key,inside⟩ := loc _ bit
  let j := panelKey (!b) (shift p (slot b k (0,0)))
  have selected_bit : j ∈ selected s b k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change slot b k (panelKey (!b) (shift p (slot b k (0,0)))) ∈ s
    rwa [recover b k p key]
  have clue := (panelMask_bit _ j).mpr selected_bit
  have local_bit : e.1.testBit (pairIndex j) = true := by simpa only [←hw] using inside
  apply bne_iff_ne.mpr
  intro empty
  have marked : ((panelMask (selected s b k)).val &&& e.1).testBit (pairIndex j) = true := by
    rw [Nat.testBit_and,clue,local_bit]; rfl
  simp [empty] at marked
theorem shape_or_six_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    (panelMask (selected s b k)).val ∈ shapes ∨ 6 ≤ (selected s b k).card := by
  by_cases large : 6 ≤ (selected s b k).card
  · exact Or.inr large
  left
  let m := panelMask (selected s b k)
  have weight : 0 + m.val.bitIndices.length ≤ 5 := by dsimp [m]; rw [panelMask_pop]; omega
  have checked := visitSmall_sound 16 0 shapeTest checked_shapes m.val m.isLt weight
  simpa [shapeTest,m,panel_hits_of_short hits] using checked
end Xor84ShortPanel
end

-- Xor84NumberedCuts
section
namespace Xor84NumberedCuts
def prototype (k : Nat) : Nat := (if k<14 then (if k<7 then (if k<3 then (if k<1 then 0x30000000000000003 else (if k<2 then 0x500000000000000000000000000000005 else 0x9000000000000000000000000000000000000000000000009)) else (if k<5 then (if k<4 then 0x110011 else 0x10100000101) else (if k<6 then 0x1001000000001001 else 0x2100120000000000120021))) else (if k<10 then (if k<8 then 0x41001400000000000000000000000000140041 else (if k<9 then 0x810018000000000000000000000000000000000000000000180081 else 0x201000001020000010200000201)) else (if k<12 then (if k<11 then 0x4010000010400000000000000000000010400000401 else 0x80100000108000000000000000000000000000000000000010800000801) else (if k<13 then 0x20010000000010021002000000002001 else 0x400100000000100400000000000000001004000000004001)))) else (if k<21 then (if k<17 then (if k<15 then 0x8001000000001008000000000000000000000000000000001008000000008001 else (if k<16 then 0xb000000000000000e000000000000000d0000000000000007 else 0xd000000000000000b000000000000000e0000000000000007)) else (if k<19 then (if k<18 then 0x3100320000000000230013 else 0x301000003020000020300000103) else (if k<20 then 0x30010000000030022003000000001003 else 0x51005400000000000000000000000000450015))) else (if k<24 then (if k<22 then 0x5010000050400000000000000000000040500000105 else (if k<23 then 0x500100000000500400000000000000004005000000001005 else 0x910098000000000000000000000000000000000000000000890019)) else (if k<26 then (if k<25 then 0x90100000908000000000000000000000000000000000000080900000109 else 0x9001000000009008000000000000000000000000000000008009000000001009) else (if k<27 then 0x1011111011010111 else 0x1101101111100111)))))
def sites (k : Nat) : List Nat := (if k<14 then (if k<7 then (if k<3 then (if k<1 then [0, 1, 64, 65] else (if k<2 then [0, 2, 128, 130] else [0, 3, 192, 195])) else (if k<5 then (if k<4 then [0, 4, 16, 20] else [0, 8, 32, 40]) else (if k<6 then [0, 12, 48, 60] else [0, 5, 17, 20, 65, 68, 80, 85]))) else (if k<10 then (if k<8 then [0, 6, 18, 20, 130, 132, 144, 150] else (if k<9 then [0, 7, 19, 20, 195, 196, 208, 215] else [0, 9, 33, 40, 65, 72, 96, 105])) else (if k<12 then (if k<11 then [0, 10, 34, 40, 130, 136, 160, 170] else [0, 11, 35, 40, 195, 200, 224, 235]) else (if k<13 then [0, 13, 49, 60, 65, 76, 112, 125] else [0, 14, 50, 60, 130, 140, 176, 190])))) else (if k<21 then (if k<17 then (if k<15 then [0, 15, 51, 60, 195, 204, 240, 255] else (if k<16 then [0, 1, 2, 64, 66, 67, 129, 130, 131, 192, 193, 195] else [0, 1, 2, 65, 66, 67, 128, 129, 131, 192, 194, 195])) else (if k<19 then (if k<18 then [0, 1, 4, 16, 17, 21, 65, 68, 69, 80, 84, 85] else [0, 1, 8, 32, 33, 41, 65, 72, 73, 96, 104, 105]) else (if k<20 then [0, 1, 12, 48, 49, 61, 65, 76, 77, 112, 124, 125] else [0, 2, 4, 16, 18, 22, 130, 132, 134, 144, 148, 150]))) else (if k<24 then (if k<22 then [0, 2, 8, 32, 34, 42, 130, 136, 138, 160, 168, 170] else (if k<23 then [0, 2, 12, 48, 50, 62, 130, 140, 142, 176, 188, 190] else [0, 3, 4, 16, 19, 23, 195, 196, 199, 208, 212, 215])) else (if k<26 then (if k<25 then [0, 3, 8, 32, 35, 43, 195, 200, 203, 224, 232, 235] else [0, 3, 12, 48, 51, 63, 195, 204, 207, 240, 252, 255]) else (if k<27 then [0, 4, 8, 16, 24, 28, 36, 40, 44, 48, 52, 60] else [0, 4, 8, 20, 24, 28, 32, 36, 44, 48, 56, 60])))))
end Xor84NumberedCuts
end

-- Xor84NumberedCutSources
section
namespace Xor84NumberedCuts
def sourceMasks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
def packSites : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| packSites xs
private theorem mem_of_bit (xs : List Nat) (i : Nat) (h : (packSites xs).testBit i = true) : i∈xs := by
  induction xs with
  | nil => simp [packSites] at h
  | cons x xs ih =>
    simp only [packSites,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with eq | tail
    · simp [eq]
    · exact List.mem_cons_of_mem _ (ih tail)
private theorem data_checked : (List.range 28).all (fun j =>
    decide (prototype j ∈ sourceMasks) && (prototype j == packSites (sites j)))=true := by decide +kernel
theorem listedSource {j : Nat} (hj : j < 28) : prototype j ∈ sourceMasks := by
  have flag:=List.all_eq_true.mp data_checked j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at flag
  exact flag.1
theorem sourcePoint {j i : Nat} (hj : j < 28) (hb : (prototype j).testBit i=true) : i∈sites j := by
  have flag:=List.all_eq_true.mp data_checked j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at flag
  rw [flag.2] at hb
  exact mem_of_bit _ _ hb
end Xor84NumberedCuts
end

-- ShortRelabellingGeometry
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def code (k : Nat) : Nat := ([228,180,216,120,156,108] : List Nat)[k%6]!
def action (k : Fin 13) (p : Cell) : Cell :=
  if k.val < 6 then (p.1,fromCode (code k) p.2.1,fromCode (code k) p.2.2.1,p.2.2.2)
  else if k.val < 12 then (fromCode (code k) p.1,p.2.1,p.2.2.1,fromCode (code k) p.2.2.2)
  else (p.2.2.1,p.2.2.2,p.1,p.2.1)
def undo (k : Fin 13) : Fin 13 := ([0,1,2,4,3,5,0,7,8,10,9,11,12] : List (Fin 13))[k.val]!
private theorem inverse0 (p : Cell) : action 0 (action (undo 0) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 228 (fromCode 228 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse1 (p : Cell) : action 1 (action (undo 1) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 180 (fromCode 180 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse2 (p : Cell) : action 2 (action (undo 2) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 216 (fromCode 216 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse3 (p : Cell) : action 3 (action (undo 3) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 120 (fromCode 156 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse4 (p : Cell) : action 4 (action (undo 4) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 156 (fromCode 120 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse5 (p : Cell) : action 5 (action (undo 5) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 108 (fromCode 108 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse6 (p : Cell) : action 6 (action (undo 6) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 228 (x)=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 228 (x)=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse7 (p : Cell) : action 7 (action (undo 7) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 180 (fromCode 180 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse8 (p : Cell) : action 8 (action (undo 8) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 216 (fromCode 216 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse9 (p : Cell) : action 9 (action (undo 9) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 120 (fromCode 156 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse10 (p : Cell) : action 10 (action (undo 10) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 156 (fromCode 120 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse11 (p : Cell) : action 11 (action (undo 11) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 108 (fromCode 108 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse12 (p : Cell) : action 12 (action (undo 12) p)=p := by rfl
theorem inverse (k : Fin 13) : ∀ p : Cell, action k (action (undo k) p)=p := by
  fin_cases k
  exact inverse0
  exact inverse1
  exact inverse2
  exact inverse3
  exact inverse4
  exact inverse5
  exact inverse6
  exact inverse7
  exact inverse8
  exact inverse9
  exact inverse10
  exact inverse11
  exact inverse12
theorem linear (k : Fin 13) (p t : Cell) :
    action k (shift p t) = shift (action k p) (action k t) := by
  have lin : ∀ i : Fin 13, ∀ a b : Q,
      fromCode (code i) (xor4 a b) = xor4 (fromCode (code i) a) (fromCode (code i) b) := by decide +kernel
  by_cases a : k.val < 6
  · simp [action,a,shift,lin]
  by_cases b : k.val < 12 <;> simp [action,a,b,shift,lin]
theorem associativity (p t u : Cell) : shift p (shift t u) = shift (shift p t) u := by
  have a : ∀ x y z : Q, xor4 x (xor4 y z) = xor4 (xor4 x y) z := by decide +kernel
  simp [shift,a]
theorem undoShift (p q : Cell) : shift (shift p q) q = p := by
  have h : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
  simp [shift,h]
structure Transfer where
  target : Nat
  sourceIndex : Nat
  offset : Cell
deriving Inhabited
def validTable (k : Fin 13) (rows : List Transfer) :=
  (rows.all fun r => decide (r.sourceIndex < 28) &&
    (Xor84NumberedCuts.sites r.sourceIndex).all fun i => r.target.testBit (idx (action k (shift (cell i) r.offset)))) &&
  Xor84NumberedCuts.sourceMasks.all (fun m => rows.any (fun r => r.target == m))
end Xor84ShortPanel
end

-- ShortRelabellingRow0
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table0 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check0 : validTable 0 table0 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow1
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table1 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,5,(0,3,3,0)⟩,⟨0x1001000000001001,4,(0,2,2,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,12,(1,3,3,1)⟩,⟨0x4010000010400000000000000000000010400000401,13,(2,3,3,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,14,(3,3,3,3)⟩,⟨0x20010000000010021002000000002001,9,(1,2,2,1)⟩,⟨0x400100000000100400000000000000001004000000004001,10,(2,2,2,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,11,(3,2,2,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,19,(1,3,3,0)⟩,⟨0x30010000000030022003000000001003,18,(1,2,2,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,22,(2,3,3,0)⟩,⟨0x500100000000500400000000000000004005000000001005,21,(2,2,2,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,25,(3,3,3,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,24,(3,2,2,0)⟩,⟨0x1011111011010111,27,(0,3,3,0)⟩,⟨0x1101101111100111,26,(0,3,0,0)⟩]
theorem check1 : validTable 1 table1 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow2
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table2 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,4,(0,2,2,0)⟩,⟨0x10100000101,3,(0,1,1,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,9,(1,2,2,1)⟩,⟨0x41001400000000000000000000000000140041,10,(2,2,2,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,11,(3,2,2,3)⟩,⟨0x201000001020000010200000201,6,(1,1,1,1)⟩,⟨0x4010000010400000000000000000000010400000401,7,(2,1,1,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,8,(3,1,1,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,18,(1,2,2,0)⟩,⟨0x301000003020000020300000103,17,(1,1,1,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,21,(2,2,2,0)⟩,⟨0x5010000050400000000000000000000040500000105,20,(2,1,1,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,24,(3,2,2,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,23,(3,1,1,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,27,(0,3,2,0)⟩,⟨0x1101101111100111,26,(0,3,1,0)⟩]
theorem check2 : validTable 2 table2 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow3
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table3 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,5,(0,3,3,0)⟩,⟨0x10100000101,3,(0,1,1,0)⟩,⟨0x1001000000001001,4,(0,2,2,0)⟩,⟨0x2100120000000000120021,12,(1,3,3,1)⟩,⟨0x41001400000000000000000000000000140041,13,(2,3,3,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,14,(3,3,3,3)⟩,⟨0x201000001020000010200000201,6,(1,1,1,1)⟩,⟨0x4010000010400000000000000000000010400000401,7,(2,1,1,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,8,(3,1,1,3)⟩,⟨0x20010000000010021002000000002001,9,(1,2,2,1)⟩,⟨0x400100000000100400000000000000001004000000004001,10,(2,2,2,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,11,(3,2,2,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,19,(1,3,3,0)⟩,⟨0x301000003020000020300000103,17,(1,1,1,0)⟩,⟨0x30010000000030022003000000001003,18,(1,2,2,0)⟩,⟨0x51005400000000000000000000000000450015,22,(2,3,3,0)⟩,⟨0x5010000050400000000000000000000040500000105,20,(2,1,1,0)⟩,⟨0x500100000000500400000000000000004005000000001005,21,(2,2,2,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,25,(3,3,3,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,23,(3,1,1,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,24,(3,2,2,0)⟩,⟨0x1011111011010111,26,(0,3,0,0)⟩,⟨0x1101101111100111,27,(0,3,3,0)⟩]
theorem check3 : validTable 3 table3 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow4
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table4 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,4,(0,2,2,0)⟩,⟨0x10100000101,5,(0,3,3,0)⟩,⟨0x1001000000001001,3,(0,1,1,0)⟩,⟨0x2100120000000000120021,9,(1,2,2,1)⟩,⟨0x41001400000000000000000000000000140041,10,(2,2,2,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,11,(3,2,2,3)⟩,⟨0x201000001020000010200000201,12,(1,3,3,1)⟩,⟨0x4010000010400000000000000000000010400000401,13,(2,3,3,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,14,(3,3,3,3)⟩,⟨0x20010000000010021002000000002001,6,(1,1,1,1)⟩,⟨0x400100000000100400000000000000001004000000004001,7,(2,1,1,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,8,(3,1,1,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,18,(1,2,2,0)⟩,⟨0x301000003020000020300000103,19,(1,3,3,0)⟩,⟨0x30010000000030022003000000001003,17,(1,1,1,0)⟩,⟨0x51005400000000000000000000000000450015,21,(2,2,2,0)⟩,⟨0x5010000050400000000000000000000040500000105,22,(2,3,3,0)⟩,⟨0x500100000000500400000000000000004005000000001005,20,(2,1,1,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,24,(3,2,2,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,25,(3,3,3,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,23,(3,1,1,0)⟩,⟨0x1011111011010111,26,(0,3,3,0)⟩,⟨0x1101101111100111,27,(0,3,0,0)⟩]
theorem check4 : validTable 4 table4 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow5
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table5 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,5,(0,3,3,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,3,(0,1,1,0)⟩,⟨0x2100120000000000120021,12,(1,3,3,1)⟩,⟨0x41001400000000000000000000000000140041,13,(2,3,3,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,14,(3,3,3,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,6,(1,1,1,1)⟩,⟨0x400100000000100400000000000000001004000000004001,7,(2,1,1,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,8,(3,1,1,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,19,(1,3,3,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,17,(1,1,1,0)⟩,⟨0x51005400000000000000000000000000450015,22,(2,3,3,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,20,(2,1,1,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,25,(3,3,3,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,23,(3,1,1,0)⟩,⟨0x1011111011010111,27,(0,3,0,0)⟩,⟨0x1101101111100111,26,(0,3,3,0)⟩]
theorem check5 : validTable 5 table5 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow6
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table6 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check6 : validTable 6 table6 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow7
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table7 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,2,(3,0,0,3)⟩,⟨0x9000000000000000000000000000000000000000000000009,1,(2,0,0,2)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,8,(3,1,1,3)⟩,⟨0x810018000000000000000000000000000000000000000000180081,7,(2,1,1,2)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,11,(3,2,2,3)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,10,(2,2,2,2)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,14,(3,3,3,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,13,(2,3,3,2)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,3)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,0)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,23,(3,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,24,(3,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,25,(3,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,20,(2,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,21,(2,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,22,(2,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check7 : validTable 7 table7 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow8
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table8 : List Transfer := [⟨0x30000000000000003,1,(2,0,0,2)⟩,⟨0x500000000000000000000000000000005,0,(1,0,0,1)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,7,(2,1,1,2)⟩,⟨0x41001400000000000000000000000000140041,6,(1,1,1,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,10,(2,2,2,2)⟩,⟨0x4010000010400000000000000000000010400000401,9,(1,2,2,1)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,13,(2,3,3,2)⟩,⟨0x400100000000100400000000000000001004000000004001,12,(1,3,3,1)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,2)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,1)⟩,⟨0x3100320000000000230013,20,(2,1,1,0)⟩,⟨0x301000003020000020300000103,21,(2,2,2,0)⟩,⟨0x30010000000030022003000000001003,22,(2,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,17,(1,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,18,(1,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,19,(1,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check8 : validTable 8 table8 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow9
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table9 : List Transfer := [⟨0x30000000000000003,2,(3,0,0,3)⟩,⟨0x500000000000000000000000000000005,0,(1,0,0,1)⟩,⟨0x9000000000000000000000000000000000000000000000009,1,(2,0,0,2)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,8,(3,1,1,3)⟩,⟨0x41001400000000000000000000000000140041,6,(1,1,1,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,7,(2,1,1,2)⟩,⟨0x201000001020000010200000201,11,(3,2,2,3)⟩,⟨0x4010000010400000000000000000000010400000401,9,(1,2,2,1)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,10,(2,2,2,2)⟩,⟨0x20010000000010021002000000002001,14,(3,3,3,3)⟩,⟨0x400100000000100400000000000000001004000000004001,12,(1,3,3,1)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,13,(2,3,3,2)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,3)⟩,⟨0x3100320000000000230013,23,(3,1,1,0)⟩,⟨0x301000003020000020300000103,24,(3,2,2,0)⟩,⟨0x30010000000030022003000000001003,25,(3,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,17,(1,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,18,(1,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,19,(1,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,20,(2,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,21,(2,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,22,(2,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check9 : validTable 9 table9 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow10
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table10 : List Transfer := [⟨0x30000000000000003,1,(2,0,0,2)⟩,⟨0x500000000000000000000000000000005,2,(3,0,0,3)⟩,⟨0x9000000000000000000000000000000000000000000000009,0,(1,0,0,1)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,7,(2,1,1,2)⟩,⟨0x41001400000000000000000000000000140041,8,(3,1,1,3)⟩,⟨0x810018000000000000000000000000000000000000000000180081,6,(1,1,1,1)⟩,⟨0x201000001020000010200000201,10,(2,2,2,2)⟩,⟨0x4010000010400000000000000000000010400000401,11,(3,2,2,3)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,9,(1,2,2,1)⟩,⟨0x20010000000010021002000000002001,13,(2,3,3,2)⟩,⟨0x400100000000100400000000000000001004000000004001,14,(3,3,3,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,12,(1,3,3,1)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,3)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,0)⟩,⟨0x3100320000000000230013,20,(2,1,1,0)⟩,⟨0x301000003020000020300000103,21,(2,2,2,0)⟩,⟨0x30010000000030022003000000001003,22,(2,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,23,(3,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,24,(3,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,25,(3,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,17,(1,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,18,(1,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,19,(1,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check10 : validTable 10 table10 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow11
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table11 : List Transfer := [⟨0x30000000000000003,2,(3,0,0,3)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,0,(1,0,0,1)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,8,(3,1,1,3)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,6,(1,1,1,1)⟩,⟨0x201000001020000010200000201,11,(3,2,2,3)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,9,(1,2,2,1)⟩,⟨0x20010000000010021002000000002001,14,(3,3,3,3)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,12,(1,3,3,1)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,3)⟩,⟨0x3100320000000000230013,23,(3,1,1,0)⟩,⟨0x301000003020000020300000103,24,(3,2,2,0)⟩,⟨0x30010000000030022003000000001003,25,(3,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,17,(1,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,18,(1,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,19,(1,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check11 : validTable 11 table11 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow12
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table12 : List Transfer := [⟨0x30000000000000003,3,(0,1,1,0)⟩,⟨0x500000000000000000000000000000005,4,(0,2,2,0)⟩,⟨0x9000000000000000000000000000000000000000000000009,5,(0,3,3,0)⟩,⟨0x110011,0,(1,0,0,1)⟩,⟨0x10100000101,1,(2,0,0,2)⟩,⟨0x1001000000001001,2,(3,0,0,3)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,9,(1,2,2,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,12,(1,3,3,1)⟩,⟨0x201000001020000010200000201,7,(2,1,1,2)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,13,(2,3,3,2)⟩,⟨0x20010000000010021002000000002001,8,(3,1,1,3)⟩,⟨0x400100000000100400000000000000001004000000004001,11,(3,2,2,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,27,(0,3,3,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,26,(0,3,3,0)⟩,⟨0x3100320000000000230013,17,(1,1,1,1)⟩,⟨0x301000003020000020300000103,20,(2,1,1,2)⟩,⟨0x30010000000030022003000000001003,23,(3,1,1,3)⟩,⟨0x51005400000000000000000000000000450015,18,(1,2,2,1)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,2)⟩,⟨0x500100000000500400000000000000004005000000001005,24,(3,2,2,3)⟩,⟨0x910098000000000000000000000000000000000000000000890019,19,(1,3,3,1)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,22,(2,3,3,2)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,3)⟩,⟨0x1011111011010111,16,(3,0,0,3)⟩,⟨0x1101101111100111,15,(3,0,0,3)⟩]
theorem check12 : validTable 12 table12 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabelling
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
private def table (k : Fin 13) : List Transfer := ([table0,table1,table2,table3,table4,table5,table6,table7,table8,table9,table10,table11,table12])[k.val]!
private theorem checked (k : Fin 13) : validTable k (table k) = true := by
  fin_cases k
  exact check0
  exact check1
  exact check2
  exact check3
  exact check4
  exact check5
  exact check6
  exact check7
  exact check8
  exact check9
  exact check10
  exact check11
  exact check12
theorem hits_after_relabelling {s : Finset Cell} (hits : Hits s) (k : Fin 13) (offset : Cell)
    (f : Cell ↪ Cell) (coordinates : ∀ p, f p = shift (action k p) offset) : Hits (s.map f) := by
  intro m hm t
  have valid := checked k
  unfold validTable at valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨proof,coverage⟩ := valid
  obtain ⟨r,hr,rt⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage m hm)
  have name : r.target = m := beq_iff_eq.mp rt
  have pair:=List.all_eq_true.mp proof r hr
  simp only [Bool.and_eq_true] at pair
  obtain ⟨source,points⟩ := pair
  let pre := action (undo k) (shift offset t)
  have bound : r.sourceIndex<28 := of_decide_eq_true source
  obtain ⟨p,hp,mark⟩ := hits (Xor84NumberedCuts.prototype r.sourceIndex) (Xor84NumberedCuts.listedSource bound) (shift pre r.offset)
  let x := shift p (shift pre r.offset)
  have member : idx x ∈ Xor84NumberedCuts.sites r.sourceIndex := Xor84NumberedCuts.sourcePoint bound mark
  have good := List.all_eq_true.mp points (idx x) member
  rw [roundtrip] at good
  have back : shift x r.offset = shift p pre := by
    change shift (shift p (shift pre r.offset)) r.offset = shift p pre
    rw [associativity,undoShift]
  rw [back,linear] at good
  change r.target.testBit (idx (shift (action k p) (action k (action (undo k) (shift offset t))))) = true at good
  rw [inverse,name] at good
  refine ⟨f p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  rw [coordinates,←associativity]
  exact good
end Xor84ShortPanel
end

-- NormalizePanel
section
namespace Sudoku81
theorem outer_counts_unchanged (s : Finset Cell) (u v : Q ≃ Q) (k : Pair) :
    (selected (s.map (moveCell u v).toEmbedding) true k).card = (selected s true k).card := by
  have sets : selected (s.map (moveCell u v).toEmbedding) true k =
      (selected s true k).map (u.prodCongr v).toEmbedding := by
    ext t
    rcases t with ⟨b,c⟩
    simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv]
    rfl
  rw [sets,Finset.card_map]
end Sudoku81
end

-- ShortMove
section
namespace Xor84ShortGlobal
open Sudoku81 Xor84Incidence Xor84ShortPanel
def Mapped (s t : Finset Cell) : Prop := ∃ f g h j u v : Q ≃ Q,
  (∀ a d, u (xor4 a d) = xor4 (f a) (j d)) ∧
  (∀ b c, v (xor4 b c) = xor4 (g b) (h c)) ∧
  ∀ p : Cell, p∈s ↔ (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2)∈t
theorem inner_mapped (s : Finset Cell) (u v w : Q ≃ Q)
    (law : ∀ b c, w (xor4 b c)=xor4 (u b) (v c)) : Mapped s (s.map (moveCell u v).toEmbedding) := by
  refine ⟨Equiv.refl _,u,v,Equiv.refl _,Equiv.refl _,w,fun _ _=>rfl,law,?_⟩
  intro p
  change p∈s ↔ (moveCell u v) p∈s.map (moveCell u v).toEmbedding
  simp
private theorem twice : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
private theorem selfzero : ∀ a : Q, xor4 a a=0 := by decide +kernel
private theorem zeror : ∀ a : Q, xor4 a 0=a := by decide +kernel
private theorem zerol : ∀ a : Q, xor4 0 a=a := by decide +kernel
private theorem balance : ∀ a b c d : Q, xor4 a b=xor4 c d → xor4 a c=xor4 d b := by decide +kernel
private theorem options : ∀ a b c : Q, a≠0 → b≠0 → c≠0 → a≠b → a≠c → b≠c →
    ∃ k : Fin 6, fromCode (code k) 1=a ∧ fromCode (code k) 2=b ∧ fromCode (code k) 3=c := by decide +kernel
theorem common_linear (u v w : Q ≃ Q) (law : ∀ a d, w (xor4 a d)=xor4 (u a) (v d)) :
    ∃ k : Fin 6, ∀ x : Q, u x=xor4 (fromCode (code k) x) (u 0) ∧ v x=xor4 (fromCode (code k) x) (v 0) := by
  let F : Q → Q := fun x=>xor4 (u x) (u 0)
  have f0 : F 0=0 := selfzero _
  have inj : Function.Injective F := by
    intro a b eq
    apply u.injective
    have same := congrArg (fun q=>xor4 q (u 0)) eq
    simpa only [F,twice] using same
  have nz (x : Q) (ne : x≠0) : F x≠0 := fun eq=>ne (inj (eq.trans f0.symm))
  have diff (x y : Q) (ne : x≠y) : F x≠F y := fun eq=>ne (inj eq)
  obtain ⟨k,h1,h2,h3⟩:=options (F 1) (F 2) (F 3) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
    (diff _ _ (by decide)) (diff _ _ (by decide)) (diff _ _ (by decide))
  have fixed : ∀ m : Fin 6, fromCode (code m) 0=0 := by decide +kernel
  have eqF (x : Q) : fromCode (code k) x=F x := by
    fin_cases x
    · exact (fixed k).trans f0.symm
    · exact h1
    · exact h2
    · exact h3
  refine ⟨k,fun x=>?_⟩
  have eq : xor4 (u x) (v 0)=xor4 (u 0) (v x) := by
    rw [←law,←law,zeror,zerol]
  have both : F x=xor4 (v x) (v 0) := balance _ _ _ _ eq
  constructor
  · rw [eqF]; exact (twice _ _).symm
  · rw [eqF,both,twice]
end Xor84ShortGlobal
end

-- Xor84GlobalBlockerGeometry
section
namespace Xor84Global.Blockers
open Sudoku81
def originalMasks : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]
end Xor84Global.Blockers
end

-- Xor84GlobalResidualOrbit
section
namespace Xor84Global.Blockers
open Sudoku81
/-- This is exactly the residual alternative in the public short-transversal statement. -/
def InResidualOrbit (s : Finset Cell) : Prop :=
  ∃ mask ∈ originalMasks, ∃ flip : Bool, ∃ f g h j u v : Q ≃ Q,
    (∀ a d, u (xor4 a d)=xor4 (f a) (j d)) ∧
    (∀ b c, v (xor4 b c)=xor4 (g b) (h c)) ∧
    ∀ p∈s, mask.testBit (Xor84Incidence.idx (if flip then (h p.2.2.1,j p.2.2.2,f p.1,g p.2.1)
                                          else (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2)))=true
end Xor84Global.Blockers
end

-- Xor84HittingSymmetry
section
namespace Xor84Hitting
open Sudoku81 Xor84Global.Blockers Xor84ShortPanel
def Counterexample (s : Finset Cell) : Prop := Hits s ∧ ¬InResidualOrbit s
theorem residual_pullback {s t : Finset Cell} (mapping : Xor84ShortGlobal.Mapped s t)
    (orbit : InResidualOrbit t) : InResidualOrbit s := by
  obtain ⟨f,g,h,j,u,v,law1,law2,transport⟩:=mapping
  obtain ⟨mask,listed,flip,F,G,H,J,U,V,first,second,covered⟩:=orbit
  refine ⟨mask,listed,flip,f.trans F,g.trans G,h.trans H,j.trans J,u.trans U,v.trans V,?_,?_,?_⟩
  · intro a d; simp only [Equiv.trans_apply,law1,first]
  · intro b c; simp only [Equiv.trans_apply,law2,second]
  · rintro ⟨a,b,c,d⟩ hp
    have present : (f a,g b,h c,j d)∈t := (transport (a,b,c,d)).mp hp
    have applied := covered (f a,g b,h c,j d) present
    simpa only [Equiv.trans_apply] using applied
theorem inner_preserves {s : Finset Cell} (bad : Counterexample s) (u v w : Q ≃ Q)
    (law : ∀ b c,w (xor4 b c)=xor4 (u b) (v c)) :
    Counterexample (s.map (moveCell u v).toEmbedding) := by
  refine ⟨?_,fun term=>bad.2 (residual_pullback (Xor84ShortGlobal.inner_mapped s u v w law) term)⟩
  obtain ⟨i,lin⟩:=Xor84ShortGlobal.common_linear u v w law
  let act : Fin 13:=⟨i.val,by have := i.isLt; omega⟩
  apply hits_after_relabelling bad.1 act (0,u 0,v 0,0)
  rintro ⟨a,b,c,d⟩
  change (a,u b,v c,d)=Xor84Incidence.shift (action act (a,b,c,d)) (0,u 0,v 0,0)
  have small : act.val<6 := i.isLt
  have z : ∀ x : Q, xor4 x 0=x := by decide +kernel
  simp only [action,if_pos small,Xor84Incidence.shift,z]
  exact Prod.ext rfl (Prod.ext (lin b).1 (Prod.ext (lin c).2 rfl))
end Xor84Hitting
end

-- Xor84HittingReduction
section
namespace Xor84Hitting
open Sudoku81 Xor84Global.Blockers Xor84ShortPanel
theorem normalize_counterexample (s : Finset Cell) (hd : Counterexample s)
    (k : Pair) (five : (selected s true k).card=5) :
    ∃ t : Finset Cell, Counterexample t ∧ t.card=s.card ∧
      (∀ j, (selected t true j).card=(selected s true j).card) ∧
      ∀ b c : Q, (k.1,b,c,k.2) ∈ t ↔ canonical.testBit (pairIndex (b,c))=true := by
  let localSet := selected s true k
  have shape : (panelMask localSet).val ∈ shapes :=
    (shape_or_six_of_short hd.1 true k).resolve_right (by omega)
  obtain ⟨move,hm,he⟩ := moves_cover _ shape
  obtain ⟨hr,hc,hw,comm,bits⟩ := moves_valid move hm
  let u := Equiv.ofBijective (fromCode move.rows) hr
  let v := Equiv.ofBijective (fromCode move.cols) hc
  let w := Equiv.ofBijective (fromCode move.digits) hw
  refine ⟨s.map (moveCell u v).toEmbedding, inner_preserves hd u v w comm,
    Finset.card_map _, outer_counts_unchanged s u v, ?_⟩
  intro b c
  obtain ⟨i,rfl⟩ := u.surjective b
  obtain ⟨j,rfl⟩ := v.surjective c
  have eq := bits i j
  rw [he] at eq
  rw [Finset.mem_map_equiv]
  change (k.1,u.symm (u i),v.symm (v j),k.2) ∈ s ↔ _
  rw [u.symm_apply_apply,v.symm_apply_apply]
  change (k.1,i,j,k.2) ∈ s ↔ canonical.testBit (pairIndex (fromCode move.rows i,fromCode move.cols j))=true
  rw [←eq]
  simpa [localSet,selected,slot] using (panelMask_bit localSet (i,j)).symm
end Xor84Hitting
end
open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Global Xor84PublicCases.Xor84Hitting
theorem solution (c : Fin 64) (k : Pair) (free : (marks c).count k=0) :
  (∀ s : Finset Cell, s.card=84 → (∀ j : Pair, (selected s true j).card=5+(marks c).count j) → (∀ b d : Q, (k.1,b,d,k.2) ∈ s ↔ canonical.testBit (pairIndex (b,d))=true) → ¬Counterexample s) ↔
  (∀ s : Finset Cell, s.card=84 → (∀ j : Pair, (selected s true j).card=5+(marks c).count j) → ¬Counterexample s) := by
  constructor
  · intro pinned s size weights bad
    have five : (selected s true k).card=5 := by simpa only [free,Nat.add_zero] using weights k
    obtain ⟨t,tbad,tsize,same,pin⟩:=Xor84Hitting.normalize_counterexample s bad k five
    exact pinned t (tsize.trans size) (fun j=>(same j).trans (weights j)) pin tbad
  · intro unpinned s size weights _
    exact unpinned s size weights
#print axioms solution
