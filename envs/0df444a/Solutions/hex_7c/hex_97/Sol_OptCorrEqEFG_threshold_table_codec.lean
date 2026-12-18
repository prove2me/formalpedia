-- Prove2me | solution 1 for OptCorrEqEFG.threshold_table_codec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:41:46.426783+00:00
-- url     : https://prove2.me/submissions/e4c443e7-ecc7-4220-a14d-6399cad2c50c

import Mathlib
import Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat

set_option autoImplicit false
open OptCorrEqEFG Turing.MultiTapeTM
namespace FlatRead
abbrev Bits := List Bool

/-- The position of the first unescaped terminator in groups of four bits. -/
def units (w : Bits) : ℕ :=
  ((List.range (w.length+1)).map (fun j => w.getD (4*j) false)).idxOf false

def boundary (w : Bits) : ℕ := 4*units w+2
def skip (w : Bits) := w.drop (boundary w)
def first (w : Bits) := w.take (boundary w)
def field (w : Bits) (j : ℕ) := first (skip^[j] w)

def column (w : Bits) (k : ℕ) := (List.range (units w)).map (fun j => w.getD (4*j+k) false)
def natural (w : Bits) := ofBits (column w 3)
def limited (bound : ℕ) (w : Bits) := min bound (natural w)
def ratNum (w : Bits) : ℤ :=
  let bits := column w 3
  let pos := (column w 2).idxOf true
  let n := ofBits ((bits.take pos).drop 1)
  if bits.getD 0 false then -(n : ℤ) else (n : ℤ)

def ratDen (w : Bits) := ofBits ((column w 3).drop ((column w 2).idxOf true + 1))
def rational (w : Bits) : ℚ := Rat.divInt (ratNum w) (ratDen w)

open ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ Bits}
private theorem idxBit {s : γ → Bits} (b : Bool) (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun k => (s k).idxOf b) input encUnary :=
  idxOfWithInput (bitsToList.comp h) (const b)

@[local fun_prop] private theorem pUnits {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => units (s x)) input encUnary := by
  unfold units;apply idxBit
  apply mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · exact bitsGetDWithInput (h.comp (fst _ _)) (by fun_prop) false

@[local fun_prop] private theorem pBoundary {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => boundary (s x)) input encUnary := by unfold boundary;fun_prop

private theorem pSkip : ComputableTidilyInPolyTime skip encBits encBits :=
  bitsDropWithInput id' (pBoundary id')
private theorem pFirst : ComputableTidilyInPolyTime first encBits encBits :=
  bitsTakeWithInput id' (pBoundary id')
@[local fun_prop] private theorem pField {s : γ → Bits} {j : γ → ℕ}
    (h : ComputableTidilyInPolyTime s input encBits) (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => field (s x) (j x)) input encBits := by
  apply pFirst.comp
  apply iterate_of_bounded_growth hj h pSkip (growth:=0)
  intro w;simp [encBits,skip]

@[local fun_prop] private theorem pColumn {s : γ → Bits} {k : γ → ℕ}
    (h : ComputableTidilyInPolyTime s input encBits) (hk : ComputableTidilyInPolyTime k input encUnary) :
    ComputableTidilyInPolyTime (fun x => column (s x) (k x)) input encBits := by
  unfold column
  apply mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · apply bitsGetDWithInput (h.comp (fst _ _)) _ false
    fun_prop

@[local fun_prop] private theorem pNatural {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => natural (s x)) input encNat :=
  bitsToNat.comp (pColumn h (const 3))

@[local fun_prop] private theorem pLimited {s : γ → Bits} {b : γ → ℕ}
    (hb : ComputableTidilyInPolyTime b input encUnary) (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => limited (b x) (s x)) input encUnary :=
  ComputableInPolyTime.binary_min_unary.tidy.comp (hb.prod (pNatural h))
end FlatRead

namespace FlatRead
open ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ Bits}

@[local fun_prop] private theorem pDen {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => ratDen (s x)) input encNat := by
  apply bitsToNat.comp
  apply bitsDropWithInput (pColumn h (const 3))
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp (idxBit true (pColumn h (const 2)))

private theorem pNum {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => ratNum (s x)) input encIntBin := by
  have hi := idxBit true (pColumn h (const 2))
  have hn := bitsToNat.comp (bitsDropWithInput (bitsTakeWithInput (pColumn h (const 3)) hi) (const 1))
  have hs := bitsGetDWithInput (pColumn h (const 3)) (const 0) false
  have hu := ComputableTidilyInPolyTime.intBin_natCast.comp hn
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.of_tidy hs) (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.intBin_neg.comp hu)) (ComputableInPolyTime.of_tidy hu)).tidy

private theorem buildRat : ComputableInPolyTime (fun p : ℤ × ℕ => Rat.divInt p.1 p.2)
    (encPair encIntBin encNat) Encoding.encRat := by
  let red := fun p : ℤ × ℕ => (p.1 / ((p.1.natAbs.gcd p.2 : ℕ) : ℤ), p.2 / p.1.natAbs.gcd p.2)
  have hred : ComputableInPolyTime red (encPair encIntBin encNat) (encPair encIntBin encNat) :=
    ComputableInPolyTime.reduce_polytime
  apply ComputableInPolyTime.rat_of_numDen (g:=fun p => if p.2=0 then (0,1) else red p)
  · fun_prop
  · rintro ⟨z,d⟩;dsimp only
    by_cases hd : d=0
    · simp [hd]
    · rw [if_neg hd,Rat.divInt_ofNat];simp [mkRat,hd,red,ComputableInPolyTime.rat_normalize_numDen]

private theorem pRational {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => rational (s x)) input Encoding.encRat :=
  buildRat.tidy.comp (g := fun x => (ratNum (s x),ratDen (s x))) ((pNum (s:=s) h).prod (pDen (s:=s) h))
end FlatRead

namespace FlatRead
abbrev Letter := Bool × Bool
private def frameBits (l : List Letter) : Bits :=
  l.flatMap (fun p => [true,true,p.1,p.2]) ++ [false,false]

private theorem frame_len (l : List Letter) : (frameBits l).length = 4*l.length+2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (frameBits l).length+1+1+1+1 = 4*(l.length+1)+2
    omega

private theorem marker (l : List Letter) (s : Bits) (j : ℕ) (hj : j ≤ l.length) :
    (frameBits l ++ s).getD (4*j) false = decide (j < l.length) := by
  induction l generalizing j with
  | nil => have : j=0 := by simpa using hj
           subst j;rfl
  | cons p l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (frameBits l ++ s).getD (4*j) false = _ 
      simpa using ih j (by simpa using hj)

private theorem idx_prefix {l : List Bool} {k : ℕ} (hk : k<l.length)
    (hbit : ∀ j ≤ k, l.getD j false = decide (j<k)) : l.idxOf false=k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b t ih =>
    cases k with
    | zero => have h := hbit 0 le_rfl;simp at h;simp [h,List.idxOf_cons]
    | succ k =>
      have hb := hbit 0 (Nat.zero_le _)
      have ht : t.idxOf false = k := ih (by simpa using hk) (fun j hj => by
        have h := hbit (j+1) (Nat.succ_le_succ hj)
        simpa using h)
      simp at hb;simp [hb,List.idxOf_cons,ht]

private theorem units_frame (l : List Letter) (s : Bits) : units (frameBits l ++ s) = l.length := by
  unfold units
  have hb : l.length < (frameBits l ++ s).length+1 := by simp [frame_len];omega
  apply idx_prefix (by simpa using hb)
  intro j hj
  have hj' : j < (frameBits l ++ s).length+1 := lt_of_le_of_lt hj hb
  rw [List.getD_eq_getElem _ _ (by simpa using hj')]
  simpa using marker l s j hj

private theorem skip_frame (l : List Letter) (s : Bits) : skip (frameBits l ++ s) = s := by
  simp [skip,boundary,units_frame,← frame_len]

private theorem first_frame (l : List Letter) (s : Bits) : first (frameBits l ++ s) = frameBits l := by
  simp [first,boundary,units_frame,← frame_len]

private theorem field_correct (ls : List (List Letter)) {j : ℕ} (hj : j < ls.length) :
    field (ls.flatMap frameBits) j = frameBits ls[j] := by
  induction ls generalizing j with
  | nil => simp at hj
  | cons l ls ih =>
    cases j with
    | zero => unfold field;simp [first_frame]
    | succ j =>
      unfold field;rw [Function.iterate_succ_apply,List.flatMap_cons,skip_frame]
      exact ih (by simpa using hj)

private theorem dataAt (l : List Letter) (j : ℕ) (hj : j < l.length) :
    (frameBits l).getD (4*j+2) false = l[j].1 ∧ (frameBits l).getD (4*j+3) false = l[j].2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons p l ih =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have h2 : 4*(j+1)+2 = (4*j+2)+4 := by omega
      have h3 : 4*(j+1)+3 = (4*j+3)+4 := by omega
      rw [h2,h3]
      exact ih j (by simpa using hj)

private theorem column_frame (l : List Letter) :
    column (frameBits l) 2 = l.map Prod.fst ∧ column (frameBits l) 3 = l.map Prod.snd := by
  have hu := units_frame l [];simp only [List.append_nil] at hu
  unfold column;rw [hu]
  constructor
  · apply List.ext_getElem; · simp
    intro j h _;simp only [List.length_map,List.length_range] at h
    simpa using (dataAt l j h).1
  · apply List.ext_getElem; · simp
    intro j h _;simp only [List.length_map,List.length_range] at h
    simpa using (dataAt l j h).2

private theorem bitsValue (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => simpa [Nat.bits_append_bit n b h,ofBits] using congrArg (Nat.bit b) ih

private def natLetters (n : ℕ) : List Letter := n.bits.map fun b => (false,b)
private def ratLetters (q : ℚ) : List Letter :=
  (false,decide (q.num < 0)) :: natLetters q.num.natAbs ++ [(true,false)] ++ natLetters q.den
private theorem nat_correct (n : ℕ) : natural (frameBits (natLetters n)) = n := by
  simp [natural,(column_frame _).2,natLetters,bitsValue]
end FlatRead

namespace FlatRead
private theorem idxRep (n : ℕ) (tail : Bits) :
    (List.replicate n false ++ true :: tail).idxOf true = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,List.idxOf_cons,ih]

private theorem absSign (z : ℤ) : (if decide (z < 0) then -(z.natAbs : ℤ) else (z.natAbs : ℤ)) = z := by
  by_cases h : z < 0
  · simp [h,Int.natCast_natAbs,abs_of_nonpos h.le]
  · simp [h,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]

private theorem ratReads (q : ℚ) :
    ratNum (frameBits (ratLetters q)) = q.num ∧ ratDen (frameBits (ratLetters q)) = q.den := by
  have hi : (column (frameBits (ratLetters q)) 2).idxOf true = 1+q.num.natAbs.bits.length := by
    rw [(column_frame _).1]
    simp [ratLetters,natLetters,List.idxOf_cons,List.map_const',idxRep,Nat.add_comm]
  have lo : column (frameBits (ratLetters q)) 3 =
      decide (q.num<0) :: q.num.natAbs.bits ++ false :: q.den.bits := by
    rw [(column_frame _).2];simp [ratLetters,natLetters]
  unfold ratNum ratDen
  rw [hi,lo]
  have takeNum (a : Bool) (b d : Bits) : ((a :: b ++ false :: d).take (1+b.length)).drop 1 = b := by
    rw [Nat.add_comm];simp
  have dropDen (a : Bool) (b d : Bits) : (a :: b ++ false :: d).drop (1+b.length+1) = d := by
    simp [List.drop_succ_cons,List.drop_append]
  simp only [takeNum,dropDen,bitsValue];exact ⟨absSign _,trivial⟩


private theorem rat_correct (q : ℚ) : rational (frameBits (ratLetters q)) = q := by
  unfold rational;rw [(ratReads q).1,(ratReads q).2,Rat.divInt_eq_div]
  exact_mod_cast (Rat.num_div_den q)

end FlatRead

namespace FlatRead
private def nm (n : ℕ) := frameBits (natLetters n)
private def rat (q : ℚ) := frameBits (ratLetters q)
private def seq {α : Type} (f : α → Bits) (l : List α) := nm l.length ++ l.flatMap f
open ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ Bits}
private theorem concat_bits {α : Type} {ea : α ↪ Bits} {l : γ → List α} {f : γ → α → Bits}
    (hl : ComputableTidilyInPolyTime l input (encList ea))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2) (encPair input ea) encBits) :
    ComputableTidilyInPolyTime (fun k => (l k).flatMap (f k)) input encBits :=
  listToBits.comp (flatMapWithInput hl (bitsToList.comp hf))
private def digits (n : ℕ) : Bits := n.bits.flatMap fun b => [true,true,false,b]
private theorem pdigits : ComputableTidilyInPolyTime digits encNat encBits :=
  concat_bits (bitsToList.comp natBits)
    (show ComputableTidilyInPolyTime (fun p : ℕ × Bool => [true,true,false,p.2]) (encPair encNat encBool) encBits by fun_prop)
@[local fun_prop] private theorem pnm {f : γ → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary) :
    ComputableTidilyInPolyTime (fun x => nm (f x)) input encBits := by
  have he (n : ℕ) : nm n = digits n ++ [false,false] := by simp [nm,frameBits,natLetters,digits,List.flatMap_map,Function.comp_def]
  simp only [he]
  exact bitsAppend (pdigits.comp (unary_to_binary.comp hf)) (const _)
@[local fun_prop] private theorem prat {f : γ → ℚ} (hf : ComputableTidilyInPolyTime f input Encoding.encRat) :
    ComputableTidilyInPolyTime (fun x => rat (f x)) input encBits := by
  have he (q : ℚ) : rat q =
    [true,true,false,decide (q.num<0)] ++ digits q.num.natAbs ++
      [true,true,true,false] ++ digits q.den ++ [false,false] := by
    simp [rat,ratLetters,frameBits,natLetters,digits,List.flatMap_map,Function.comp_def,List.flatMap_append,List.append_assoc]
  simp only [he]
  have hn := ComputableInPolyTime.rat_num.tidy.comp hf
  have hb := intBin_isNeg.comp hn
  have ha := intBin_natAbs.comp hn
  have hd := ComputableInPolyTime.rat_den.tidy.comp hf
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (by fun_prop) (pdigits.comp ha)) (const _)) (pdigits.comp hd)) (const _)

@[local fun_prop] private theorem pseq {α : Type} {ea : α ↪ Bits} {l : γ → List α} {f : γ → α → Bits}
    (hl : ComputableTidilyInPolyTime l input (encList ea))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2) (encPair input ea) encBits) :
    ComputableTidilyInPolyTime (fun k => seq (f k) (l k)) input encBits :=
  bitsAppend (pnm ((length_list ea).comp hl)) (concat_bits hl hf)

end FlatRead
namespace FlatRead


private def wn (n : ℕ) : Bits := digits n ++ [false,false]
private def wr (neg : Bool) (num den : ℕ) : Bits :=
  [true,true,false,neg] ++ digits num ++ [true,true,true,false] ++ digits den ++ [false,false]
private def wl {α : Type} (f : α → Bits) (l : List α) : Bits := wn l.length ++ l.flatMap f
private theorem bits_nat (n : ℕ) : Computability.encodeNat n = n.bits := by
  have hp (p : PosNum) : Computability.encodePosNum p = (p : ℕ).bits := by
    induction p with
    | one => rfl
    | bit1 p ih => simp [Computability.encodePosNum,PosNum.cast_bit1,← two_mul,ih]
    | bit0 p ih => simp [Computability.encodePosNum,PosNum.cast_bit0,← two_mul,ih,(PosNum.to_nat_pos p).ne']
  have h (q : Num) : Computability.encodeNum q = (q : ℕ).bits := by cases q with
    | zero => rfl
    | pos p => exact hp p
  simpa [Computability.encodeNat] using h (n : Num)

private def word (s : List OnlineCRS.Combine.Sym) := s.flatMap EFGData.symBits
private theorem word_app (s t) : word (s++t) = word s ++ word t := List.flatMap_append ..
private theorem digit_eq (l : Bits) : ((l.map OnlineCRS.Combine.bit).flatMap (fun s =>
    [3,s])).flatMap EFGData.symBits = l.flatMap (fun b => [true,true,false,b]) := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih,List.flatMap_append,OnlineCRS.Combine.bit,EFGData.symBits]
private theorem word_nat (n : ℕ) : word (FixpReciprocal.fNat n) = wn n := by
  unfold word FixpReciprocal.fNat FixpReciprocal.frame OnlineCRS.Combine.encNat wn digits
  rw [List.flatMap_append,digit_eq,bits_nat];rfl
private theorem word_rat (q : ℚ) :
    word (FixpReciprocal.fRat q) = wr (decide (q.num < 0)) q.num.natAbs q.den := by
  unfold word FixpReciprocal.fRat FixpReciprocal.frame OnlineCRS.Combine.encRat OnlineCRS.Combine.encInt OnlineCRS.Combine.encNat wr digits
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,digit_eq,bits_nat]
  cases h : decide (q.num < 0) <;> simp [OnlineCRS.Combine.bit,EFGData.symBits,List.append_assoc]
private theorem word_list {α : Type} (f : α → List OnlineCRS.Combine.Sym) (l : List α) :
    word (FixpReciprocal.fList f l) = wl (fun a => word (f a)) l := by
  rw [FixpReciprocal.fList,word_app,word_nat,wl];simp [word,List.flatMap_assoc]


private theorem wn_eq (n : ℕ) : wn n = nm n := by
  simp [wn,nm,digits,frameBits,natLetters,List.flatMap_map,Function.comp_def]
private theorem wr_eq (q : ℚ) : wr (decide (q.num<0)) q.num.natAbs q.den = rat q := by
  simp [wr,rat,digits,frameBits,ratLetters,natLetters,List.flatMap_map,List.flatMap_append,Function.comp_def,List.append_assoc]
private theorem word_nm (n : ℕ) : word (FixpReciprocal.fNat n) = nm n := (word_nat _).trans (wn_eq _)
private theorem word_rq (q : ℚ) : word (FixpReciprocal.fRat q) = rat q := (word_rat _).trans (wr_eq _)
private theorem word_seq {α : Type} (f : α → List OnlineCRS.Combine.Sym) (l : List α) :
    word (FixpReciprocal.fList f l) = seq (fun a => word (f a)) l := by
  rw [word_list];unfold wl seq;rw [wn_eq]


end FlatRead
namespace FlatRead
open OptCorrEqEFG
private def headN (s : Bits) := natural (first s)
private def headQ (s : Bits) := rational (first s)
private def count (s : Bits) := min s.length (headN s)
private def listEnd (step : Bits → Bits) (s : Bits) := step^[count s] (skip s)
private def readList {α : Type} (read : Bits → α) (step : Bits → Bits) (s : Bits) :=
  (List.range (count s)).map (fun j => read (step^[j] (skip s)))
private def readKind (s : Bits) : FlatKind :=
  if headN s=0 then .leaf (readList headQ skip (skip s)) else
  if headN s=1 then .chance else .player (headN (skip s)) (headN (skip (skip s)))
private def kindEnd (s : Bits) :=
  if headN s=0 then listEnd skip (skip s) else if headN s=1 then skip s else skip (skip (skip s))
private def readEdge (s : Bits) : Option (ℕ × (ℚ ⊕ ℕ)) :=
  if headN s=0 then none else
    some (headN (skip s),if headN s=1 then .inl (headQ (skip (skip s))) else .inr (headN (skip (skip s))))
private def edgeEnd (s : Bits) := if headN s=0 then skip s else skip (skip (skip s))
private def readRow (s : Bits) := (readKind s,readEdge (kindEnd s))
private def rowEnd (s : Bits) := edgeEnd (kindEnd s)
private def rowStart (w : Bits) := listEnd (listEnd skip) (skip w)
private def weightStart (w : Bits) := listEnd rowEnd (rowStart w)
private def readGame (w : Bits) : EFGData :=
  ⟨headN w,readList (readList headN skip) (listEnd skip) (skip w),
    readList readRow rowEnd (rowStart w)⟩
private def readThreshold (w : Bits) : ThrData :=
  ⟨readGame w,readList headQ skip (weightStart w),headQ (listEnd skip (weightStart w))⟩

/-- Parsing the code of a single field, with an arbitrary continuation. -/
private def Parses {α : Type} (encode : α → Bits) (read : Bits → α) (step : Bits → Bits) :=
  ∀ a rest, read (encode a ++ rest) = a ∧ step (encode a ++ rest) = rest

private theorem nat_parses : Parses nm headN skip := by
  intro n s
  exact ⟨by unfold headN nm;rw [first_frame,nat_correct],skip_frame ..⟩
private theorem rat_parses : Parses rat headQ skip := by
  intro q s
  exact ⟨by unfold headQ rat;rw [first_frame,rat_correct],skip_frame ..⟩

private theorem seq_parses {α : Type} {e : α → Bits} {rd : Bits → α} {st : Bits → Bits}
    (h : Parses e rd st) (hn : ∀ x, (e x).length ≥ 1) :
    Parses (seq e) (readList rd st) (listEnd st) := by
  have hl (l : List α) : l.length ≤ (l.flatMap e).length := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons];have := hn x;omega
  have hst (l : List α) (s : Bits) : st^[l.length] (l.flatMap e ++ s) = s := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,(h _ _).2,ih]
  have hget (l : List α) (s : Bits) {j : ℕ} (hj : j < l.length) :
      rd (st^[j] (l.flatMap e ++ s)) = l[j] := by
    induction l generalizing j with
    | nil => simp at hj
    | cons x xs ih =>
      cases j with
      | zero => simpa [List.flatMap_cons,List.append_assoc] using (h x (xs.flatMap e ++ s)).1
      | succ j =>
        rw [Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,(h x _).2]
        exact ih (by simpa using hj)
  intro l s
  rw [seq,List.append_assoc]
  have hlen := hl l
  have hc : count (nm l.length ++ (l.flatMap e ++ s)) = l.length := by
    unfold count;rw [(nat_parses ..).1,min_eq_right];simp only [List.length_append];omega
  simp only [readList,listEnd,hc,(nat_parses ..).2]
  refine ⟨?_,hst l s⟩
  apply List.ext_getElem
  · simp
  · intro j hj hj';rw [List.getElem_map,List.getElem_range,hget l s hj']

private theorem wn_pos (n : ℕ) : 1 ≤ (nm n).length := by simp [nm,frame_len]
private theorem wr_pos (q : ℚ) : 1 ≤ (rat q).length := by simp [rat,frame_len]
private theorem seq_pos {α : Type} (e : α → Bits) (l : List α) : 1 ≤ (seq e l).length := by
  unfold seq;rw [List.length_append];have := wn_pos l.length;omega

private def kindBits : FlatKind → Bits
  | .leaf u => nm 0 ++ seq rat u
  | .chance => nm 1
  | .player i I => nm 2 ++ nm i ++ nm I
private def edgeBits : Option (ℕ × (ℚ ⊕ ℕ)) → Bits
  | none => nm 0
  | some (p,.inl q) => nm 1 ++ nm p ++ rat q
  | some (p,.inr a) => nm 2 ++ nm p ++ nm a
private def rowBits (r : FlatKind × Option (ℕ × (ℚ ⊕ ℕ))) := kindBits r.1 ++ edgeBits r.2
private theorem kind_parses : Parses kindBits readKind kindEnd := by
  intro a s;cases a <;>
    simp [kindBits,readKind,kindEnd,List.append_assoc,(nat_parses ..).1,(nat_parses ..).2,
      (seq_parses rat_parses wr_pos ..).1,(seq_parses rat_parses wr_pos ..).2]
private theorem edge_parses : Parses edgeBits readEdge edgeEnd := by
  intro a s
  rcases a with _|⟨p,q|j⟩ <;>
    simp [edgeBits,readEdge,edgeEnd,List.append_assoc,(nat_parses ..).1,(nat_parses ..).2,(rat_parses ..).1]
  all_goals exact (rat_parses ..).2
private theorem row_parses : Parses rowBits readRow rowEnd := by
  rintro ⟨k,l⟩ s
  simp [readRow,rowEnd,rowBits,List.append_assoc,(kind_parses ..).1,(kind_parses ..).2,(edge_parses ..).1,(edge_parses ..).2]
private theorem row_pos (r : FlatKind × Option (ℕ × (ℚ ⊕ ℕ))) : 1 ≤ (rowBits r).length := by
  obtain ⟨k,l⟩ := r
  cases k <;> simp [rowBits,kindBits,nm,frame_len] <;> omega

private theorem row_code (r : FlatKind × Option (ℕ × (ℚ ⊕ ℕ))) : word (EFGData.encNode r) = rowBits r := by
  rcases r with ⟨k,(_|⟨p,q|j⟩)⟩ <;> cases k <;>
    simp [EFGData.encNode,EFGData.encKind,EFGData.encEdge,word_app,word_nm,word_rq,word_seq,rowBits,kindBits,edgeBits]
private theorem thr_expand (x : ThrData) : x.encBool =
    nm x.game.n ++ seq (seq nm) x.game.acts ++ seq rowBits x.game.nodes ++ seq rat x.obj ++ rat x.thr := by
  change word _ = _
  simp [ThrData.encSym,EFGData.encData,word_app,word_nm,word_rq,word_seq,row_code]
private theorem threshold_parses (x : ThrData) : readThreshold x.encBool = x := by
  rcases x with ⟨⟨n,acts,nodes⟩,obj,thr⟩
  rw [thr_expand]
  have hn := seq_parses (seq_parses nat_parses wn_pos) (seq_pos nm)
  have hr := seq_parses row_parses row_pos
  have hq := seq_parses rat_parses wr_pos
  simp only [readThreshold,readGame,rowStart,weightStart,List.append_assoc,(nat_parses ..).1,
    (nat_parses ..).2,(hn ..).1,(hn ..).2,(hr ..).1,(hr ..).2,(hq ..).1,(hq ..).2]
  exact congrArg _ (by simpa using (rat_parses thr []).1)
end FlatRead
namespace OptBounds
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (h : G.WellFormed)
include h in
private theorem info_le (i : Fin G.n) : G.numInfo i ≤ Fintype.card V := by
  let f (I : Fin (G.numInfo i)) := Classical.choose (h.info_nonempty i I.val I.isLt)
  have hf (I : Fin (G.numInfo i)) : G.kind (f I) = .player i I.val :=
    Classical.choose_spec (h.info_nonempty i I.val I.isLt)
  have hi : Function.Injective f := by
    intro a b he
    have ha := hf a
    rw [he,hf b] at ha
    exact Fin.ext (NodeKind.player.inj ha).2.symm
  simpa using Fintype.card_le_of_injective f hi
include h in
private theorem act_le (i : Fin G.n) (I : ℕ) (hI : I < G.numInfo i) : G.numAct i I ≤ Fintype.card V := by
  obtain ⟨u,hu⟩ := h.info_nonempty i I hI
  have H := (h.player_node u i I hu).2.2.2
  let f (a : Fin (G.numAct i I)) := Classical.choose (H a.val a.isLt).exists
  have hf (a : Fin (G.numAct i I)) : G.inEdge (f a) = some (u,.inr a.val) :=
    Classical.choose_spec (H a.val a.isLt).exists
  have hi : Function.Injective f := by
    intro a b he
    have hh := hf a
    rw [he,hf b] at hh
    simpa [Fin.ext_iff] using hh.symm
  simpa using Fintype.card_le_of_injective f hi
include h in
private theorem label_le {v u : V} {a : ℕ} (he : G.inEdge v = some (u,.inr a)) : a < Fintype.card V := by
  cases heq : G.kind u with
  | leaf x => exact False.elim (h.leaf_noChild v u _ he ⟨x,heq⟩)
  | chance =>
    obtain ⟨q,hh,_⟩ := h.chance_label v u _ he heq
    cases hh
  | player i I =>
    obtain ⟨hi,_,hl,_⟩ := h.player_node u i I heq
    obtain ⟨b,eq,lt⟩ := hl v _ he
    cases eq
    exact lt.trans_le (act_le G h i I hi)

private def Bounded (d : EFGData) (B : ℕ) : Prop :=
  d.n ≤ B ∧
  (∀ a ∈ d.acts, ∀ n ∈ a, n ≤ B) ∧
  ∀ r ∈ d.nodes,
    (match r.1 with | .player i I => i ≤ B ∧ I ≤ B | _ => True) ∧
    (match r.2 with | some (p,.inl _) => p ≤ B | some (p,.inr a) => p ≤ B ∧ a ≤ B | none => True)

private theorem bounded {d : EFGData} (hd : d.Valid) {B : ℕ} (hn : d.acts.length ≤ B) (hv : d.nodes.length ≤ B) :
    Bounded d B := by
  rcases hd with ⟨hn',hk,he,hg,hp⟩
  refine ⟨hn' ▸ hn,?_,?_⟩
  · intro l hl n hn
    obtain ⟨i,hi,hil⟩ := List.getElem_of_mem hl
    obtain ⟨j,hj,hjn⟩ := List.getElem_of_mem hn
    let p : Fin d.n := ⟨i,hn' ▸ hi⟩
    have acts : d.toEFG.acts p = l := by
      change d.acts.getD i [] = l;rw [List.getD_eq_getElem _ _ hi];exact hil
    have hj' : j < d.toEFG.numInfo p := by simpa [EFG.numInfo,acts] using hj
    have eq : d.toEFG.numAct p j = n := by change (d.toEFG.acts p).getD j 0 = n;rw [acts,List.getD_eq_getElem _ _ hj,hjn]
    have hh := act_le _ hg p j hj'
    rw [eq,Fintype.card_fin] at hh
    exact hh.trans hv
  · intro r hr
    obtain ⟨k,hk',hkr⟩ := List.getElem_of_mem hr
    let v : Fin d.nodes.length := ⟨k,hk'⟩
    have flat : d.nodes.get v = r := hkr
    constructor
    · cases e : r.1 with
      | leaf u | chance => trivial
      | player i I =>
        have hpl := hk r hr
        rw [e] at hpl;change i < d.n at hpl
        let p : Fin d.n := ⟨i,hpl⟩
        have hin : d.toEFG.InInfo p I v := by unfold EFG.InInfo;change (match (d.nodes.get v).1 with | .leaf x => NodeKind.leaf (fun i : Fin d.n => x.getD i.val 0) | .chance => .chance | .player j J => if hh : j<d.n then .player ⟨j,hh⟩ J else .chance) = _;simp only [flat,e,dif_pos hpl];rfl
        have hI := (hg.player_node v p I hin).1
        have hinfo := info_le _ hg p
        rw [Fintype.card_fin] at hinfo
        exact ⟨hpl.le.trans (hn' ▸ hn),hI.le.trans (hinfo.trans hv)⟩
    · cases e : r.2 with
      | none => trivial
      | some z =>
        obtain ⟨p,l⟩ := z
        have hpar := he v p l (flat ▸ e)
        have hlt : p < d.nodes.length := hpar.trans v.isLt
        cases l with
        | inl q => exact hlt.le.trans hv
        | inr a =>
          refine ⟨hlt.le.trans hv,?_⟩
          have hactual : d.toEFG.inEdge v = some (⟨p,hlt⟩,.inr a) := by
            change (match (d.nodes.get v).2 with | none => none | some (j,l) => if hh : j < d.nodes.length then some (⟨j,hh⟩,l) else none) = some ((⟨p,hlt⟩ : Fin d.nodes.length),.inr a);simp only [flat,e,dif_pos hlt]
          have hh := label_le _ hg hactual;rw [Fintype.card_fin] at hh
          exact hh.le.trans hv
end OptBounds
namespace FlatRead
open GameTables ComputableTidilyInPolyTime
private abbrev eKindB := encPair encUnary (encPair (encList Encoding.encRat) (encPair encNat encNat))
private abbrev eEdgeB := encPair encUnary (encPair encNat (encPair Encoding.encRat encNat))
private abbrev eRowB := encPair eKindB eEdgeB
private abbrev eDataB := encPair encNat (encPair (encList (encList encNat))
  (encPair (encList eRowB) (encPair (encList Encoding.encRat) Encoding.encRat)))
variable {γ : Type} {input : γ ↪ Bits}
attribute [local fun_prop] pSkip pFirst pNatural pRational pLimited
@[local fun_prop] private theorem pheadN : ComputableTidilyInPolyTime headN encBits encNat := pNatural pFirst
@[local fun_prop] private theorem pheadQ : ComputableTidilyInPolyTime headQ encBits Encoding.encRat := pRational pFirst
@[local fun_prop] private theorem pcount : ComputableTidilyInPolyTime count encBits encUnary := by
  exact pLimited (by fun_prop) pFirst

private abbrev Shrinks (st : Bits → Bits) := ∀ s, (st s).length ≤ s.length
private theorem shSkip : Shrinks skip := by intro s;simp [skip]
private theorem shIter {st : Bits → Bits} (hs : Shrinks st) (j : ℕ) : Shrinks (st^[j]) := by
  induction j with
  | zero => intro s;rfl
  | succ j ih => intro s;rw [Function.iterate_succ_apply];exact (ih _).trans (hs s)
private theorem shEnd {st : Bits → Bits} (hs : Shrinks st) : Shrinks (listEnd st) :=
  fun s => (shIter hs (count s) _).trans (shSkip _)
private theorem pIter {w : γ → Bits} {j : γ → ℕ} {st : Bits → Bits}
    (hw : ComputableTidilyInPolyTime w input encBits) (hj : ComputableTidilyInPolyTime j input encUnary)
    (hs : ComputableTidilyInPolyTime st encBits encBits) (hc : Shrinks st) :
    ComputableTidilyInPolyTime (fun x => st^[j x] (w x)) input encBits :=
  iterate_of_bounded_growth hj hw hs (growth:=0) (fun s => by simpa [encBits] using hc s)
private theorem pEnd {st : Bits → Bits} (hs : ComputableTidilyInPolyTime st encBits encBits) (hc : Shrinks st) :
    ComputableTidilyInPolyTime (listEnd st) encBits encBits := pIter pSkip pcount hs hc
private theorem pRead {α : Type} {ea : α ↪ Bits} {rd : Bits → α} {st : Bits → Bits}
    (hr : ComputableTidilyInPolyTime rd encBits ea) (hs : ComputableTidilyInPolyTime st encBits encBits)
    (hc : Shrinks st) : ComputableTidilyInPolyTime (readList rd st) encBits (encList ea) := by
  unfold readList
  apply mapWithInput (encA:=encUnary)
  · fun_prop
  · apply hr.comp
    exact pIter (pSkip.comp (fst _ _)) (snd _ _) hs hc

private theorem map_read {α β : Type} (f : α → β) (r : Bits → α) (s : Bits → Bits) (w : Bits) :
    (readList r s w).map f = readList (f ∘ r) s w := by simp only [readList,List.map_map,Function.comp_def]

private theorem pkind : ComputableTidilyInPolyTime (fun s => kind (readKind s)) encBits eKindB := by
  have eq (s : Bits) : kind (readKind s) = if headN s=0 then (0,readList headQ skip (skip s),0,0) else
      if headN s=1 then (1,[],0,0) else (2,[],headN (skip s),headN (skip (skip s))) := by
    by_cases h : headN s=0 <;> by_cases j : headN s=1 <;> simp [readKind,h,j,kind]
  simp only [eq]
  apply ite_decide (decide_eq' (encB:=encNat) pheadN (const 0))
  · have hl := (pRead pheadQ pSkip shSkip).comp pSkip
    fun_prop
  apply ite_decide (decide_eq' (encB:=encNat) pheadN (const 1)) (const _)
  fun_prop

private theorem pedge : ComputableTidilyInPolyTime (fun s => edge (readEdge s)) encBits eEdgeB := by
  have he (s : Bits) : edge (readEdge s) = if headN s=0 then (0,0,0,0) else
     if headN s=1 then (1,headN (skip s),headQ (skip (skip s)),0) else (2,headN (skip s),0,headN (skip (skip s))) := by
    by_cases h : headN s=0 <;> by_cases j : headN s=1 <;> simp [readEdge,h,j,edge]
  simp only [he]
  apply ite_decide (decide_eq' (encB:=encNat) pheadN (const 0)) (const _)
  apply ite_decide (decide_eq' (encB:=encNat) pheadN (const 1)) <;> fun_prop

private theorem pkEnd : ComputableTidilyInPolyTime kindEnd encBits encBits := by
  unfold kindEnd
  apply ite_decide (decide_eq' (encB:=encNat) pheadN (const 0)) ((pEnd pSkip shSkip).comp pSkip)
  apply ite_decide (decide_eq' (encB:=encNat) pheadN (const 1)) pSkip
  exact pSkip.comp (pSkip.comp pSkip)
private theorem peEnd : ComputableTidilyInPolyTime edgeEnd encBits encBits := by
  unfold edgeEnd
  exact ite_decide (decide_eq' (encB:=encNat) pheadN (const 0)) pSkip (pSkip.comp (pSkip.comp pSkip))
private theorem shKind : Shrinks kindEnd := by
  intro s;unfold kindEnd;split
  · exact (shEnd shSkip _).trans (shSkip _)
  split
  · exact shSkip _
  · exact (shSkip _).trans ((shSkip _).trans (shSkip _))
private theorem shEdge : Shrinks edgeEnd := by
  intro s;unfold edgeEnd;split
  · exact shSkip _
  · exact (shSkip _).trans ((shSkip _).trans (shSkip _))
private def typedRow (s : Bits) := (kind (readKind s),edge (readEdge (kindEnd s)))
private theorem hActs : ComputableTidilyInPolyTime (fun w => readList (readList headN skip) (listEnd skip) (skip w)) encBits (encList (encList encNat)) := (pRead (pRead pheadN pSkip shSkip) (pEnd pSkip shSkip) (shEnd shSkip)).comp pSkip
private theorem hRow : ComputableTidilyInPolyTime typedRow encBits eRowB := by
  have he := pedge.comp (g:=kindEnd) pkEnd
  have hrow := pkind.prod he
  unfold typedRow
  simpa only [Function.comp_def] using hrow
private theorem hRS : ComputableTidilyInPolyTime rowStart encBits encBits :=
    (pEnd (pEnd pSkip shSkip) (shEnd shSkip)).comp pSkip
private theorem hRE : ComputableTidilyInPolyTime rowEnd encBits encBits := by
  have h := peEnd.comp pkEnd
  unfold rowEnd
  simpa only [Function.comp_def] using h
private theorem hsh : Shrinks rowEnd := fun s => (shEdge _).trans (shKind s)
private theorem hWS : ComputableTidilyInPolyTime weightStart encBits encBits := (pEnd hRE hsh).comp hRS
private theorem hRows : ComputableTidilyInPolyTime (fun w => readList typedRow rowEnd (rowStart w)) encBits (encList eRowB) :=
    (pRead (rd:=typedRow) hRow hRE hsh).comp hRS
private theorem hObj : ComputableTidilyInPolyTime (fun w => readList headQ skip (weightStart w)) encBits (encList Encoding.encRat) := (pRead pheadQ pSkip shSkip).comp hWS
private theorem hCut : ComputableTidilyInPolyTime (fun w => headQ (listEnd skip (weightStart w))) encBits Encoding.encRat := by
  have h := pheadQ.comp ((pEnd pSkip shSkip).comp hWS)
  simpa only [Function.comp_def] using h
private theorem pRawTable : ComputableTidilyInPolyTime (fun w => GameTables.repr (readThreshold w)) encBits eDataB := by
  have h := pheadN.prod (hActs.prod (hRows.prod (hObj.prod hCut)))
  unfold typedRow at h
  simpa only [GameTables.repr,readThreshold,readGame,map_read,Function.comp_def,readRow] using h
end FlatRead
namespace FlatRead
open GameTables ComputableTidilyInPolyTime
private def capK (B : ℕ) (k : Kind) : Kind := (k.1,k.2.1,min B k.2.2.1,min B k.2.2.2)
private def capE (B : ℕ) (e : Edge) : Edge := (e.1,min B e.2.1,e.2.2.1,min B e.2.2.2)
private def capTable (B : ℕ) (d : Data) : Data :=
  (min B d.1,d.2.1.map (fun l => l.map (min B)),
    d.2.2.1.map (fun r => (capK B r.1,capE B r.2)),d.2.2.2)
private theorem cap_repr (x : ThrData) (B : ℕ) (h : OptBounds.Bounded x.game B) :
    capTable B (GameTables.repr x) = GameTables.repr x := by
  rcases h with ⟨hn,ha,hr⟩
  have hl : x.game.acts.map (fun l => l.map (min B)) = x.game.acts := by
    apply List.map_congr_left (g:=id) (l:=x.game.acts) _ |>.trans (List.map_id _)
    intro l hm
    exact (List.map_congr_left (g:=id) fun a h => min_eq_right (ha l hm a h)).trans (List.map_id _)
  have hrow (r) (hh : r ∈ x.game.nodes) : (capK B (kind r.1),capE B (edge r.2)) = (kind r.1,edge r.2) := by
    obtain ⟨hk,he⟩ := hr r hh
    apply Prod.ext
    · cases hm : r.1 with
      | leaf u | chance => simp [hm,kind,capK]
      | player i I => rw [hm] at hk;simp [kind,capK,min_eq_right hk.1,min_eq_right hk.2]
    · cases hm : r.2 with
      | none => simp [edge,capE]
      | some z =>
        obtain ⟨p,l⟩ := z;cases l <;> rw [hm] at he
        · simp [edge,capE,min_eq_right he]
        · simp [edge,capE,min_eq_right he.1,min_eq_right he.2]
  have hr' := List.map_congr_left hrow
  simp only [capTable,GameTables.repr,min_eq_right hn,hl,List.map_map,Function.comp_def,hr']
private theorem list_space {α : Type} (e : α → Bits) (l : List α) (h : ∀ a, 1 ≤ (e a).length) :
    l.length ≤ (seq e l).length := by
  have H : l.length ≤ (l.flatMap e).length := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append];have := h x;omega
  unfold seq;rw [List.length_append];omega

private def parseTables (w : Bits) := capTable w.length (GameTables.repr (readThreshold w))
private theorem parse_valid (x : ThrInst) : parseTables x.1.encBool = GameTables.repr x.1 := by
  rw [parseTables,threshold_parses]
  apply cap_repr
  apply OptBounds.bounded x.2.1 <;> rw [thr_expand] <;> simp only [List.length_append]
  · have := list_space (seq nm) x.1.game.acts (seq_pos nm);omega
  · have := list_space rowBits x.1.game.nodes row_pos;omega
variable {γ : Type} {input : γ ↪ Bits}
@[local fun_prop] private theorem pmin {b n : γ → ℕ} (hb : ComputableTidilyInPolyTime b input encUnary)
    (hn : ComputableTidilyInPolyTime n input encNat) :
    ComputableTidilyInPolyTime (fun x => min (b x) (n x)) input encUnary :=
  ComputableInPolyTime.binary_min_unary.tidy.comp (hb.prod hn)
@[local fun_prop] private theorem pCapK {b : γ → ℕ} {k : γ → Kind}
    (hb : ComputableTidilyInPolyTime b input encUnary) (hk : ComputableTidilyInPolyTime k input eKindB) :
    ComputableTidilyInPolyTime (fun x => capK (b x) (k x)) input encKind := by
  unfold capK;apply prod
  · fun_prop
  apply prod
  · fun_prop
  apply prod <;> apply pmin hb <;> fun_prop
@[local fun_prop] private theorem pCapE {b : γ → ℕ} {k : γ → Edge}
    (hb : ComputableTidilyInPolyTime b input encUnary) (hk : ComputableTidilyInPolyTime k input eEdgeB) :
    ComputableTidilyInPolyTime (fun x => capE (b x) (k x)) input encEdge := by
  unfold capE;apply prod
  · fun_prop
  apply prod
  · apply pmin hb;fun_prop
  apply prod
  · fun_prop
  · apply pmin hb;fun_prop
private theorem pCapTable {d : γ → Data} {b : γ → ℕ}
    (hb : ComputableTidilyInPolyTime b input encUnary) (hd : ComputableTidilyInPolyTime d input eDataB) :
    ComputableTidilyInPolyTime (fun x => capTable (b x) (d x)) input encData := by
  unfold capTable
  apply prod
  · apply pmin <;> fun_prop
  apply prod
  · apply mapWithInput (encA:=encList encNat)
    · fun_prop
    · apply mapWithInput (encA:=encNat)
      · fun_prop
      · apply pmin <;> fun_prop
  apply prod
  · apply mapWithInput (encA:=eRowB)
    · fun_prop
    · apply prod
      · apply pCapK <;> fun_prop
      · apply pCapE <;> fun_prop
  · fun_prop
private theorem pParseTables : ComputableTidilyInPolyTime parseTables encBits encData :=
  pCapTable (d:=fun w => GameTables.repr (readThreshold w)) (b:=List.length) (by fun_prop) pRawTable
end FlatRead
namespace FlatRead
open GameTables ComputableTidilyInPolyTime

private def writeKind (k : Kind) := if k.1=0 then nm 0 ++ seq rat k.2.1 else
  if k.1=1 then nm 1 else nm 2 ++ nm k.2.2.1 ++ nm k.2.2.2
private def writeEdge (e : Edge) := if e.1=0 then nm 0 else
  if e.1=1 then nm 1 ++ nm e.2.1 ++ rat e.2.2.1 else nm 2 ++ nm e.2.1 ++ nm e.2.2.2
private def writeTables (d : Data) := nm d.1 ++ seq (seq nm) d.2.1 ++
  seq (fun r => writeKind r.1 ++ writeEdge r.2) d.2.2.1 ++ seq rat d.2.2.2.1 ++ rat d.2.2.2.2
private theorem bytes_tables (d : Data) : writeTables d = (asThreshold d).encBool := by
  have hk (k : Kind) : kindBits (flatKind k) = writeKind k := by
    unfold flatKind writeKind;split <;> first | rfl | (split <;> rfl)
  have he (e : Edge) : edgeBits (flatEdge e) = writeEdge e := by
    by_cases h : e.1=0 <;> by_cases j : e.1=1 <;> simp [flatEdge,writeEdge,edgeBits,h,j]
  rw [thr_expand]
  simp [asThreshold,writeTables,rowBits,seq,List.flatMap_map,Function.comp_def,hk,he]
private theorem pWriteK : ComputableTidilyInPolyTime writeKind encKind encBits := by
  unfold writeKind
  apply ite_decide
  · apply decide_eq' (encB:=encUnary) <;> fun_prop
  · apply bitsAppend (const _)
    apply pseq (ea:=Encoding.encRat)
    · fun_prop
    · apply prat;fun_prop
  apply ite_decide
  · apply decide_eq' (encB:=encUnary) <;> fun_prop
  · exact const _
  · apply bitsAppend
    · apply bitsAppend (const _)
      apply pnm;fun_prop
    · apply pnm;fun_prop
private theorem pWriteE : ComputableTidilyInPolyTime writeEdge encEdge encBits := by
  unfold writeEdge
  apply ite_decide
  · apply decide_eq' (encB:=encUnary) <;> fun_prop
  · exact const _
  apply ite_decide
  · apply decide_eq' (encB:=encUnary) <;> fun_prop
  · apply bitsAppend
    · apply bitsAppend (const _);apply pnm;fun_prop
    · apply prat;fun_prop
  · apply bitsAppend
    · apply bitsAppend (const _);apply pnm;fun_prop
    · apply pnm;fun_prop
private theorem pWriteTables : ComputableTidilyInPolyTime writeTables encData encBits := by
  unfold writeTables
  apply bitsAppend
  · apply bitsAppend
    · apply bitsAppend
      · apply bitsAppend
        · apply pnm;fun_prop
        · apply pseq (ea:=encList encUnary)
          · fun_prop
          · apply pseq (ea:=encUnary)
            · fun_prop
            · apply pnm;fun_prop
      · apply pseq (ea:=encRow)
        · fun_prop
        · apply bitsAppend
          · apply pWriteK.comp;fun_prop
          · apply pWriteE.comp;fun_prop
    · apply pseq (ea:=Encoding.encRat)
      · fun_prop
      · apply prat;fun_prop
  · apply prat;fun_prop
end FlatRead

open FlatRead OptCorrEqEFG OptCorrEqEFG.GameTables Turing.MultiTapeTM in
theorem solution :
    ∃ (read : List Bool → Data) (write : Data → List Bool),
      ComputableTidilyInPolyTime read encBits encData ∧
      ComputableTidilyInPolyTime write encData encBits ∧
      (∀ x : ThrInst, read x.1.encBool = GameTables.repr x.1) ∧
      ∀ d : Data, write d = (asThreshold d).encBool := ⟨parseTables,writeTables,pParseTables,pWriteTables,parse_valid,bytes_tables⟩
