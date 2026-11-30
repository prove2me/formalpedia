-- Prove2me | solution 1 for ForestPersuasion.Compact.lp_generator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:13:19.338573+00:00
-- url     : https://prove2.me/submissions/c934b0e8-44bf-46b3-9f26-84c1f7e7e2f8

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_12.hex_16.Def_Complexitylib_0ebd467_Foundations_Data_BitString_List_Binary
namespace ForestPersuasion.GenAux
open Turing.MultiTapeTM
open ForestPersuasion.Symmetric ForestPersuasion.Compact
theorem genBinMinUnary : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
    (encPair encUnary encNat) encUnary := by
  have h := ComputableTidilyInPolyTime.foldlWith (encA := encBool) (encL := encBits)
    (encP := encUnary)
    (par := Prod.fst) (list := fun p : ℕ × ℕ => p.2.bits.reverse)
    (step := fun cap value bit => min cap (2 * value + bit.toNat))
    (ComputableTidilyInPolyTime.fst encUnary encNat)
    (ComputableTidilyInPolyTime.bitsReverse.comp
      (ComputableTidilyInPolyTime.natBits.comp (ComputableTidilyInPolyTime.snd encUnary encNat)))
    (ComputableTidilyInPolyTime.const 0) (by fun_prop) (B := Prod.fst)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (ComputableTidilyInPolyTime.fst encUnary encNat).polyBounded_length)
    (fun p i _ => by
      simpa only [encUnary_apply, List.length_replicate, Cslib.BitString.boundedBinaryValue] using
        Cslib.BitString.boundedBinaryValue_le p.1 (p.2.bits.reverse.take i))
  convert h using 1
  funext p
  rw [← Cslib.BitString.boundedBinaryValue, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]
def iterD (g : List Bool → List Bool) (w : List Bool) (k : ℕ) : List Bool :=
  (List.range k).foldl (fun r _ => g r) w
theorem iterD_pt {g : List Bool → List Bool} (hg : ComputableTidilyInPolyTime g encBits encBits)
    (hle : ∀ w, (g w).length ≤ w.length) :
    ComputableTidilyInPolyTime (fun p : List Bool × ℕ => iterD g p.1 p.2)
      (encPair encBits encUnary) encBits := by
  unfold iterD
  exact ComputableTidilyInPolyTime.foldl_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary)
    (ComputableTidilyInPolyTime.range.comp (ComputableTidilyInPolyTime.snd _ _))
    (ComputableTidilyInPolyTime.fst _ _) (hg.comp (ComputableTidilyInPolyTime.fst _ _))
    (growth := 0) (fun s _ => by simpa using hle s)
def dropR (r : List Bool) : List Bool := dropFrame (dropFrame r.tail)
def dropR4 (r : List Bool) : List Bool := dropR (dropR (dropR (dropR r)))
def natAt (w : List Bool) : ℕ := ofBits (unframe w)
def ratAt (r : List Bool) : ℤ × ℤ :=
  (if r.headD false = true then -((natAt r.tail : ℕ) : ℤ) else ((natAt r.tail : ℕ) : ℤ),
    ((natAt (dropFrame r.tail) : ℕ) : ℤ))
def block (b : List Bool) : List (ℤ × ℤ) :=
  [ratAt b, ratAt (dropR b), ratAt (dropR (dropR b)), ratAt (dropR (dropR (dropR b)))]
def nCap (w : List Bool) : ℕ := min w.length (natAt w)
def s1 (w : List Bool) : List Bool := iterD dropFrame (dropFrame w) (nCap w)
def s3 (w : List Bool) : List Bool := iterD dropR4 (dropR (s1 w)) (nCap w)
abbrev DT := ℕ × List ℕ × (ℤ × ℤ) × List (List (ℤ × ℤ)) × List (ℤ × ℤ)
def parse (w : List Bool) : DT :=
  (nCap w,
   (List.range (nCap w)).map (fun i => natAt (iterD dropFrame (dropFrame w) i)),
   ratAt (s1 w),
   (List.range (nCap w)).map (fun i => block (iterD dropR4 (dropR (s1 w)) i)),
   (List.range (nCap w + 1)).map (fun k => ratAt (iterD dropR (s3 w) k)))
section PT
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem length_dropR_le (r : List Bool) : (dropR r).length ≤ r.length := by
  unfold dropR
  have h1 := length_dropFrame_le (dropFrame r.tail)
  have h2 := length_dropFrame_le r.tail
  have h3 : r.tail.length ≤ r.length := by simp
  omega
theorem length_dropR4_le (r : List Bool) : (dropR4 r).length ≤ r.length := by
  unfold dropR4
  have := length_dropR_le r
  have := length_dropR_le (dropR r)
  have := length_dropR_le (dropR (dropR r))
  have := length_dropR_le (dropR (dropR (dropR r)))
  omega
theorem dropR_pt : ComputableTidilyInPolyTime dropR encBits encBits := by
  unfold dropR; fun_prop
@[fun_prop] theorem dropR_pt' {x : γ → List Bool} (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => dropR (x a)) encIn encBits := dropR_pt.comp hx
theorem dropR4_pt : ComputableTidilyInPolyTime dropR4 encBits encBits := by
  unfold dropR4; fun_prop
theorem natAt_pt : ComputableTidilyInPolyTime natAt encBits encNat := by
  unfold natAt; fun_prop
@[fun_prop] theorem natAt_pt' {x : γ → List Bool} (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => natAt (x a)) encIn encNat := natAt_pt.comp hx
theorem ratAt_pt : ComputableTidilyInPolyTime ratAt encBits (encPair encIntBin encIntBin) := by
  unfold ratAt; fun_prop
@[fun_prop] theorem ratAt_pt' {x : γ → List Bool} (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => ratAt (x a)) encIn (encPair encIntBin encIntBin) :=
  ratAt_pt.comp hx
theorem block_pt : ComputableTidilyInPolyTime block encBits
    (encList (encPair encIntBin encIntBin)) := by
  unfold block; fun_prop
@[fun_prop] theorem block_pt' {x : γ → List Bool} (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => block (x a)) encIn
      (encList (encPair encIntBin encIntBin)) := block_pt.comp hx
@[fun_prop] theorem iterDF_pt' {x : γ → List Bool} {k : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x encIn encBits) (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => iterD dropFrame (x a) (k a)) encIn encBits :=
  (iterD_pt ComputableTidilyInPolyTime.dropFrame length_dropFrame_le).comp (hx.prod hk)
@[fun_prop] theorem iterDR_pt' {x : γ → List Bool} {k : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x encIn encBits) (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => iterD dropR (x a) (k a)) encIn encBits :=
  (iterD_pt dropR_pt length_dropR_le).comp (hx.prod hk)
@[fun_prop] theorem iterDR4_pt' {x : γ → List Bool} {k : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x encIn encBits) (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => iterD dropR4 (x a) (k a)) encIn encBits :=
  (iterD_pt dropR4_pt length_dropR4_le).comp (hx.prod hk)
theorem nCap_pt : ComputableTidilyInPolyTime nCap encBits encUnary := by
  unfold nCap
  exact genBinMinUnary.comp (ComputableTidilyInPolyTime.length_bits.prod natAt_pt)
@[fun_prop] theorem nCap_pt' {x : γ → List Bool} (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => nCap (x a)) encIn encUnary := nCap_pt.comp hx
theorem s1_pt : ComputableTidilyInPolyTime s1 encBits encBits := by
  unfold s1; fun_prop
@[fun_prop] theorem s1_pt' {x : γ → List Bool} (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => s1 (x a)) encIn encBits := s1_pt.comp hx
theorem s3_pt : ComputableTidilyInPolyTime s3 encBits encBits := by
  unfold s3; fun_prop
@[fun_prop] theorem s3_pt' {x : γ → List Bool} (hx : ComputableTidilyInPolyTime x encIn encBits) :
    ComputableTidilyInPolyTime (fun a => s3 (x a)) encIn encBits := s3_pt.comp hx
abbrev encQ : ℤ × ℤ ↪ List Bool := encPair encIntBin encIntBin
abbrev encD : DT ↪ List Bool :=
  encPair encUnary (encPair (encList encNat) (encPair encQ
    (encPair (encList (encList encQ)) (encList encQ))))
theorem parse_pt : ComputableTidilyInPolyTime parse encBits encD := by
  unfold parse; fun_prop
end PT
end ForestPersuasion.GenAux
namespace ForestPersuasion.GenAux
open Turing.MultiTapeTM
open ForestPersuasion.Symmetric ForestPersuasion.Compact
theorem iterD_zero (g : List Bool → List Bool) (w : List Bool) : iterD g w 0 = w := rfl
theorem iterD_succ (g : List Bool → List Bool) (w : List Bool) (k : ℕ) :
    iterD g w (k + 1) = g (iterD g w k) := by
  simp [iterD, List.range_succ, List.foldl_append]
theorem iterD_flatMap {α : Type} (g : List Bool → List Bool) (e : α → List Bool)
    (h : ∀ x r, g (e x ++ r) = r) (l : List α) (rest : List Bool) :
    ∀ i, i ≤ l.length → iterD g (l.flatMap e ++ rest) i = (l.drop i).flatMap e ++ rest := by
  intro i
  induction i with
  | zero => intro _; simp [iterD_zero]
  | succ i ih =>
    intro hi
    rw [iterD_succ, ih (by omega), List.drop_eq_getElem_cons (by omega : i < l.length)]
    simp only [List.flatMap_cons, List.append_assoc, h]
theorem drop_flatMap_get {α : Type} (e : α → List Bool) (l : List α) (rest : List Bool) (i : ℕ)
    (hi : i < l.length) :
    (l.drop i).flatMap e ++ rest = e l[i] ++ ((l.drop (i + 1)).flatMap e ++ rest) := by
  rw [List.drop_eq_getElem_cons hi]; simp only [List.flatMap_cons, List.append_assoc]
theorem encodeNat_eq (m : ℕ) : encodeNat m = frame m.bits := rfl
theorem natAt_encodeNat (m : ℕ) (r : List Bool) : natAt (encodeNat m ++ r) = m := by
  rw [natAt, encodeNat_eq, unframe_frame_append]; exact Nat.foldr_bit_bits m
theorem dropFrame_encodeNat (m : ℕ) (r : List Bool) : dropFrame (encodeNat m ++ r) = r := by
  rw [encodeNat_eq, dropFrame_frame_append]
def qOf (q : ℚ) : ℤ × ℤ := (q.num, (q.den : ℤ))
theorem encodeRat_append (q : ℚ) (r : List Bool) : encodeRat q ++ r =
    decide (q.num < 0) :: (encodeNat q.num.natAbs ++ (encodeNat q.den ++ r)) := by
  simp [encodeRat, List.append_assoc]
theorem ratAt_encodeRat (q : ℚ) (r : List Bool) : ratAt (encodeRat q ++ r) = qOf q := by
  rw [encodeRat_append]
  simp only [ratAt, List.headD_cons, List.tail_cons, natAt_encodeNat, dropFrame_encodeNat, qOf]
  by_cases h : q.num < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]
theorem dropR_encodeRat (q : ℚ) (r : List Bool) : dropR (encodeRat q ++ r) = r := by
  rw [encodeRat_append]; simp [dropR, dropFrame_encodeNat]
def encB4 (a b c d : ℚ) : List Bool :=
  encodeRat a ++ (encodeRat b ++ (encodeRat c ++ encodeRat d))
theorem dropR4_encB4 (a b c d : ℚ) (r : List Bool) : dropR4 (encB4 a b c d ++ r) = r := by
  simp [dropR4, encB4, List.append_assoc, dropR_encodeRat]
theorem block_encB4 (a b c d : ℚ) (r : List Bool) :
    block (encB4 a b c d ++ r) = [qOf a, qOf b, qOf c, qOf d] := by
  simp [block, encB4, List.append_assoc, dropR_encodeRat, ratAt_encodeRat]
def pcode {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some j => j.val + 1
def parC (R : RawInstance) : List ℕ := (List.finRange R.n).map (fun i => pcode (R.parent i))
def ublk (R : RawInstance) (i : Fin R.n) : List Bool :=
  encB4 (R.receiverUtility i false false) (R.receiverUtility i false true)
    (R.receiverUtility i true false) (R.receiverUtility i true true)
def fsQ (R : RawInstance) : List ℚ := (List.finRange (R.n + 1)).map R.senderUtility
theorem encodeRaw_eq (R : RawInstance) : encodeRaw R = encodeNat R.n ++ ((parC R).flatMap encodeNat ++
    (encodeRat R.prior ++ ((List.finRange R.n).flatMap (ublk R) ++
      ((fsQ R).flatMap encodeRat ++ [])))) := by
  simp only [encodeRaw, parC, fsQ, List.flatMap_map, List.append_assoc, List.append_nil]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) ?_ rfl)
  apply congrArg (fun f => List.flatMap f (List.finRange R.n))
  funext i
  cases h : R.parent i <;> simp [pcode, h]
theorem length_le_flatMap {α : Type} (e : α → List Bool) (he : ∀ x, 1 ≤ (e x).length) :
    ∀ l : List α, l.length ≤ (l.flatMap e).length
  | [] => by simp
  | x :: l => by
    have := length_le_flatMap e he l
    have := he x
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega
theorem n_le_length (R : RawInstance) : R.n ≤ (encodeRaw R).length := by
  rw [encodeRaw_eq]
  have h := length_le_flatMap (ublk R) (fun i => by
    simp [ublk, encB4, encodeRat]) (List.finRange R.n)
  simp only [List.length_finRange] at h
  simp only [List.length_append]
  omega
theorem nCap_encodeRaw (R : RawInstance) : nCap (encodeRaw R) = R.n := by
  have h := n_le_length R
  unfold nCap
  rw [show natAt (encodeRaw R) = R.n by rw [encodeRaw_eq, natAt_encodeNat]]
  omega
theorem length_parC (R : RawInstance) : (parC R).length = R.n := by simp [parC]
theorem dropFrame_encodeRaw (R : RawInstance) : dropFrame (encodeRaw R) =
    (parC R).flatMap encodeNat ++ (encodeRat R.prior ++ ((List.finRange R.n).flatMap (ublk R) ++
      ((fsQ R).flatMap encodeRat ++ []))) := by
  rw [encodeRaw_eq, dropFrame_encodeNat]
theorem s1_encodeRaw (R : RawInstance) : s1 (encodeRaw R) =
    encodeRat R.prior ++ ((List.finRange R.n).flatMap (ublk R) ++ ((fsQ R).flatMap encodeRat ++ [])) := by
  unfold s1
  rw [nCap_encodeRaw, dropFrame_encodeRaw,
    iterD_flatMap dropFrame encodeNat dropFrame_encodeNat _ _ _ (by rw [length_parC])]
  rw [List.drop_of_length_le (by rw [length_parC])]
  simp
theorem dropR_s1 (R : RawInstance) : dropR (s1 (encodeRaw R)) =
    (List.finRange R.n).flatMap (ublk R) ++ ((fsQ R).flatMap encodeRat ++ []) := by
  rw [s1_encodeRaw, dropR_encodeRat]
theorem ublk_drop (R : RawInstance) (x : Fin R.n) (r : List Bool) : dropR4 (ublk R x ++ r) = r :=
  dropR4_encB4 _ _ _ _ r
theorem s3_encodeRaw (R : RawInstance) : s3 (encodeRaw R) = (fsQ R).flatMap encodeRat ++ [] := by
  unfold s3
  rw [dropR_s1, nCap_encodeRaw,
    iterD_flatMap dropR4 (ublk R) (ublk_drop R) _ _ _ (by simp)]
  rw [List.drop_of_length_le (by simp)]
  simp
def dataOf (R : RawInstance) : DT :=
  (R.n, parC R, qOf R.prior,
    (List.finRange R.n).map (fun i => [qOf (R.receiverUtility i false false),
      qOf (R.receiverUtility i false true), qOf (R.receiverUtility i true false),
      qOf (R.receiverUtility i true true)]),
    (fsQ R).map qOf)
theorem parse_encodeRaw (R : RawInstance) : parse (encodeRaw R) = dataOf R := by
  unfold parse dataOf
  rw [nCap_encodeRaw, s1_encodeRaw, ratAt_encodeRat]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)))
  · apply List.ext_getElem (by simp [length_parC])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < (parC R).length := by simpa using h2
    rw [dropFrame_encodeRaw, iterD_flatMap dropFrame encodeNat dropFrame_encodeNat _ _ _ hi.le,
      drop_flatMap_get _ _ _ _ hi, natAt_encodeNat]
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < (List.finRange R.n).length := by simpa using h2
    have e1 : dropR (encodeRat R.prior ++ ((List.finRange R.n).flatMap (ublk R) ++
        ((fsQ R).flatMap encodeRat ++ []))) = (List.finRange R.n).flatMap (ublk R) ++
        ((fsQ R).flatMap encodeRat ++ []) := dropR_encodeRat _ _
    rw [e1, iterD_flatMap dropR4 (ublk R) (ublk_drop R) _ _ _ hi.le, drop_flatMap_get _ _ _ _ hi]
    simp only [ublk, block_encB4, List.getElem_finRange]
  · apply List.ext_getElem (by simp [fsQ])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < (fsQ R).length := by simpa using h2
    rw [s3_encodeRaw, iterD_flatMap dropR encodeRat dropR_encodeRat _ _ _ hi.le,
      drop_flatMap_get _ _ _ _ hi, ratAt_encodeRat]
end ForestPersuasion.GenAux
namespace ForestPersuasion.GenAux
open Turing.MultiTapeTM
open ForestPersuasion.Symmetric ForestPersuasion.Compact
def capU (u b : ℕ) : ℕ := min u b
def dn (d : DT) : ℕ := d.1
def dpar (d : DT) : List ℕ := d.2.1
def priN (d : DT) : ℤ := d.2.2.1.1
def priD (d : DT) : ℤ := d.2.2.1.2
def dus (d : DT) : List (List (ℤ × ℤ)) := d.2.2.2.1
def dfs (d : DT) : List (ℤ × ℤ) := d.2.2.2.2
def getL (l : List (List (ℤ × ℤ))) (i : ℕ) : List (ℤ × ℤ) := l.getD i []
def getQ1 (l : List (ℤ × ℤ)) (i : ℕ) : ℤ := (l.getD i (0, 0)).1
def getQ2 (l : List (ℤ × ℤ)) (i : ℕ) : ℤ := (l.getD i (0, 0)).2
def getB (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0
def cd (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0
def encDD : DT ↪ List Bool :=
  encPair encUnary (encPair (encList encNat) (encPair (encPair encIntBin encIntBin)
    (encPair (encList (encList (encPair encIntBin encIntBin))) (encList (encPair encIntBin encIntBin)))))
def toB (m : ℕ) : ℕ := m
def uN (d : DT) (i j : ℕ) : ℤ := getQ1 (getL (dus d) i) j
def uD (d : DT) (i j : ℕ) : ℤ := getQ2 (getL (dus d) i) j
def tnumC (d : DT) (i : ℕ) : ℤ :=
  (uN d i 0 * uD d i 1 - uN d i 1 * uD d i 0) * (uD d i 3 * uD d i 2)
def tdenC (d : DT) (i : ℕ) : ℤ :=
  (uN d i 3 * uD d i 2 - uN d i 2 * uD d i 3) * (uD d i 0 * uD d i 1) +
    (uN d i 0 * uD d i 1 - uN d i 1 * uD d i 0) * (uD d i 3 * uD d i 2)
def bigLC (d : DT) : ℤ := ((List.range (dn d)).map (fun i => tdenC d i)).prod
def tauC (d : DT) (g : ℕ) : ℤ :=
  if g < 2 then (if g = 0 then 0 else bigLC d)
  else tnumC d (g - 2) * (((List.range (dn d)).filter (fun i => i ≠ g - 2)).map (fun i => tdenC d i)).prod
def parNodeC (d : DT) (x : ℕ) : ℕ :=
  if capU (dn d + 1) (getB (dpar d) x) = 0 then dn d else capU (dn d + 1) (getB (dpar d) x) - 1
def adoptC (d : DT) (x g : ℕ) : Bool := decide (tauC d (x + 2) ≤ tauC d g)
def betaC (d : DT) (x g k : ℕ) : ℕ := k + if adoptC d x g = true then 1 else 0
def fNC (d : DT) (κ : ℕ) : ℤ :=
  getQ1 (dfs d) κ *
    (((List.range (dn d + 1)).filter (fun k => k ≠ κ)).map (fun k => getQ2 (dfs d) k)).prod
def bigFC (d : DT) : ℤ := ((List.range (dn d + 1)).map (fun k => getQ2 (dfs d) k)).prod
def cStart (e v : List ℕ) : ℤ :=
  if (cd v 1) = (cd e 1) ∧ (cd v 2) = 0 ∧ (cd v 3) = (cd e 2) ∧ (cd v 4) = (cd e 3) ∧
    (cd v 5) = (cd e 4) ∧ (cd e 4) ≠ 0 then 1 else 0
def cFinish (d : DT) (e v : List ℕ) : ℤ :=
  (if (cd v 1) = (cd e 1) ∧ (cd v 2) = dn d ∧ (cd v 3) = (cd e 2) ∧ (cd v 4) = (cd e 3) ∧
    (cd v 5) = (cd e 4) then 1 else 0) -
  (if (cd v 1) = (cd e 1) ∧ (cd v 2) = 0 ∧ (cd v 3) = (cd e 2) ∧ (cd v 4) = (cd e 3) ∧
    (cd v 5) = 0 ∧ (cd e 4) = (cd e 3) then 1 else 0)
def cOutW (d : DT) (e v : List ℕ) : ℤ :=
  if parNodeC d ((cd e 2)) = (cd e 1) then
    -(if (cd v 1) = (cd e 1) ∧ (cd v 2) = (cd e 2) ∧ (cd v 3) = (cd e 3) ∧
      (cd v 4) = (cd e 4) ∧ (cd v 5) = (cd e 5) then 1 else 0)
  else
    (if (cd v 1) = (cd e 1) ∧ (cd v 2) = (cd e 2) + 1 ∧ (cd v 3) = (cd e 3) ∧
      (cd v 4) = (cd e 4) ∧ (cd v 5) = (cd e 5) then 1 else 0) -
    (if (cd v 1) = (cd e 1) ∧ (cd v 2) = (cd e 2) ∧ (cd v 3) = (cd e 3) ∧
      (cd v 4) = (cd e 4) ∧ (cd v 5) = (cd e 5) then 1 else 0)
def cOutY (d : DT) (e v : List ℕ) : ℤ :=
  if parNodeC d ((cd e 2)) = (cd e 1) then
    (if (cd v 1) = (cd e 1) ∧ (cd v 2) = (cd e 2) ∧ (cd v 3) = (cd e 3) ∧
      (cd v 4) = (cd e 4) ∧ (cd v 5) = (cd e 5) then 1 else 0)
  else 0
def cInnW (d : DT) (e v : List ℕ) : ℤ :=
  if parNodeC d ((cd e 2)) = (cd e 1) then
    (if (cd v 1) = (cd e 1) ∧ (cd v 2) = (cd e 2) + 1 ∧ (cd v 3) = (cd e 3) ∧
      (cd v 4) = (cd e 4) ∧ (cd v 5) = (cd e 5) then 1 else 0)
  else 0
def cInnY (d : DT) (e v : List ℕ) : ℤ :=
  if parNodeC d ((cd e 2)) = (cd e 1) then
    -(if (cd v 1) = (cd e 1) ∧ (cd v 2) = (cd e 2) ∧ (cd v 3) = (cd e 3) ∧
      (cd v 4) = (cd e 4) ∧
      (cd v 5) + betaC d ((cd e 2)) ((cd v 6)) ((cd v 7)) = (cd e 5) then 1 else 0)
  else 0
def cOvf (d : DT) (e v : List ℕ) : ℤ :=
  if parNodeC d ((cd e 2)) = (cd e 1) ∧
    dn d < (cd e 5) + betaC d ((cd e 2)) ((cd e 6)) ((cd e 7)) ∧
    (cd v 1) = (cd e 1) ∧ (cd v 2) = (cd e 2) ∧ (cd v 3) = (cd e 3) ∧
    (cd v 4) = (cd e 4) ∧ (cd v 5) = (cd e 5) ∧ (cd v 6) = (cd e 6) ∧
    (cd v 7) = (cd e 7) then 1 else 0
def cLawW (e v : List ℕ) : ℤ :=
  if (cd v 1) = (cd e 1) ∧ (cd v 2) = 0 ∧ (cd v 3) = (cd e 2) ∧ (cd v 4) = (cd e 3) ∧
    (cd v 5) = 0 then 1 else 0
def cLawY (d : DT) (e v : List ℕ) : ℤ :=
  -(if (cd v 1) = parNodeC d ((cd e 1)) ∧ (cd v 2) = (cd e 1) ∧ (cd v 6) = (cd e 2) ∧
    (cd v 7) = (cd e 3) then 1 else 0)
def cMart (d : DT) (e v : List ℕ) : ℤ :=
  (if (cd v 1) = parNodeC d ((cd e 1)) ∧ (cd v 2) = (cd e 1) ∧ (cd v 6) = (cd e 2) ∧
    (cd v 7) = (cd e 3) then 1 else 0) * (tauC d ((cd v 3)) - tauC d ((cd e 2)))
def cRoot (d : DT) (e v : List ℕ) : ℤ :=
  if (cd v 1) = dn d ∧ (cd v 2) = 0 ∧ (cd v 3) = (cd e 1) ∧ (cd v 4) = (cd e 2) ∧
    (cd v 5) = 0 ∧ 2 ≤ (cd e 1) then 1 else 0
def cPrior (d : DT) (e v : List ℕ) : ℤ :=
  (if (cd v 1) = dn d ∧ (cd v 2) = 0 ∧ (cd v 5) = 0 ∧ (cd v 3) = (cd e 1) then 1 else 0) *
    priD d
def cObjW (d : DT) (v : List ℕ) : ℤ :=
  -((if (cd v 1) = dn d ∧ (cd v 2) = 0 ∧ (cd v 5) = 0 then 1 else 0) * fNC d ((cd v 4)))
def coefC (d : DT) (e v : List ℕ) : ℤ :=
  if (cd e 0) = 0 then (if (cd v 0) = 1 then cStart e v else 0)
  else if (cd e 0) = 1 then (if (cd v 0) = 1 then cFinish d e v else 0)
  else if (cd e 0) = 2 then
    (if (cd v 0) = 1 then cOutW d e v else if (cd v 0) = 2 then cOutY d e v else 0)
  else if (cd e 0) = 3 then
    (if (cd v 0) = 1 then cInnW d e v else if (cd v 0) = 2 then cInnY d e v else 0)
  else if (cd e 0) = 4 then (if (cd v 0) = 2 then cOvf d e v else 0)
  else if (cd e 0) = 5 then
    (if (cd v 0) = 1 then cLawW e v else if (cd v 0) = 2 then cLawY d e v else 0)
  else if (cd e 0) = 6 then (if (cd v 0) = 2 then cMart d e v else 0)
  else if (cd e 0) = 7 then (if (cd v 0) = 1 then cRoot d e v else 0)
  else if (cd e 0) = 8 then (if (cd v 0) = 1 then cPrior d e v else 0)
  else if (cd e 0) = 9 then
    (if (cd v 0) = 0 then bigFC d else if (cd v 0) = 1 then cObjW d v else 0)
  else 0
def entryC (d : DT) (r : Bool × List ℕ) (v : List ℕ) : ℤ :=
  if r.1 = true then coefC d r.2 v else -coefC d r.2 v
def rhsE (d : DT) (e : List ℕ) : ℤ :=
  if (cd e 0) = 8 then (if (cd e 1) = 1 then priN d else priD d - priN d) else 0
def rhsC (d : DT) (r : Bool × List ℕ) : ℤ := if r.1 = true then rhsE d r.2 else -rhsE d r.2
def objC (v : List ℕ) : ℤ := if (cd v 0) = 0 then 1 else 0
def sCt (t n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap fun j => (List.range (n + 2)).flatMap fun g =>
    (List.range (n + 1)).flatMap fun k => (List.range (n + 1)).map fun c => [t, j, g, k, c]
def oCt (t n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap fun j => (List.range n).flatMap fun x =>
    (List.range (n + 2)).flatMap fun g => (List.range (n + 1)).flatMap fun k =>
      (List.range (n + 1)).map fun c => [t, j, x, g, k, c]
def wC (n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap fun j => (List.range (n + 1)).flatMap fun x =>
    (List.range (n + 2)).flatMap fun g => (List.range (n + 1)).flatMap fun k =>
      (List.range (n + 1)).map fun c => [1, j, x, g, k, c]
def yCt (t n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap fun j => (List.range n).flatMap fun x =>
    (List.range (n + 2)).flatMap fun g => (List.range (n + 1)).flatMap fun k =>
      (List.range (n + 1)).flatMap fun c => (List.range (n + 2)).flatMap fun g' =>
        (List.range (n + 1)).map fun k' => [t, j, x, g, k, c, g', k']
def lCt (t n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun x => (List.range (n + 2)).flatMap fun g =>
    (List.range (n + 1)).map fun k => [t, x, g, k]
def rC (n : ℕ) : List (List ℕ) :=
  (List.range (n + 2)).flatMap fun g => (List.range (n + 1)).map fun k => [7, g, k]
def eqnC (n : ℕ) : List (List ℕ) :=
  sCt 0 n ++ sCt 1 n ++ oCt 2 n ++ oCt 3 n ++ yCt 4 n ++ lCt 5 n ++ lCt 6 n ++ rC n ++
    [[8, 1], [8, 0], [9]]
def varC (n : ℕ) : List (List ℕ) := [[0]] ++ wC n ++ yCt 2 n
def rowC (n : ℕ) : List (Bool × List ℕ) := (eqnC n).flatMap fun e => [(true, e), (false, e)]
def genH (d : DT) : List ℕ := [toB (rowC (dn d)).length, toB (varC (dn d)).length]
def genM (d : DT) : List ℕ :=
  (rowC (dn d)).flatMap fun r => (varC (dn d)).flatMap fun v => encodeIntAsRat (entryC d r v)
def genR (d : DT) : List ℕ := (rowC (dn d)).flatMap fun r => encodeIntAsRat (rhsC d r)
def genO (d : DT) : List ℕ := (varC (dn d)).flatMap fun v => encodeIntAsRat (objC v)
def gen (d : DT) : List ℕ := genH d ++ genM d ++ genR d ++ genO d
end ForestPersuasion.GenAux
namespace ForestPersuasion.GenAux
open Turing.MultiTapeTM
open ForestPersuasion.Symmetric ForestPersuasion.Compact
section PT
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem dn_pt  : ComputableTidilyInPolyTime dn encDD encUnary := by
  unfold dn encDD; fun_prop
@[fun_prop] theorem dn_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => dn (x a)) encIn encUnary := by
  have h := (dn_pt ).comp hx
  exact h
theorem dpar_pt  : ComputableTidilyInPolyTime dpar encDD (encList encNat) := by
  unfold dpar encDD; fun_prop
@[fun_prop] theorem dpar_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => dpar (x a)) encIn (encList encNat) := by
  have h := (dpar_pt ).comp hx
  exact h
theorem priN_pt  : ComputableTidilyInPolyTime priN encDD encIntBin := by
  unfold priN encDD; fun_prop
@[fun_prop] theorem priN_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => priN (x a)) encIn encIntBin := by
  have h := (priN_pt ).comp hx
  exact h
theorem priD_pt  : ComputableTidilyInPolyTime priD encDD encIntBin := by
  unfold priD encDD; fun_prop
@[fun_prop] theorem priD_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => priD (x a)) encIn encIntBin := by
  have h := (priD_pt ).comp hx
  exact h
theorem dus_pt  : ComputableTidilyInPolyTime dus encDD (encList (encList (encPair encIntBin encIntBin))) := by
  unfold dus encDD; fun_prop
@[fun_prop] theorem dus_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => dus (x a)) encIn (encList (encList (encPair encIntBin encIntBin))) := by
  have h := (dus_pt ).comp hx
  exact h
theorem dfs_pt  : ComputableTidilyInPolyTime dfs encDD (encList (encPair encIntBin encIntBin)) := by
  unfold dfs encDD; fun_prop
@[fun_prop] theorem dfs_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => dfs (x a)) encIn (encList (encPair encIntBin encIntBin)) := by
  have h := (dfs_pt ).comp hx
  exact h
theorem getL_pt  : ComputableTidilyInPolyTime (fun p : List (List (ℤ × ℤ)) × ℕ => getL p.1 p.2)
    (encPair (encList (encList (encPair encIntBin encIntBin))) encUnary) (encList (encPair encIntBin encIntBin)) := by
  unfold getL; exact ComputableTidilyInPolyTime.listGetD []
@[fun_prop] theorem getL_pt'  {x0 : γ → List (List (ℤ × ℤ))} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn (encList (encList (encPair encIntBin encIntBin))))
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => getL (x0 a) (x1 a)) encIn (encList (encPair encIntBin encIntBin)) := by
  have h := (getL_pt ).comp (hx0.prod hx1)
  exact h
theorem getQ1_pt  : ComputableTidilyInPolyTime (fun p : List (ℤ × ℤ) × ℕ => getQ1 p.1 p.2)
    (encPair (encList (encPair encIntBin encIntBin)) encUnary) encIntBin := by
  unfold getQ1; exact (ComputableTidilyInPolyTime.fst encIntBin encIntBin).comp (ComputableTidilyInPolyTime.listGetD (0, 0))
@[fun_prop] theorem getQ1_pt'  {x0 : γ → List (ℤ × ℤ)} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn (encList (encPair encIntBin encIntBin)))
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => getQ1 (x0 a) (x1 a)) encIn encIntBin := by
  have h := (getQ1_pt ).comp (hx0.prod hx1)
  exact h
theorem getQ2_pt  : ComputableTidilyInPolyTime (fun p : List (ℤ × ℤ) × ℕ => getQ2 p.1 p.2)
    (encPair (encList (encPair encIntBin encIntBin)) encUnary) encIntBin := by
  unfold getQ2; exact (ComputableTidilyInPolyTime.snd encIntBin encIntBin).comp (ComputableTidilyInPolyTime.listGetD (0, 0))
@[fun_prop] theorem getQ2_pt'  {x0 : γ → List (ℤ × ℤ)} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn (encList (encPair encIntBin encIntBin)))
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => getQ2 (x0 a) (x1 a)) encIn encIntBin := by
  have h := (getQ2_pt ).comp (hx0.prod hx1)
  exact h
theorem getB_pt  : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => getB p.1 p.2)
    (encPair (encList encNat) encUnary) encNat := by
  unfold getB; exact ComputableTidilyInPolyTime.listGetD 0
@[fun_prop] theorem getB_pt'  {x0 : γ → List ℕ} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn (encList encNat))
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => getB (x0 a) (x1 a)) encIn encNat := by
  have h := (getB_pt ).comp (hx0.prod hx1)
  exact h
theorem cd_pt  : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => cd p.1 p.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold cd; exact ComputableTidilyInPolyTime.listGetD 0
@[fun_prop] theorem cd_pt'  {x0 : γ → List ℕ} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn (encList encUnary))
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => cd (x0 a) (x1 a)) encIn encUnary := by
  have h := (cd_pt ).comp (hx0.prod hx1)
  exact h
@[fun_prop] theorem capU_pt' {u b : γ → ℕ} (hu : ComputableTidilyInPolyTime u encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encNat) :
    ComputableTidilyInPolyTime (fun a => capU (u a) (b a)) encIn encUnary :=
  genBinMinUnary.comp (hu.prod hb)
@[fun_prop] theorem toB_pt' {m : γ → ℕ} (hm : ComputableTidilyInPolyTime m encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => toB (m a)) encIn encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp hm
theorem uN_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ × ℕ => uN p.1 p.2.1 p.2.2)
    (encPair encDD (encPair encUnary encUnary)) encIntBin := by
  unfold uN; fun_prop
@[fun_prop] theorem uN_pt'  {x0 : γ → DT} {x1 : γ → ℕ} {x2 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary)
    (hx2 : ComputableTidilyInPolyTime x2 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => uN (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (uN_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem uD_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ × ℕ => uD p.1 p.2.1 p.2.2)
    (encPair encDD (encPair encUnary encUnary)) encIntBin := by
  unfold uD; fun_prop
@[fun_prop] theorem uD_pt'  {x0 : γ → DT} {x1 : γ → ℕ} {x2 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary)
    (hx2 : ComputableTidilyInPolyTime x2 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => uD (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (uD_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem tnumC_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ => tnumC p.1 p.2)
    (encPair encDD encUnary) encIntBin := by
  unfold tnumC; fun_prop
@[fun_prop] theorem tnumC_pt'  {x0 : γ → DT} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => tnumC (x0 a) (x1 a)) encIn encIntBin := by
  have h := (tnumC_pt ).comp (hx0.prod hx1)
  exact h
theorem tdenC_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ => tdenC p.1 p.2)
    (encPair encDD encUnary) encIntBin := by
  unfold tdenC; fun_prop
@[fun_prop] theorem tdenC_pt'  {x0 : γ → DT} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => tdenC (x0 a) (x1 a)) encIn encIntBin := by
  have h := (tdenC_pt ).comp (hx0.prod hx1)
  exact h
theorem bigLC_pt  : ComputableTidilyInPolyTime bigLC encDD encIntBin := by
  unfold bigLC; fun_prop
@[fun_prop] theorem bigLC_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => bigLC (x a)) encIn encIntBin := by
  have h := (bigLC_pt ).comp hx
  exact h
theorem tauC_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ => tauC p.1 p.2)
    (encPair encDD encUnary) encIntBin := by
  unfold tauC; fun_prop
@[fun_prop] theorem tauC_pt'  {x0 : γ → DT} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => tauC (x0 a) (x1 a)) encIn encIntBin := by
  have h := (tauC_pt ).comp (hx0.prod hx1)
  exact h
theorem parNodeC_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ => parNodeC p.1 p.2)
    (encPair encDD encUnary) encUnary := by
  unfold parNodeC; fun_prop
@[fun_prop] theorem parNodeC_pt'  {x0 : γ → DT} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => parNodeC (x0 a) (x1 a)) encIn encUnary := by
  have h := (parNodeC_pt ).comp (hx0.prod hx1)
  exact h
theorem adoptC_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ × ℕ => adoptC p.1 p.2.1 p.2.2)
    (encPair encDD (encPair encUnary encUnary)) encBool := by
  unfold adoptC; fun_prop
@[fun_prop] theorem adoptC_pt'  {x0 : γ → DT} {x1 : γ → ℕ} {x2 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary)
    (hx2 : ComputableTidilyInPolyTime x2 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => adoptC (x0 a) (x1 a) (x2 a)) encIn encBool := by
  have h := (adoptC_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem betaC_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ × ℕ × ℕ => betaC p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encDD (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold betaC; fun_prop
@[fun_prop] theorem betaC_pt'  {x0 : γ → DT} {x1 : γ → ℕ} {x2 : γ → ℕ} {x3 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary)
    (hx2 : ComputableTidilyInPolyTime x2 encIn encUnary)
    (hx3 : ComputableTidilyInPolyTime x3 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => betaC (x0 a) (x1 a) (x2 a) (x3 a)) encIn encUnary := by
  have h := (betaC_pt ).comp (hx0.prod (hx1.prod (hx2.prod hx3)))
  exact h
theorem fNC_pt  : ComputableTidilyInPolyTime (fun p : DT × ℕ => fNC p.1 p.2)
    (encPair encDD encUnary) encIntBin := by
  unfold fNC; fun_prop
@[fun_prop] theorem fNC_pt'  {x0 : γ → DT} {x1 : γ → ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => fNC (x0 a) (x1 a)) encIn encIntBin := by
  have h := (fNC_pt ).comp (hx0.prod hx1)
  exact h
theorem bigFC_pt  : ComputableTidilyInPolyTime bigFC encDD encIntBin := by
  unfold bigFC; fun_prop
@[fun_prop] theorem bigFC_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => bigFC (x a)) encIn encIntBin := by
  have h := (bigFC_pt ).comp hx
  exact h
end PT
end ForestPersuasion.GenAux
namespace ForestPersuasion.GenAux
open Turing.MultiTapeTM
open ForestPersuasion.Symmetric ForestPersuasion.Compact
section PT
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem cFinish_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cFinish p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cFinish; fun_prop
@[fun_prop] theorem cFinish_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cFinish (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cFinish_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cOutW_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cOutW p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cOutW; fun_prop
@[fun_prop] theorem cOutW_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cOutW (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cOutW_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cOutY_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cOutY p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cOutY; fun_prop
@[fun_prop] theorem cOutY_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cOutY (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cOutY_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cInnW_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cInnW p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cInnW; fun_prop
@[fun_prop] theorem cInnW_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cInnW (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cInnW_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cInnY_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cInnY p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cInnY; fun_prop
@[fun_prop] theorem cInnY_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cInnY (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cInnY_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cOvf_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cOvf p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cOvf; fun_prop
@[fun_prop] theorem cOvf_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cOvf (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cOvf_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cLawY_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cLawY p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cLawY; fun_prop
@[fun_prop] theorem cLawY_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cLawY (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cLawY_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cMart_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cMart p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cMart; fun_prop
@[fun_prop] theorem cMart_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cMart (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cMart_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cRoot_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cRoot p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cRoot; fun_prop
@[fun_prop] theorem cRoot_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cRoot (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cRoot_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cPrior_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => cPrior p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold cPrior; fun_prop
@[fun_prop] theorem cPrior_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cPrior (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (cPrior_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem cStart_pt  : ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ => cStart p.1 p.2)
    (encPair (encList encUnary) (encList encUnary)) encIntBin := by
  unfold cStart; fun_prop
@[fun_prop] theorem cStart_pt'  {x0 : γ → List ℕ} {x1 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn (encList encUnary))
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cStart (x0 a) (x1 a)) encIn encIntBin := by
  have h := (cStart_pt ).comp (hx0.prod hx1)
  exact h
theorem cLawW_pt  : ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ => cLawW p.1 p.2)
    (encPair (encList encUnary) (encList encUnary)) encIntBin := by
  unfold cLawW; fun_prop
@[fun_prop] theorem cLawW_pt'  {x0 : γ → List ℕ} {x1 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn (encList encUnary))
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cLawW (x0 a) (x1 a)) encIn encIntBin := by
  have h := (cLawW_pt ).comp (hx0.prod hx1)
  exact h
theorem cObjW_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ => cObjW p.1 p.2)
    (encPair encDD (encList encUnary)) encIntBin := by
  unfold cObjW; fun_prop
@[fun_prop] theorem cObjW_pt'  {x0 : γ → DT} {x1 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => cObjW (x0 a) (x1 a)) encIn encIntBin := by
  have h := (cObjW_pt ).comp (hx0.prod hx1)
  exact h
theorem coefC_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ × List ℕ => coefC p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encList encUnary) (encList encUnary))) encIntBin := by
  unfold coefC; fun_prop
@[fun_prop] theorem coefC_pt'  {x0 : γ → DT} {x1 : γ → List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => coefC (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (coefC_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem entryC_pt  : ComputableTidilyInPolyTime (fun p : DT × (Bool × List ℕ) × List ℕ => entryC p.1 p.2.1 p.2.2)
    (encPair encDD (encPair (encPair encBool (encList encUnary)) (encList encUnary))) encIntBin := by
  unfold entryC; fun_prop
@[fun_prop] theorem entryC_pt'  {x0 : γ → DT} {x1 : γ → Bool × List ℕ} {x2 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encPair encBool (encList encUnary)))
    (hx2 : ComputableTidilyInPolyTime x2 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => entryC (x0 a) (x1 a) (x2 a)) encIn encIntBin := by
  have h := (entryC_pt ).comp (hx0.prod (hx1.prod hx2))
  exact h
theorem rhsE_pt  : ComputableTidilyInPolyTime (fun p : DT × List ℕ => rhsE p.1 p.2)
    (encPair encDD (encList encUnary)) encIntBin := by
  unfold rhsE; fun_prop
@[fun_prop] theorem rhsE_pt'  {x0 : γ → DT} {x1 : γ → List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => rhsE (x0 a) (x1 a)) encIn encIntBin := by
  have h := (rhsE_pt ).comp (hx0.prod hx1)
  exact h
theorem rhsC_pt  : ComputableTidilyInPolyTime (fun p : DT × (Bool × List ℕ) => rhsC p.1 p.2)
    (encPair encDD (encPair encBool (encList encUnary))) encIntBin := by
  unfold rhsC; fun_prop
@[fun_prop] theorem rhsC_pt'  {x0 : γ → DT} {x1 : γ → Bool × List ℕ}
    (hx0 : ComputableTidilyInPolyTime x0 encIn encDD)
    (hx1 : ComputableTidilyInPolyTime x1 encIn (encPair encBool (encList encUnary))) :
    ComputableTidilyInPolyTime (fun a => rhsC (x0 a) (x1 a)) encIn encIntBin := by
  have h := (rhsC_pt ).comp (hx0.prod hx1)
  exact h
theorem objC_pt  : ComputableTidilyInPolyTime objC (encList encUnary) encIntBin := by
  unfold objC; fun_prop
@[fun_prop] theorem objC_pt'  {x : γ → List ℕ} (hx : ComputableTidilyInPolyTime x encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun a => objC (x a)) encIn encIntBin := by
  have h := (objC_pt ).comp hx
  exact h
theorem encodeIntAsRat_pt  : ComputableTidilyInPolyTime encodeIntAsRat encIntBin (encList encNat) := by
  unfold encodeIntAsRat; fun_prop
@[fun_prop] theorem encodeIntAsRat_pt'  {x : γ → ℤ} (hx : ComputableTidilyInPolyTime x encIn encIntBin) :
    ComputableTidilyInPolyTime (fun a => encodeIntAsRat (x a)) encIn (encList encNat) := by
  have h := (encodeIntAsRat_pt ).comp hx
  exact h
theorem sCt_pt (t : ℕ) : ComputableTidilyInPolyTime (sCt t) encUnary (encList (encList encUnary)) := by
  unfold sCt; fun_prop
@[fun_prop] theorem sCt_pt' (t : ℕ) {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (sCt t) (x a)) encIn (encList (encList encUnary)) := by
  have h := (sCt_pt t).comp hx
  exact h
theorem oCt_pt (t : ℕ) : ComputableTidilyInPolyTime (oCt t) encUnary (encList (encList encUnary)) := by
  unfold oCt; fun_prop
@[fun_prop] theorem oCt_pt' (t : ℕ) {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (oCt t) (x a)) encIn (encList (encList encUnary)) := by
  have h := (oCt_pt t).comp hx
  exact h
theorem yCt_pt (t : ℕ) : ComputableTidilyInPolyTime (yCt t) encUnary (encList (encList encUnary)) := by
  unfold yCt; fun_prop
@[fun_prop] theorem yCt_pt' (t : ℕ) {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (yCt t) (x a)) encIn (encList (encList encUnary)) := by
  have h := (yCt_pt t).comp hx
  exact h
theorem lCt_pt (t : ℕ) : ComputableTidilyInPolyTime (lCt t) encUnary (encList (encList encUnary)) := by
  unfold lCt; fun_prop
@[fun_prop] theorem lCt_pt' (t : ℕ) {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (lCt t) (x a)) encIn (encList (encList encUnary)) := by
  have h := (lCt_pt t).comp hx
  exact h
theorem wC_pt  : ComputableTidilyInPolyTime wC encUnary (encList (encList encUnary)) := by
  unfold wC; fun_prop
@[fun_prop] theorem wC_pt'  {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => wC (x a)) encIn (encList (encList encUnary)) := by
  have h := (wC_pt ).comp hx
  exact h
theorem rC_pt  : ComputableTidilyInPolyTime rC encUnary (encList (encList encUnary)) := by
  unfold rC; fun_prop
@[fun_prop] theorem rC_pt'  {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => rC (x a)) encIn (encList (encList encUnary)) := by
  have h := (rC_pt ).comp hx
  exact h
theorem eqnC_pt  : ComputableTidilyInPolyTime eqnC encUnary (encList (encList encUnary)) := by
  unfold eqnC; fun_prop
@[fun_prop] theorem eqnC_pt'  {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => eqnC (x a)) encIn (encList (encList encUnary)) := by
  have h := (eqnC_pt ).comp hx
  exact h
theorem varC_pt  : ComputableTidilyInPolyTime varC encUnary (encList (encList encUnary)) := by
  unfold varC; fun_prop
@[fun_prop] theorem varC_pt'  {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => varC (x a)) encIn (encList (encList encUnary)) := by
  have h := (varC_pt ).comp hx
  exact h
theorem rowC_pt  : ComputableTidilyInPolyTime rowC encUnary (encList (encPair encBool (encList encUnary))) := by
  unfold rowC; fun_prop
@[fun_prop] theorem rowC_pt'  {x : γ → ℕ} (hx : ComputableTidilyInPolyTime x encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => rowC (x a)) encIn (encList (encPair encBool (encList encUnary))) := by
  have h := (rowC_pt ).comp hx
  exact h
theorem genH_pt : ComputableTidilyInPolyTime genH encDD (encList encNat) := by
  have hr : ComputableTidilyInPolyTime (fun d => toB (rowC (dn d)).length) encDD encNat := by
    have h1 := (ComputableTidilyInPolyTime.length (encPair encBool (encList encUnary))).comp (rowC_pt' dn_pt)
    exact toB_pt' h1
  have hv : ComputableTidilyInPolyTime (fun d => toB (varC (dn d)).length) encDD encNat := by
    have h1 := (ComputableTidilyInPolyTime.length (encList encUnary)).comp (varC_pt' dn_pt)
    exact toB_pt' h1
  unfold genH
  exact ComputableTidilyInPolyTime.cons' hr (ComputableTidilyInPolyTime.cons' hv (ComputableTidilyInPolyTime.const []))
@[fun_prop] theorem genH_pt' {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => genH (x a)) encIn (encList encNat) := by
  have h := genH_pt.comp hx
  exact h
theorem genM_pt  : ComputableTidilyInPolyTime genM encDD (encList encNat) := by
  unfold genM; fun_prop
@[fun_prop] theorem genM_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => genM (x a)) encIn (encList encNat) := by
  have h := (genM_pt ).comp hx
  exact h
theorem genR_pt  : ComputableTidilyInPolyTime genR encDD (encList encNat) := by
  unfold genR; fun_prop
@[fun_prop] theorem genR_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => genR (x a)) encIn (encList encNat) := by
  have h := (genR_pt ).comp hx
  exact h
theorem genO_pt  : ComputableTidilyInPolyTime genO encDD (encList encNat) := by
  unfold genO; fun_prop
@[fun_prop] theorem genO_pt'  {x : γ → DT} (hx : ComputableTidilyInPolyTime x encIn encDD) :
    ComputableTidilyInPolyTime (fun a => genO (x a)) encIn (encList encNat) := by
  have h := (genO_pt ).comp hx
  exact h
theorem gen_pt : ComputableTidilyInPolyTime gen encDD (encList encNat) := by
  unfold gen; fun_prop
end PT
end ForestPersuasion.GenAux
namespace ForestPersuasion.GenAux
open Turing.MultiTapeTM
open ForestPersuasion.Symmetric ForestPersuasion.Compact
variable (R : RawInstance)
@[simp] theorem dn_data : dn (dataOf R) = R.n := rfl
@[simp] theorem dpar_data : dpar (dataOf R) = parC R := rfl
@[simp] theorem priN_data : priN (dataOf R) = R.prior.num := rfl
@[simp] theorem priD_data : priD (dataOf R) = (R.prior.den : ℤ) := rfl
theorem getL_data (i : Fin R.n) : getL (dus (dataOf R)) i.val =
    [qOf (R.receiverUtility i false false), qOf (R.receiverUtility i false true),
      qOf (R.receiverUtility i true false), qOf (R.receiverUtility i true true)] := by
  simp [getL, dus, dataOf, List.getD_eq_getElem?_getD, List.getElem?_map]
@[simp] theorem uN0 (i : Fin R.n) : uN (dataOf R) i.val 0 = (R.receiverUtility i false false).num := by
  simp [uN, getQ1, getL_data, qOf]
@[simp] theorem uN1 (i : Fin R.n) : uN (dataOf R) i.val 1 = (R.receiverUtility i false true).num := by
  simp [uN, getQ1, getL_data, qOf]
@[simp] theorem uN2 (i : Fin R.n) : uN (dataOf R) i.val 2 = (R.receiverUtility i true false).num := by
  simp [uN, getQ1, getL_data, qOf]
@[simp] theorem uN3 (i : Fin R.n) : uN (dataOf R) i.val 3 = (R.receiverUtility i true true).num := by
  simp [uN, getQ1, getL_data, qOf]
@[simp] theorem uD0 (i : Fin R.n) : uD (dataOf R) i.val 0 = (R.receiverUtility i false false).den := by
  simp [uD, getQ2, getL_data, qOf]
@[simp] theorem uD1 (i : Fin R.n) : uD (dataOf R) i.val 1 = (R.receiverUtility i false true).den := by
  simp [uD, getQ2, getL_data, qOf]
@[simp] theorem uD2 (i : Fin R.n) : uD (dataOf R) i.val 2 = (R.receiverUtility i true false).den := by
  simp [uD, getQ2, getL_data, qOf]
@[simp] theorem uD3 (i : Fin R.n) : uD (dataOf R) i.val 3 = (R.receiverUtility i true true).den := by
  simp [uD, getQ2, getL_data, qOf]
theorem tnumC_eq (i : Fin R.n) : tnumC (dataOf R) i.val = tnum R i := by
  simp only [tnumC, tnum, uN0, uN1, uN2, uN3, uD0, uD1, uD2, uD3]
theorem tdenC_eq (i : Fin R.n) : tdenC (dataOf R) i.val = tden R i := by
  simp only [tdenC, tden, uN0, uN1, uN2, uN3, uD0, uD1, uD2, uD3]
theorem bigLC_eq : bigLC (dataOf R) = bigL R := by
  unfold bigLC bigL
  rw [dn_data, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact tdenC_eq R i
theorem tauC_eq (g : Fin (R.n + 2)) : tauC (dataOf R) g.val = tauN R g := by
  unfold tauC tauN
  by_cases h : g.val < 2
  · simp [h, bigLC_eq]
  · rw [if_neg h, dif_neg h]
    have ht := tnumC_eq R ⟨g.val - 2, by omega⟩
    simp only at ht
    rw [ht, dn_data, ← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
    congr 2
    refine (List.map_congr_left (fun i _ => ?_)).trans (congrArg _ (List.filter_congr (fun i _ => ?_)))
    · exact tdenC_eq R i
    · simp [Fin.ext_iff]
theorem getB_parC (ξ : Fin R.n) : getB (parC R) ξ.val = pcode (R.parent ξ) := by
  simp [getB, parC, List.getD_eq_getElem?_getD, List.getElem?_map]
theorem parNodeC_eq (ξ : Fin R.n) : parNodeC (dataOf R) ξ.val = (parentNode R ξ).val := by
  unfold parNodeC parentNode
  rw [dpar_data, getB_parC, dn_data]
  cases h : R.parent ξ with
  | none => simp [pcode, capU]
  | some p =>
    have := p.isLt
    simp [pcode, capU]
theorem adoptC_eq (ξ : Fin R.n) (g : Fin (R.n + 2)) : adoptC (dataOf R) ξ.val g.val = adoptZ R ξ g := by
  unfold adoptC adoptZ
  rw [← tauC_eq, ← tauC_eq]
  rfl
theorem betaC_eq (ξ : Fin R.n) (b : St R.n) :
    betaC (dataOf R) ξ.val b.1.val b.2.val = betaZ R ξ b := by
  unfold betaC betaZ
  rw [adoptC_eq]
theorem hfk (k : Fin (R.n + 1)) : (List.finRange (R.n + 1))[k.val]? = some k := by
  rw [List.getElem?_eq_getElem (by simpa using k.isLt)]
  simp
theorem getQ_fs1 (k : Fin (R.n + 1)) : getQ1 (dfs (dataOf R)) k.val = (R.senderUtility k).num := by
  simp [getQ1, dfs, dataOf, fsQ, qOf, List.getD_eq_getElem?_getD, List.getElem?_map, hfk R k]
theorem getQ_fs2 (k : Fin (R.n + 1)) : getQ2 (dfs (dataOf R)) k.val = (R.senderUtility k).den := by
  simp [getQ2, dfs, dataOf, fsQ, qOf, List.getD_eq_getElem?_getD, List.getElem?_map, hfk R k]
theorem bigFC_eq : bigFC (dataOf R) = bigF R := by
  unfold bigFC bigF
  rw [dn_data, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact getQ_fs2 R i
theorem fNC_eq (κ : Fin (R.n + 1)) : fNC (dataOf R) κ.val = fN R κ := by
  unfold fNC fN
  rw [getQ_fs1, dn_data, ← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  congr 2
  refine (List.map_congr_left (fun i _ => ?_)).trans (congrArg _ (List.filter_congr (fun i _ => ?_)))
  · exact getQ_fs2 R i
  · simp [Fin.ext_iff]
end ForestPersuasion.GenAux
namespace ForestPersuasion.GenAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact
def encV {n : ℕ} : Var n → List ℕ
  | Sum.inl _ => [0]
  | Sum.inr (Sum.inl (j, ξ, a, c)) => [1, j.val, ξ.val, a.1.val, a.2.val, c.val]
  | Sum.inr (Sum.inr (j, ξ, a, c, b)) =>
      [2, j.val, ξ.val, a.1.val, a.2.val, c.val, b.1.val, b.2.val]
def encE {n : ℕ} : Eqn n → List ℕ
  | .start j a c => [0, j.val, a.1.val, a.2.val, c.val]
  | .finish j a c => [1, j.val, a.1.val, a.2.val, c.val]
  | .out j ξ a c => [2, j.val, ξ.val, a.1.val, a.2.val, c.val]
  | .inn j ξ a c => [3, j.val, ξ.val, a.1.val, a.2.val, c.val]
  | .ovf j ξ a c b => [4, j.val, ξ.val, a.1.val, a.2.val, c.val, b.1.val, b.2.val]
  | .law ξ b => [5, ξ.val, b.1.val, b.2.val]
  | .mart ξ b => [6, ξ.val, b.1.val, b.2.val]
  | .rootGrid a => [7, a.1.val, a.2.val]
  | .prior w => [8, if w then 1 else 0]
  | .obj => [9]
theorem range_eq_fin (m : ℕ) : List.range m = (List.finRange m).map Fin.val :=
  (List.map_coe_finRange_eq_range).symm
theorem wC_eq (n : ℕ) :
    wC n = (wList n).map (fun w => encV (n := n) (Sum.inr (Sum.inl w))) := by
  simp only [wC, wList, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
    List.flatMap_assoc, List.map_map, Function.comp_def, encV]
theorem yCt_eq (n : ℕ) :
    yCt 2 n = (yList n).map (fun y => encV (n := n) (Sum.inr (Sum.inr y))) := by
  simp only [yCt, yList, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
    List.flatMap_assoc, List.map_map, Function.comp_def, encV]
theorem varC_eq (n : ℕ) : varC n = (varList n).map encV := by
  rw [varC, varList, List.map_append, List.map_append, List.map_map, List.map_map, wC_eq, yCt_eq]
  rfl
theorem eqnC_eq (n : ℕ) : eqnC n = (eqnList n).map encE := by
  simp only [eqnC, eqnList, List.map_append]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              · congr 1
                · simp only [sCt, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
                    List.flatMap_assoc, List.map_map, Function.comp_def, encE]
                · simp only [sCt, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
                    List.flatMap_assoc, List.map_map, Function.comp_def, encE]
              · simp only [oCt, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
                  List.flatMap_assoc, List.map_map, Function.comp_def, encE]
            · simp only [oCt, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
                List.flatMap_assoc, List.map_map, Function.comp_def, encE]
          · simp only [yCt, yList, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
              List.flatMap_assoc, List.map_map, Function.comp_def, encE]
        · simp only [lCt, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
            List.flatMap_assoc, List.map_map, Function.comp_def, encE]
      · simp only [lCt, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
          List.flatMap_assoc, List.map_map, Function.comp_def, encE]
    · simp only [rC, stList, range_eq_fin, List.map_flatMap, List.flatMap_map,
        List.flatMap_assoc, List.map_map, Function.comp_def, encE]
theorem rowC_eq (n : ℕ) : rowC n = (rowList n).map (fun r => (r.1, encE r.2)) := by
  rw [rowC, rowList, eqnC_eq, List.flatMap_map, List.map_flatMap]
  rfl
end ForestPersuasion.GenAux
namespace ForestPersuasion.GenAux
open Turing.MultiTapeTM
open ForestPersuasion.Symmetric ForestPersuasion.Compact
variable (R : RawInstance)
theorem fin_eq_succ {n : ℕ} (x : Fin (n + 1)) (ξ : Fin n) : x = ξ.succ ↔ x.val = ξ.val + 1 :=
  Fin.ext_iff
theorem fin_eq_castSucc {n : ℕ} (x : Fin (n + 1)) (ξ : Fin n) : x = ξ.castSucc ↔ x.val = ξ.val :=
  Fin.ext_iff
theorem fin_eq_last {n : ℕ} (x : Fin (n + 1)) : x = Fin.last n ↔ x.val = n := Fin.ext_iff
theorem betaC_eq' (ξ : Fin R.n) (g : Fin (R.n + 2)) (k : Fin (R.n + 1)) :
    betaC (dataOf R) ξ.val g.val k.val = betaZ R ξ (g, k) := betaC_eq R ξ (g, k)
theorem coefC_eq (e : Eqn R.n) (v : Var R.n) :
    coefC (dataOf R) (encE e) (encV v) = coefZ R e v := by
  rcases v with _ | ⟨j', ξ', ⟨g', k'⟩, c'⟩ | ⟨j', ξ', ⟨g', k'⟩, c', ⟨h', l'⟩⟩ <;>
  cases e <;> dsimp only [coefZ] <;>
  simp [coefC, encE, encV, cd, cStart, cFinish, cOutW, cOutY, cInnW, cInnY, cOvf, cLawW,
    cLawY, cMart, cRoot, cPrior, cObjW, ind, Fin.val_inj, Prod.ext_iff, bigFC_eq, fNC_eq,
    parNodeC_eq, tauC_eq, fin_eq_succ, fin_eq_castSucc, fin_eq_last, betaC_eq', and_assoc]
theorem entryC_eq (r : Bool × Eqn R.n) (v : Var R.n) :
    entryC (dataOf R) (r.1, encE r.2) (encV v) = entryZ R r v := by
  simp [entryC, entryZ, coefC_eq]
theorem rhsE_eq (e : Eqn R.n) : rhsE (dataOf R) (encE e) = rhsZ R e := by
  cases e with
  | prior w => cases w <;> simp [rhsE, rhsZ, encE, cd]
  | _ => simp [rhsE, rhsZ, encE, cd]
theorem rhsC_eq (r : Bool × Eqn R.n) : rhsC (dataOf R) (r.1, encE r.2) = rowRhsZ R r := by
  simp [rhsC, rowRhsZ, rhsE_eq]
theorem objC_eq (v : Var R.n) : objC (encV v) = objZ v := by
  rcases v with _ | _ | _ <;> simp [objC, objZ, encV, cd]
theorem gen_data : gen (dataOf R) = lpWord R := by
  unfold gen genH genM genR genO lpWord
  rw [dn_data, rowC_eq, varC_eq]
  simp only [List.length_map, toB, List.flatMap_map, entryC_eq, rhsC_eq, objC_eq]
end ForestPersuasion.GenAux
open ForestPersuasion.Symmetric ForestPersuasion.Compact Turing.MultiTapeTM
theorem solution :
    ∃ F : List Bool → List ℕ, ComputableInPolyTime F encBits (encList encNat) ∧
      ∀ I : Instance, F (encodeInstance I) = lpWord I.val := by
  have hp : ComputableTidilyInPolyTime ForestPersuasion.GenAux.parse encBits
      ForestPersuasion.GenAux.encDD := ForestPersuasion.GenAux.parse_pt
  refine ⟨fun w => ForestPersuasion.GenAux.gen (ForestPersuasion.GenAux.parse w), ?_, ?_⟩
  · exact (ForestPersuasion.GenAux.gen_pt.comp hp).computableInPolyTime
  · intro I
    show ForestPersuasion.GenAux.gen (ForestPersuasion.GenAux.parse (encodeRaw I.val)) = _
    rw [ForestPersuasion.GenAux.parse_encodeRaw, ForestPersuasion.GenAux.gen_data]
