-- Prove2me | solution 1 for PvsNP.WitnessGeneration.power_bounds_for_first_missing_answer
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T07:54:22.333458+00:00
-- url     : https://prove2.me/submissions/892e5d04-89eb-40fb-9ad8-9017dccf6722

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

/-!
# Two exponents for the first missed answer of one fixed verifier

The upper bound counts distinct programs up to output-preserving
compression. The lower bound builds a machine generating any specified
short prefix and copying the remainder from its independent advice.
The assertions are about one family, with no separation assumption.
-/

namespace PvsNP.Many
abbrev Str := List Bool
def snapshot (w : Str) (T : ℕ) (p : ℕ × ℕ) :=
  simulate (decodeDesc p.1.bits.dropLast)
    ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T

def sample (w : Str) (T : ℕ) : Finset Str :=
  (((Finset.range T ×ˢ Finset.range T).filter
    (fun p => (snapshot w T p).2 = true)).image
      (fun p => (snapshot w T p).1.map (fun a => decide (a = 1))))

def candidates (B : ℕ) : Finset Str :=
  (Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)

def solutions (x : Str) (B : ℕ) : Finset Str :=
  (candidates B).filter (fun y => y.length ≤ B ∧
    simulate (decodeDesc (unframe x)) ((frame x ++ y).map Bool.toNat) B = ([1],true))

theorem index (a : Str) :
    ∃ j : ℕ, j.bits.dropLast = a ∧ j < 2^(a.length+1) := by
  let j := ofBits (a ++ [true])
  have bits : j.bits = a ++ [true] := by unfold j; rw [bits_ofBits,List.rdropWhile_append]; rfl
  exact ⟨j,by simp [bits], Nat.size_le.mp (by rw [← Nat.size_eq_bits_len,bits]; simp)⟩


theorem solutions_iff (x y : Str) (B : ℕ) :
    y ∈ solutions x B ↔ y.length ≤ B ∧ simulate (decodeDesc (unframe x))
      ((frame x ++ y).map Bool.toNat) B = ([1],true) := by
  rw [solutions,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨j,eq,lt⟩ := index y
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
    (lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h.1))),eq⟩

theorem halted_output {d : Desc} {w : List ℕ} {t T : ℕ} {o : List ℕ}
    (le : t ≤ T) (out : simulate d w t = (o,true)) :
    simulate d w T = (o,true) := by
  let c := (stepOut d w)^[t] (init d, [])
  have stopped : c.1.state = none := Option.isNone_iff_eq_none.mp (congrArg Prod.snd out)
  have fixed : stepOut d w c = c := by simp [stepOut,Universal.step,stopped]
  have eq : (stepOut d w)^[T] (init d, []) = c := by
    rw [← Nat.sub_add_cancel le, Function.iterate_add_apply]
    exact Function.iterate_fixed fixed _
  unfold simulate
  rw [eq]
  exact out

theorem sample_intro {M : Desc} {w a y : Str} {T t : ℕ}
    (time : t ≤ T) (small : 2^((eDesc M).length+1) ≤ T) (adv : 2^(a.length+1) ≤ T)
    (out : simulate M ((frame w ++ a).map Bool.toNat) t = (y.map Bool.toNat,true)) :
    y ∈ sample w T := by
  obtain ⟨i,ei,li⟩ := index (eDesc M)
  obtain ⟨j,ej,lj⟩ := index a
  have eq : snapshot w T (i,j) = (y.map Bool.toNat,true) := by
    simp only [snapshot,ei,ej,decodeDesc_eDesc]
    exact halted_output time out
  refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (li.trans_le small),Finset.mem_range.mpr (lj.trans_le adv)⟩,
    by rw [eq]⟩,?_⟩
  simp [eq,List.map_map,Function.comp_def]

end PvsNP.Many

namespace PvsNP.GapHash
open Many
def input (x : Str) (B : ℕ) : Str := frame x ++ List.replicate B true
def rank (y : Str) := y.foldr (fun v m => v.toNat + 2*m) (1:ℕ)
theorem fits {x : Str} {B : ℕ} {y : Str} (hy : y ∈ solutions x B) :
    y.length ≤ (input x B).length := by
  have := (Finset.mem_filter.mp hy).2.1
  simp only [input,List.length_append,List.length_replicate]
  omega
theorem rank_bounds (v : Str) : 2^v.length ≤ rank v ∧ rank v < 2^(v.length+1) := by
  induction v with
  | nil => exact ⟨le_rfl,by decide⟩
  | cons b v ih =>
    rw [show rank (b::v) = b.toNat + 2*rank v from rfl,List.length_cons,pow_succ,pow_succ]
    rw [pow_succ] at ih
    have le : b.toNat ≤ 1 := by cases b <;> decide
    omega
theorem rank_lt_of_shorter {z y : Str} (short : z.length < y.length) : rank z < rank y :=
  (rank_bounds z).2.trans_le ((Nat.pow_le_pow_right (by decide) short).trans (rank_bounds y).1)
end PvsNP.GapHash

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
abbrev Bits := List Bool

theorem front (w : Bits) : 2*(unframe w).length ≤ w.length := by
  match w with
  | [] => decide
  | [true] => decide
  | false :: ws => simp [unframe]
  | true :: b :: ws =>
    have := front ws
    simp only [unframe,List.length_cons]
    omega

theorem split (w : Bits) (nonempty : dropFrame w ≠ []) :
    2*(unframe w).length + 1 + (dropFrame w).length ≤ w.length := by
  match w with
  | [] | [true] => contradiction
  | false :: ws => simp [unframe,dropFrame,Nat.add_comm]
  | true :: b :: ws =>
    have := split ws nonempty
    simp only [unframe,dropFrame,List.length_cons]
    omega


abbrev decodeRow := (Decoder.pair keyDecoder actDecoder).decode
def a : Desc := ⟨0,0,[(⟨0,some 1,[]⟩,⟨.zero,[],some 1,none⟩)]⟩
def half (k : ℕ) := (frame (List.replicate k true)).dropLast
end PvsNP.RawCost

private theorem read_tag (i : ℕ) : ofBits i.bits = i := Nat.foldr_bit_bits _

/- Compact -/
section
set_option autoImplicit false

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many

/-- Omit terminators of the last frames at three different depths.
The total decoder treats a trailing partial frame as closed. -/
def tinyRow := frame (false :: half 2) ++ [false,false] ++ half 2
def tinyDesc := [false,false] ++ (frame tinyRow).dropLast
def compact := (frame tinyDesc).dropLast
def inst := frame compact ++ List.replicate 44 true

theorem compact_verifies : decodeDesc (unframe compact) = a := by
  change (⟨0,0,(frames (frame tinyRow).dropLast).map
    (Decoder.pair keyDecoder actDecoder).decode⟩ : Desc) = _
  rw [frames_of_ne_nil (by decide),show dropFrame (frame tinyRow).dropLast = [] by rfl,frames_nil]
  have node : (Decoder.pair keyDecoder actDecoder).decode tinyRow =
      (⟨0,some 1,[]⟩,⟨.zero,[],some 1,none⟩) := by
    change ((⟨0,some 1,(frames []).map symDecoder.decode⟩ : Key),
      (⟨.zero,(frames []).map tapeActDecoder.decode,some 1,none⟩ : Act)) = _
    rw [frames_nil]; rfl
  rw [show unframe (frame tinyRow).dropLast = tinyRow by rfl,List.map_cons,node]
  rfl

theorem compact_all (y : List Bool) (h : y.length ≤ 44) : y ∈ solutions compact 44 := by
  rw [solutions_iff,compact_verifies]
  exact ⟨h,halted_output (show 1 ≤ 44 by decide) (by rfl)⟩

set_option maxRecDepth 4096 in
theorem compact_size : compact.length = 72 ∧ inst.length = 189 ∧
    (frame inst).count false = 8 := by exact ⟨rfl,rfl,rfl⟩

end PvsNP.RawCost
end

/- RankCode -/
section
/-! A short code for the behavior of unrestricted raw machine indices.
We retain only the first occurrence of each identical raw row. No
well-formedness assumption on the decoder's input is needed. -/
set_option autoImplicit false
namespace PvsNP.RankCount
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal RawCost


def tag (n : ℕ) : Bits := frame n.bits
def overheadN (p : ℕ) := p * (2*(2*p+2)+1)

theorem costN (p n : ℕ) : p * (tag n).length ≤ n + overheadN p := by
  rw [tag,length_frame,Nat.size_eq_bits_len]
  have bound (b : ℕ) : p * (2*(b+1)+1) ≤ 2^b + overheadN p := by
    induction b with
    | zero => unfold overheadN; nlinarith
    | succ b ih =>
      by_cases small : b < 2*p
      · have le : 2*(b+1+1)+1 ≤ 2*(2*p+2)+1 := by omega
        exact (Nat.mul_le_mul_left p le).trans (Nat.le_add_left _ _)
      have exp := Nat.lt_two_pow_self (n := b)
      rw [pow_succ]
      nlinarith
  cases h : n.size with
  | zero => unfold overheadN; nlinarith
  | succ b => exact (bound b).trans (Nat.add_le_add_right ((Nat.lt_size).mp (by omega : b < n.size)) _)

def put (v r : Bits) : Bits := tag v.length ++ (v ++ r)
def get (s : Bits) := (dropFrame s).take (ofBits (unframe s))
def rest (s : Bits) := (dropFrame s).drop (ofBits (unframe s))

@[simp] theorem get_put (v r : Bits) : get (put v r) = v := by
  simp only [get,put,tag,unframe_frame_append,dropFrame_frame_append,read_tag,List.take_left]
@[simp] theorem rest_put (v r : Bits) : rest (put v r) = r := by
  simp only [rest,put,tag,unframe_frame_append,dropFrame_frame_append,read_tag,List.drop_left]

def encodeLine (w r : Bits) :=
  let a := dropFrame w
  let b := dropFrame a
  let c := dropFrame b
  put (unframe w) (put (unframe a) (put (unframe b) (put (unframe c)
    (tag (dropFrame c).length ++ r))))

def decodeLine (v : Bits) : Key × Act :=
  let a := rest v
  let b := rest a
  let c := rest b
  (keyDecoder.decode (get v),⟨signDecoder.decode (get a),
    (frames (get b)).map tapeActDecoder.decode,symDecoder.decode (get c),
    symDecoder.decode (List.replicate (ofBits (unframe (rest c))) false)⟩)

def skipLine (v : Bits) := dropFrame (rest (rest (rest (rest v))))

theorem symbol (s : Bits) :
    symDecoder.decode (List.replicate s.length false) = symDecoder.decode s := by
  cases s with
  | nil => rfl
  | cons b w =>
    change some (List.replicate w.length false).length = some w.length
    simp

theorem line_ok (w r : Bits) : decodeLine (encodeLine w r) = decodeRow w := by
  simp only [decodeLine,encodeLine,get_put,rest_put,tag,unframe_frame_append,read_tag,symbol]
  rfl

theorem skip_ok (w r : Bits) : skipLine (encodeLine w r) = r := by
  simp only [skipLine,encodeLine,rest_put,tag,dropFrame_frame_append]

theorem split_le (s : Bits) : 2*(unframe s).length + (dropFrame s).length ≤ s.length := by
  by_cases h : dropFrame s = []
  · simpa [h] using front s
  have := RawCost.split s h
  omega

theorem costLine (w r : Bits) (p : ℕ) :
    2*p*(encodeLine w r).length ≤ (p+2)*w.length + 10*overheadN p + 2*p*r.length := by
  let a := dropFrame w
  let b := dropFrame a
  let c := dropFrame b
  let d := dropFrame c
  have bound : 2*((unframe w).length+(unframe a).length+(unframe b).length+
      (unframe c).length) + d.length ≤ w.length := by
    unfold d c b a
    have h1 := split_le w
    have h2 := split_le (dropFrame w)
    have h3 := split_le (dropFrame (dropFrame w))
    have h4 := split_le (dropFrame (dropFrame (dropFrame w)))
    omega
  change 2*p*(put (unframe w) (put (unframe a) (put (unframe b) (put (unframe c)
    (tag d.length ++ r))))).length ≤ _
  simp only [put,List.length_append]
  nlinarith only [bound, Nat.mul_le_mul_left p bound, costN p (unframe w).length,
    costN p (unframe a).length,costN p (unframe b).length,costN p (unframe c).length,
    costN p d.length, Nat.zero_le (p*d.length)]

end PvsNP.RankCount
end

/- RankTrim -/
section
set_option autoImplicit false
namespace PvsNP.RankCount
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal RawCost Many


def trim : List Bits → List Bits
  | [] => []
  | w :: l => w :: (trim l).filter (· != w)

theorem unique_rows (l : List Bits) : (trim l).Nodup := by
  induction l with
  | nil => simp [trim]
  | cons w l ih =>
    rw [trim,List.nodup_cons]
    exact ⟨by simp,ih.filter _⟩

theorem included (l : List Bits) : (trim l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons w l ih => exact .cons_cons w (List.filter_sublist.trans ih)

theorem first_match (l : List Bits) (p : Bits → Bool) :
    (trim l).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    by_cases hp : p w = true
    · simp [trim,hp]
    have eq : (fun a => decide ((a != w) = true ∧ p a = true)) = p := by
      funext a
      by_cases h : a = w
      · subst a; simp [hp]
      simp [h]
    rw [trim,List.find?_cons_of_neg hp,List.find?_cons_of_neg hp,List.find?_filter,eq,ih]

def mass (l : List Bits) := (l.map List.length).sum

theorem outer_cost (w : Bits) : 2 * mass (frames w) ≤ w.length := by
  by_cases h : w = []
  · simp [h,mass]
  rw [frames_of_ne_nil h]
  have ih := outer_cost (dropFrame w)
  have := split_le w
  simp only [mass,List.map_cons,List.sum_cons] at *
  omega
termination_by w.length
decreasing_by exact length_dropFrame_lt h

theorem thin (l : List Bits) (c : ℕ) (nd : l.Nodup) :
    c*l.length ≤ mass l + c*2^(c+1) := by
  let small := fun w : Bits => decide (w.length < c)
  have estimate (u : List Bits) : c*u.length ≤ mass u + c*(u.filter small).length := by
    induction u with
    | nil => simp [mass]
    | cons w u ih =>
      by_cases h : w.length < c
      · rw [List.filter_cons_of_pos (by simp [small,h])]
        simp only [List.length_cons,mass,List.map_cons,List.sum_cons] at *
        nlinarith
      rw [List.filter_cons_of_neg (by simp [small,h])]
      simp only [List.length_cons,mass,List.map_cons,List.sum_cons] at *
      nlinarith
  have sub : (l.filter small).toFinset ⊆ candidates c := by
    intro w h
    have hs : w.length < c := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
    obtain ⟨j,eq,lt⟩ := Many.index w
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (lt.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))),eq⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup (nd.filter _),Finset.card_range] at bound
  exact (estimate _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left c bound) _)

def codeTable : List Bits → Bits
  | [] => []
  | w :: l => encodeLine w (codeTable l)

def readTable : ℕ → Bits → List (Key × Act)
  | 0,_ => []
  | n+1,s => decodeLine s :: readTable n (skipLine s)

theorem table_ok (l : List Bits) : readTable l.length (codeTable l) = l.map decodeRow := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.length_cons,codeTable,readTable,line_ok,skip_ok,ih,List.map_cons]

theorem table_cost (l : List Bits) (p : ℕ) :
    2*p*(codeTable l).length ≤ (p+2)*mass l + 10*overheadN p*l.length := by
  induction l with
  | nil => simp [codeTable]
  | cons w l ih =>
    have line := costLine w (codeTable l) p
    rw [codeTable,List.length_cons]
    simp only [mass,List.map_cons,List.sum_cons] at *
    nlinarith

def rowsOf (w : Bits) := trim (frames (dropFrame (dropFrame w)))

def reduced (w : Bits) : Desc :=
  ⟨(decodeDesc w).tapes,(decodeDesc w).q₀,(rowsOf w).map decodeRow⟩

theorem keeps (w : Bits) (x : List ℕ) (t : ℕ) :
    simulate (reduced w) x t = simulate (decodeDesc w) x t := by
  have lookup (p : Key × Act → Bool) :
      (reduced w).table.find? p = (decodeDesc w).table.find? p := by
    change ((trim (frames (dropFrame (dropFrame w)))).map decodeRow).find? p =
      ((frames (dropFrame (dropFrame w))).map decodeRow).find? p
    rw [List.find?_map,List.find?_map,first_match]
  have step_eq : stepOut (reduced w) x = stepOut (decodeDesc w) x := by
    funext s
    simp only [stepOut,Universal.step,lookup]
  unfold simulate
  rw [step_eq]
  rfl

end PvsNP.RankCount
end

/- RankPack -/
section
/-! # Counting all outputs by indexing reduced tables and advice -/
set_option autoImplicit false
namespace PvsNP.RankCount
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal RawCost Many


def encode (w : Bits) :=
  tag (decodeDesc w).tapes ++ (tag (decodeDesc w).q₀ ++
    (tag (rowsOf w).length ++ codeTable (rowsOf w)))

def read (v : Bits) : Desc :=
  ⟨ofBits (unframe v), ofBits (unframe (dropFrame v)),
    readTable (ofBits (unframe (dropFrame (dropFrame v))))
      (dropFrame (dropFrame (dropFrame v)))⟩

theorem restore (w : Bits) : read (encode w) = reduced w := by
  simp only [read,encode,tag,unframe_frame_append,dropFrame_frame_append,
    read_tag,table_ok,reduced]

def per (p : ℕ) := 20*overheadN p+4
def loss (p : ℕ) := per p * 2^(per p + 1) + 12*overheadN p

theorem compressed (w : Bits) (p : ℕ) :
    4*p*(encode w).length ≤ (p+8)*w.length + loss p := by
  let l := rowsOf w
  let a := dropFrame w
  let b := dropFrame a
  have base : 2*mass l ≤ w.length := by
    have le : mass l ≤ mass (frames b) :=
      ((included (frames b)).map _).sum_le_sum (by intros; omega)
    exact (Nat.mul_le_mul_left 2 le).trans ((outer_cost b).trans
      ((length_dropFrame_le a).trans (length_dropFrame_le w)))
  have header : 2*(decodeDesc w).tapes + 2*(decodeDesc w).q₀ ≤ w.length := by
    change 2*(unframe w).length + 2*(unframe (dropFrame w)).length ≤ w.length
    have := split_le w
    have := split_le (dropFrame w)
    omega
  have small : per p * l.length ≤ mass l + per p*2^(per p+1) :=
    thin l _ (unique_rows _)
  have table := table_cost l p
  have ta := costN p (decodeDesc w).tapes
  have st := costN p (decodeDesc w).q₀
  have ln := costN p l.length
  change 4*p*(tag (decodeDesc w).tapes ++ (tag (decodeDesc w).q₀ ++
    (tag l.length ++ codeTable l))).length ≤ _
  simp only [List.length_append,loss]
  rw [show per p*l.length = (20*overheadN p+4)*l.length from rfl] at small
  nlinarith only [base,Nat.mul_le_mul_left p base,header,small,table,ta,st,ln]

def generated (w : Bits) (T : ℕ) (z : Bits × ℕ) :=
  (simulate (read z.1) ((frame w ++ z.2.bits.dropLast).map Bool.toNat) T).1.map
    (fun a => decide (a = 1))

theorem sample_bound (w : Bits) {T L p M : ℕ} (pos : 0 < p)
    (limit : T ≤ 2^L) (room : (p+8)*L + loss p ≤ 4*p*M) :
    (sample w T).card ≤ 2^(M+1)*T := by
  let V := candidates M ×ˢ Finset.range T
  have sub : sample w T ⊆ V.image (generated w T) := by
    intro y hy
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ic,jc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp mem).1
    have lt : i < T := Finset.mem_range.mp ic
    let v := i.bits.dropLast
    have short : v.length ≤ L := by
      rw [show v = _ from rfl,List.length_dropLast,Nat.size_eq_bits_len]
      exact (Nat.sub_le _ _).trans (Nat.size_le.mpr (lt.trans_le limit))
    have size : (encode v).length ≤ M := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*p)
      exact (compressed v p).trans ((Nat.add_le_add_right
        (Nat.mul_le_mul_left _ short) _).trans room)
    obtain ⟨q,eq,small⟩ := Many.index (encode v)
    have good : encode v ∈ candidates M := Finset.mem_image.mpr ⟨q,
      Finset.mem_range.mpr (small.trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_succ size))),eq⟩
    refine Finset.mem_image.mpr ⟨(encode v,j),Finset.mem_product.mpr ⟨good,jc⟩,?_⟩
    simp only [generated,restore,keeps,snapshot,v]
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [show V = _ from rfl,Finset.card_product,Finset.card_range]
  apply Nat.mul_le_mul_right T
  exact Finset.card_image_le.trans (Finset.card_range _).le

end PvsNP.RankCount
end

/- RankNear -/
section
/-! # For every polynomial cutoff, a missed answer of rank at most
T^(5/4+ε). The constant verifier accepts all words of length at most B.
This is weaker than the open linear-rank condition. -/
set_option autoImplicit false
namespace PvsNP.RankCount
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal RawCost Many GapHash

private theorem scaling (k C D : ℕ) : ∃ b : ℕ, D < b ∧ (C*b)^k < 2^(4*b) := by
  let u := D + overheadN k + C*k + 1
  let b := 2^u
  have size : u < b := Nat.lt_two_pow_self
  have le : u < b.size := Nat.lt_size.mpr le_rfl
  have tagBound := costN k b
  rw [tag,length_frame,Nat.size_eq_bits_len] at tagBound
  have ku : k*u ≤ b + overheadN k :=
    (Nat.mul_le_mul_left k (show u ≤ 2*b.size+1 by omega)).trans tagBound
  have power : (C+u)*k < 4*b := by
    rw [Nat.add_mul, Nat.mul_comm u k]
    unfold u at *
    omega
  refine ⟨b,by unfold u at *; omega,?_⟩
  calc
    (C*b)^k ≤ (2^C*b)^k := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _
    _ = 2^((C+u)*k) := by rw [pow_mul,pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) power

private theorem capacity (B : ℕ) (hb : 1 ≤ B) :
    2^B ≤ (solutions compact B).card := by
  let all := Finset.univ.image (List.ofFn : (Fin B → Bool) → Bits)
  have count : all.card = 2^B := by
    simp only [all,Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← count]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hy
  rw [solutions_iff,compact_verifies]
  exact ⟨List.length_ofFn.le,halted_output hb (by rfl)⟩

theorem near_rank (q k : ℕ) (pos : 0 < q) :
    ∃ (B T : ℕ), let w := input compact B
                 let A := solutions compact B
                 (w.length+2)^k < T ∧ ∃ y ∈ A, y ∉ sample w T ∧
                   (A.filter fun z => rank z ≤ rank y).card^(4*q) ≤ T^(5*q+1) := by
  let p := 16*q
  have pp : 0 < p := by unfold p; omega
  obtain ⟨b,big,time⟩ := scaling k (5*p+158) (loss p)
  let M := (p+9)*b
  let L := 4*p*b
  let B := M+1+L+1
  let T := 2^L
  let w := input compact B
  let A := solutions compact B
  have bp : 1 ≤ b := by omega
  have room : (p+8)*L + loss p ≤ 4*p*M := by
    unfold L M
    nlinarith
  have small : (sample w T).card < A.card := by
    have count := sample_bound w pp (show T ≤ 2^L from le_rfl) room
    change _ ≤ 2^(M+1) * 2^L at count
    rw [← pow_add] at count
    exact count.trans_lt ((Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.lt_succ_self _)).trans_le (capacity B (by unfold B; omega)))
  obtain ⟨y,valid,miss⟩ := Finset.not_subset.mp
    (show ¬ A ⊆ sample w T from fun sub => small.not_ge (Finset.card_le_card sub))
  refine ⟨B,T,?_,y,valid,miss,?_⟩
  · have n : w.length+2 ≤ (5*p+158)*b := by
      simp only [w,input,List.length_append,List.length_replicate,length_frame,compact_size.1]
      unfold B M L
      nlinarith
    exact (Nat.pow_le_pow_left n k).trans_lt (time.trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold L; nlinarith)))
  · have le : A.card ≤ 2^(B+1) :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_range _).le)
    apply (Nat.pow_le_pow_left ((Finset.card_filter_le _ _).trans le) (4*q)).trans
    change _ ≤ (2^L)^(5*q+1)
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold B L M p
    nlinarith [Nat.mul_le_mul_left q bp]

end PvsNP.RankCount
end

/- RankCounter -/
section
/-!
# Why the compact examples cannot extend to all exponents

Every shorter word precedes a longer word in the chosen ranking. A fixed
positive density in every shorter length layer therefore forces a lower
bound on the ordinal of the longer word. For a sufficiently large cutoff,
a missing answer of small ordinal would violate that lower bound.
-/

set_option autoImplicit false

namespace PvsNP.GapHash
open Many

private theorem count_shorter (A : Finset Str) {D L : ℕ} (pos : 0 < D)
    (dense : ∀ n < L, 2^n ≤ D * (A.filter (fun z => z.length = n)).card) :
    2^L ≤ D * ((A.filter (fun z => z.length < L)).card + 1) := by
  induction L with
  | zero => simpa using (show 1 ≤ D from pos)
  | succ n ih =>
    let U := A.filter (fun z => z.length < n)
    let V := A.filter (fun z => z.length = n)
    have disj : Disjoint U V := by
      refine Finset.disjoint_left.mpr fun z hu hv => ?_
      exact (Finset.mem_filter.mp hu).2.ne (Finset.mem_filter.mp hv).2
    have sub : U ∪ V ⊆ A.filter (fun z => z.length < n+1) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hu | hv
      · obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨mem, Nat.lt_succ_of_lt lt⟩
      · obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨mem, Nat.lt_succ_of_le eq.le⟩
    have sz := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint disj] at sz
    rw [pow_succ', two_mul]
    calc
      _ ≤ D*(U.card+1) + D*V.card := Nat.add_le_add
        (ih (fun j hj => dense j (Nat.lt_succ_of_lt hj))) (dense n (Nat.lt_succ_self _))
      _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

/-- The current layer can be arbitrarily sparse. Only the shorter lengths are used. -/
theorem dense_ordinal {A : Finset Str} {D : ℕ} {y : Str} (pos : 0 < D) (valid : y ∈ A)
    (dense : ∀ n < y.length, 2^n ≤ D * (A.filter (fun z => z.length = n)).card) :
    2^y.length ≤ D * (A.filter (fun z => rank z ≤ rank y)).card := by
  have sub : A.filter (fun z => z.length < y.length) ⊂ A.filter (fun z => rank z ≤ rank y) := by
    constructor
    · intro z hz
      obtain ⟨mem, short⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨mem, (rank_lt_of_shorter short).le⟩
    · intro rev
      have bad := rev (Finset.mem_filter.mpr ⟨valid, le_rfl⟩)
      exact (Nat.lt_irrefl _) (Finset.mem_filter.mp bad).2
  exact (count_shorter A pos dense).trans (Nat.mul_le_mul_left _ (Finset.card_lt_card sub))

theorem full_layer {A : Finset Str} {n : ℕ} (all : ∀ z : Str, z.length = n → z ∈ A) :
    2^n ≤ (A.filter (fun z => z.length = n)).card := by
  let V := Finset.univ.image (List.ofFn : (Fin n → Bool) → Str)
  have count : V.card = 2^n := by
    simp only [V, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← count]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_filter.mpr ⟨all _ List.length_ofFn, List.length_ofFn⟩

end PvsNP.GapHash

namespace PvsNP.RawCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many GapHash

theorem compact_universal {B : ℕ} (pos : 1 ≤ B) {y : Str} (size : y.length ≤ B) :
    y ∈ solutions compact B := by
  rw [solutions_iff, compact_verifies]
  exact ⟨size, halted_output pos (by rfl)⟩

end PvsNP.RawCost
end

/- AdviceCopy -/
section
set_option autoImplicit false

namespace PvsNP.WitnessCost
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Skip pairs in the first frame. Once the terminator is seen, copy every
remaining symbol and halt on the first blank. -/
def copyAdvice : Desc := ⟨0,0,[
  (⟨0,some 1,[]⟩,⟨.pos,[],none,some 1⟩),
  (⟨1,some 0,[]⟩,⟨.pos,[],none,some 0⟩),
  (⟨1,some 1,[]⟩,⟨.pos,[],none,some 0⟩),
  (⟨0,some 0,[]⟩,⟨.pos,[],none,some 2⟩),
  (⟨2,some 0,[]⟩,⟨.pos,[],some 0,some 2⟩),
  (⟨2,some 1,[]⟩,⟨.pos,[],some 1,some 2⟩)]⟩

private def place (q p : ℕ) (out : List ℕ) : SCfg × List ℕ :=
  (⟨some q,p+1,[]⟩,out)

private theorem read_cons (p a : ℕ) (x rest : List ℕ) (h : x.drop p = a :: rest) :
    inputSymbol x (p+1) = some a := by simp [inputSymbol,h]

private theorem next (p a : ℕ) (x rest : List ℕ) (h : x.drop p = a :: rest) :
    x.drop (p+1) = rest := by
  rw [← List.drop_drop,h,List.drop_succ_cons,List.drop_zero]

private theorem consume (p : ℕ) (x rest : List ℕ) (out : List ℕ)
    (q r : ℕ) (b : ℕ) (a : Option ℕ)
    (transition : copyAdvice.table.find? (fun e => e.1 = (⟨q,some b,[]⟩ : Key)) =
      some (⟨q,some b,[]⟩,⟨.pos,[],a,some r⟩))
    (h : x.drop p = b :: rest) :
    stepOut copyAdvice x (place q p out) = place r (p+1) (out ++ a.toList) := by
  simp only [stepOut,place,Universal.step,SCfg.key,read_cons p b x rest h,List.map_nil,transition]
  simp [Act.apply,moveInput,read_cons p b x rest h,applyTapes]

private theorem skip (x : List ℕ) (w : List Bool) (rest : List ℕ) (p : ℕ)
    (h : x.drop p = (frame w).map Bool.toNat ++ rest) :
    (stepOut copyAdvice x)^[2*w.length+1] (place 0 p []) =
      place 2 (p+(2*w.length+1)) [] ∧
    x.drop (p+(2*w.length+1)) = rest := by
  induction w generalizing p with
  | nil =>
    change x.drop p = 0 :: rest at h
    exact ⟨by simpa using consume p x _ [] 0 2 0 none (by rfl) h,next _ _ _ _ h⟩
  | cons b w ih =>
    rw [frame_cons] at h
    change x.drop p = 1 :: b.toNat :: ((frame w).map Bool.toNat ++ rest) at h
    have one := consume p x _ [] 0 1 1 none (by rfl) h
    have rem := next _ _ _ _ h
    have two := consume _ x _ [] 1 0 b.toNat none (by cases b <;> rfl) rem
    have tail := ih _ (next _ _ _ _ rem)
    rw [List.length_cons,show 2*(w.length+1)+1 = (2*w.length+1)+2 by omega,
      show p+(2*w.length+1+2) = p+1+1+(2*w.length+1) by omega]
    rw [Function.iterate_succ_apply,one]
    change (stepOut copyAdvice x)^[2*w.length+1+1] (place 1 (p+1) []) = _ ∧ _
    rw [Function.iterate_succ_apply,two]
    exact tail

private theorem emit (x : List ℕ) (a : List Bool) (p : ℕ) (out : List ℕ)
    (h : x.drop p = a.map Bool.toNat) :
    (stepOut copyAdvice x)^[a.length+1] (place 2 p out) =
      (⟨none,p+a.length+1,[]⟩,out ++ a.map Bool.toNat) := by
  induction a generalizing p out with
  | nil =>
    have eof : inputSymbol x (p+1) = none := by simp [inputSymbol,h]
    change stepOut copyAdvice x (place 2 p out) = (⟨none,p+1,[]⟩,out ++ [])
    simp only [stepOut,place,Universal.step,SCfg.key,eof]
    rfl
  | cons b a ih =>
    change x.drop p = b.toNat :: a.map Bool.toNat at h
    have line := consume p x _ out 2 2 b.toNat (some b.toNat) (by cases b <;> rfl) h
    rw [List.length_cons,Function.iterate_succ_apply,line,ih _ _ (next _ _ _ _ h)]
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem copy_advice (w a : List Bool) :
    simulate copyAdvice ((frame w ++ a).map Bool.toNat) (2*w.length+1+(a.length+1)) =
      (a.map Bool.toNat,true) := by
  let x := (frame w ++ a).map Bool.toNat
  obtain ⟨hs,rest⟩ := skip x w (a.map Bool.toNat) 0 (by simp [x])
  have h : (stepOut copyAdvice x)^[2*w.length+1+(a.length+1)] (init copyAdvice,[]) =
      (⟨none,0+(2*w.length+1)+a.length+1,[]⟩,a.map Bool.toNat) := by
    rw [Nat.add_comm,Function.iterate_add_apply]
    change (stepOut copyAdvice x)^[a.length+1]
      ((stepOut copyAdvice x)^[2*w.length+1] (place 0 0 [])) = _
    rw [hs,emit _ _ _ _ rest,List.nil_append]
  unfold simulate
  rw [h]
  rfl

set_option maxRecDepth 4096 in
theorem copy_size : (eDesc copyAdvice).length = 286 := by rfl

end PvsNP.WitnessCost
end

/- BlockCopy -/
section
/-! # Running the advice copier after a computation with work tapes

The copied transitions test only that each work head reads a blank.
They leave the tapes unchanged, so blank cells under the heads suffice
even if other cells contain data.
-/

set_option autoImplicit false

namespace PvsNP.Block
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal WitnessCost

private def attach (m : ℕ) (r : Key × Act) : Key × Act :=
  ({r.1 with work := List.replicate m none}, r.2)

def copyRows (m : ℕ) : List (Key × Act) :=
  copyAdvice.table.map (fun r => ({r.1 with work := List.replicate m none}, r.2))

private theorem copy_fields (e : Key × Act) (mem : e ∈ copyAdvice.table) :
    e.1.work = [] ∧ e.2.workTapes = [] ∧ ∀ q, e.2.state = some q → q ≤ 2 := by
  simp [copyAdvice] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem copy_lookup (m q : ℕ) (a : Option ℕ) :
    (copyRows m).find? (·.1 = (⟨q, a, List.replicate m none⟩ : Key)) =
      (copyAdvice.table.find? (·.1 = (⟨q, a, []⟩ : Key))).map (attach m) := by
  change (copyAdvice.table.map (attach m)).find? _ = _
  rw [List.find?_map]
  apply congrArg (Option.map (attach m))
  apply List.find?_congr
  rintro ⟨⟨s, b, w⟩, act⟩ mem
  have hw : w = [] := (copy_fields _ mem).1
  subst w
  apply decide_eq_decide.mpr
  simp [attach]

private def inCopy (c : SCfg) := c.workTapes = [] ∧ ∀ q, c.state = some q → q ≤ 2

private theorem copy_step (M : Desc) (m : ℕ)
    (ok : ∀ k : Key, k.state ≤ 2 → M.table.find? (·.1 = k) = (copyRows m).find? (·.1 = k))
    (ts : List Tape) (ht : ts.map Tape.read = List.replicate m none)
    (x : List ℕ) (c : SCfg) (hc : inCopy c) :
    Universal.step M x {c with workTapes := ts} =
      ({(Universal.step copyAdvice x c).1 with workTapes := ts}, (Universal.step copyAdvice x c).2) ∧
      inCopy (Universal.step copyAdvice x c).1 := by
  rcases c with ⟨s, p, w⟩
  obtain ⟨hw, lo⟩ := hc
  change w = [] at hw
  subst w
  cases s with
  | none => simp [Universal.step, inCopy]
  | some q =>
    have lookup := (ok ⟨q, inputSymbol x p, List.replicate m none⟩ (lo q rfl)).trans
      (copy_lookup m q (inputSymbol x p))
    simp only [Universal.step, SCfg.key, ht, List.map_nil, lookup]
    cases he : copyAdvice.table.find? (·.1 = (⟨q, inputSymbol x p, []⟩ : Key)) with
    | none => simp [inCopy]
    | some e =>
      obtain ⟨_, stay, small⟩ := copy_fields e (List.mem_of_find?_eq_some he)
      have fixed : applyTapes ts [] = ts := by cases ts <;> rfl
      simp only [Option.map_some, attach, Act.apply, stay, fixed, applyTapes]
      exact ⟨trivial, rfl, small⟩

private theorem copy_iterate (M : Desc) (m : ℕ)
    (ok : ∀ k : Key, k.state ≤ 2 → M.table.find? (·.1 = k) = (copyRows m).find? (·.1 = k))
    (ts : List Tape) (ht : ts.map Tape.read = List.replicate m none)
    (x o : List ℕ) (t : ℕ) :
    let c := (stepOut copyAdvice x)^[t] (init copyAdvice, [])
    (stepOut M x)^[t] (⟨some 0, 1, ts⟩, o) =
      ({c.1 with workTapes := ts}, o ++ c.2) ∧ inCopy c.1 := by
  induction t with
  | zero => simp [inCopy, init, copyAdvice]
  | succ t ih =>
    dsimp only at ih ⊢
    simp only [Function.iterate_succ_apply', ih.1]
    obtain ⟨next, good⟩ := copy_step M m ok ts ht x _ ih.2
    exact ⟨by simp only [stepOut, next, List.append_assoc], good⟩

/-- Beginning in state zero at the input start, the copier appends the
unframed advice to any previously emitted output and then halts. -/
theorem tail_copy (M : Desc) (m : ℕ)
    (ok : ∀ k : Key, k.state ≤ 2 → M.table.find? (·.1 = k) = (copyRows m).find? (·.1 = k))
    (w a : List Bool) (o : List ℕ) (ts : List Tape) (ht : ts.map Tape.read = List.replicate m none) :
    let c := (stepOut M ((frame w ++ a).map Bool.toNat))^[2*w.length+1+(a.length+1)]
      (⟨some 0,1,ts⟩,o)
    c.2 = o ++ a.map Bool.toNat ∧ c.1.state = none := by
  have run := copy_advice w a
  unfold simulate at run
  have output := congrArg Prod.fst run
  have halt := congrArg Prod.snd run
  dsimp only
  rw [(copy_iterate M m ok ts ht _ o _).1]
  exact ⟨congrArg (o ++ ·) output, Option.isNone_iff_eq_none.mp halt⟩

private theorem blank_cost (m : ℕ) :
    (encList eSym (List.replicate m none)).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, encList_cons, List.length_append, length_frame, ih]
    change 2*0+1+m = m+1
    omega

private theorem attach_cost (m : ℕ) (l : List (Key × Act)) :
    (encList (encPair eKey eAct) (l.map (attach m))).length ≤
      4*m*l.length + (encList (encPair eKey eAct) l).length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.length_cons, encList_cons, List.length_append, length_frame,
      length_encPair, eKey_apply, attach, blank_cost, Nat.mul_succ]
    omega

set_option maxRecDepth 4096 in
theorem copy_cost (m : ℕ) : (encList (encPair eKey eAct) (copyRows m)).length ≤ 512*(m+1) := by
  have size : (encList (encPair eKey eAct) copyAdvice.table).length = 284 := by rfl
  apply (attach_cost m copyAdvice.table).trans
  rw [size, show copyAdvice.table.length = 6 from rfl]
  omega

end PvsNP.Block
end

/- BlockCost -/
section
/-!
# Bounding the block printer's description

For binary work symbols, each key cell contributes at most five framed
bits and each action cell contributes at most seventeen. The description
bound includes the framing of the keys, rows, tape count and initial state.
-/

set_option autoImplicit false

namespace PvsNP.Block
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

def Cheap (m : ℕ) (r : Key × Act) : Prop :=
  r.1.state ≤ 10 ∧ (∀ v ∈ r.1.input, v ≤ 1) ∧ r.1.work.length ≤ 2*m ∧
    (∀ a ∈ r.1.work, ∀ v ∈ a, v ≤ 1) ∧ r.2.workTapes.length ≤ 2*m ∧
    (∀ a ∈ r.2.workTapes, ∀ s ∈ a.1, ∀ v ∈ s, v ≤ 1) ∧
    (∀ v ∈ r.2.output, v ≤ 1) ∧ (∀ v ∈ r.2.state, v ≤ 10)

private lemma sym_size {c : ℕ} (s : Option ℕ) (h : ∀ v ∈ s, v ≤ c) :
    (eSym s).length ≤ c + 1 := by
  cases s with
  | none => exact Nat.zero_le _
  | some a =>
    have le := h a rfl
    simp [eSym,encUnary_apply,le]

private lemma sign_size (s : SignType) : (encSign s).length ≤ 1 := by
  cases s <;> decide

private lemma tape_act_size (a : TapeAct) (h : ∀ s ∈ a.1, ∀ v ∈ s, v ≤ 1) :
    (eTA a).length ≤ 8 := by
  have write : (encOption eSym a.1).length ≤ 3 := by
    cases e : a.1 with
    | none => exact Nat.zero_le _
    | some s =>
      have le := sym_size s (h s e)
      rw [encOption_some,List.length_cons]
      exact Nat.succ_le_succ le
  have dir := sign_size a.2
  rw [eTA,length_encPair]
  omega

theorem cheap_row (m : ℕ) (r : Key × Act) (cost : Cheap m r) :
    (encPair eKey eAct r).length ≤ 73 + 88*m := by
  obtain ⟨state,input,klen,keys,alen,acts,out,next⟩ := cost
  have kin := sym_size r.1.input input
  have kw := length_encList_le eSym r.1.work (b := 2)
    (fun a ha => sym_size a (keys a ha))
  have aw := length_encList_le eTA r.2.workTapes (b := 8)
    (fun a ha => tape_act_size a (acts a ha))
  have output := sym_size r.2.output out
  have final := sym_size r.2.state next
  have dir := sign_size r.2.inputTape
  have key : (eKey r.1).length ≤ 26 + 10*m := by
    change (encPair encUnary (encPair eSym (encList eSym))
      (r.1.state,r.1.input,r.1.work)).length ≤ _
    simp only [length_encPair,encUnary_apply,List.length_replicate]
    omega
  have action : (eAct r.2).length ≤ 20 + 68*m := by
    change (encPair encSign (encPair (encList eTA) (encPair eSym eSym))
      (r.2.inputTape,r.2.workTapes,r.2.output,r.2.state)).length ≤ _
    simp only [length_encPair]
    omega
  rw [length_encPair]
  omega

theorem cheap_desc (m : ℕ) (l t : List (Key × Act)) (cost : ∀ r ∈ l, Cheap m r)
    (base : (encList (encPair eKey eAct) t).length ≤ 512*(2*m+1)) :
    (eDesc ⟨2*m,3,l ++ t⟩).length ≤ 2048*(m+1)*(l.length+1) := by
  have rows := length_encList_le (encPair eKey eAct) l (b := 73 + 88*m)
    (fun r hr => cheap_row m r (cost r hr))
  change (encPair encUnary (encPair encUnary (encList (encPair eKey eAct)))
    (2*m,3,l ++ t)).length ≤ _
  simp only [length_encPair,encUnary_apply,List.length_replicate,encList_append,List.length_append]
  nlinarith

end PvsNP.Block
end

/- BlockChunk -/
section
/-! A data word can be partitioned into fewer than 2^m blocks
of width m, with linear total cost for the full address table. -/

set_option autoImplicit false

namespace PvsNP.Block

private theorem partition_blocks (z : List Bool) (m k : ℕ) (fits : z.length ≤ m*k) :
    ∃ l : List (List Bool), l.flatten = z ∧ (∀ v ∈ l, v.length ≤ m) ∧ l.length ≤ k := by
  induction k generalizing z with
  | zero =>
    have nil : z = [] := List.length_eq_zero_iff.mp (by simpa using fits)
    exact ⟨[],by simp [nil]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at fits
    obtain ⟨l,correct,short,few⟩ := ih (z.drop m) (by rw [List.length_drop]; omega)
    refine ⟨z.take m :: l,by simp [correct],?_,by simpa using few⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · simp
    exact short _ mem

private theorem chunk_cost (n m : ℕ) (least : ∀ d < m, ¬n ≤ d*(2^d-1)) :
    (m+1)*2^m ≤ 16*(n+1) := by
  cases m with
  | zero => simp; omega
  | succ d =>
    cases d with
    | zero => norm_num; omega
    | succ d =>
      have lower := least (d+1) (Nat.lt_succ_self _)
      have base : 2 ≤ 2^(d+1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d+1 by omega)
      have key : 2^(d+1)-1+1 = 2^(d+1) := Nat.sub_add_cancel (by omega)
      rw [pow_succ _ (d+1),← key] at *
      nlinarith [Nat.mul_le_mul_left d (show 1 ≤ 2^(d+1)-1 by omega)]

theorem chunks (z : List Bool) :
    ∃ (m : ℕ) (l : List (List Bool)), l.flatten = z ∧ (∀ v ∈ l, v.length ≤ m) ∧
      l.length < 2^m ∧ (m+1)*2^m ≤ 16*(z.length+1) := by
  have ex : ∃ m : ℕ, z.length ≤ m*(2^m-1) := by
    have large : 2 ≤ 2^(z.length+1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ z.length+1 by omega)
    exact ⟨z.length+1,(Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  let m := Nat.find ex
  obtain ⟨l,correct,short,few⟩ := partition_blocks z m _ (Nat.find_spec ex)
  have pos : 0 < 2^m := by positivity
  change l.length ≤ 2^m-1 at few
  exact ⟨m,l,correct,short,by omega,chunk_cost _ _ (fun _ h => Nat.find_min ex h)⟩

theorem addresses (m : ℕ) :
    ∃ f : ℕ → List Bool, (∀ i, (f i).length = m) ∧
      ∀ i < 2^m, ∀ j < 2^m, f i = f j → i = j := by
  let e : Fin (2^m) ≃ (Fin m → Bool) := Fintype.equivOfCardEq (by
    simp)
  let g := fun i : ℕ => (⟨i % 2^m,Nat.mod_lt _ (by positivity)⟩ : Fin (2^m))
  refine ⟨fun i => List.ofFn (e (g i)),fun _ => List.length_ofFn,?_⟩
  intro i hi j hj eq
  have same := e.injective (List.ofFn_injective eq)
  simpa only [g,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val same

end PvsNP.Block
end

/- BlockModel -/
section
/-! # A fixed-width pointer and a reusable table of all short strings

The first bank of tapes holds the pointer. During emission we move its
heads right, so all chunks share the very same bit-emission rules.
The second bank holds the suffix currently being printed. -/
set_option autoImplicit false
namespace PvsNP.Block
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many
abbrev W := List Bool
abbrev Cell := Option ℕ
abbrev Bank := List Cell
abbrev Row := Key × Act

def blanks (n : ℕ) : Bank := List.replicate n none
def cells (n : ℕ) (v : W) : Bank :=
  v.map (fun b => some b.toNat) ++ blanks (n-v.length)
def writes (a : Bank) (dir : SignType) : List TapeAct := a.map (fun b => (some b,dir))
def moves (n : ℕ) (dir : SignType) : List TapeAct := List.replicate n (none,dir)

@[simp] theorem blanks_len (m : ℕ) : (blanks m).length = m := List.length_replicate
theorem cells_len {v : W} {m : ℕ} (h : v.length ≤ m) : (cells m v).length = m := by
  simp only [cells,List.length_append,List.length_map,blanks_len]; omega
@[simp] theorem cells_nil (m : ℕ) : cells m [] = blanks m := by simp [cells]

def fromCells (v : Bank) := (v.filterMap id).map (fun n => decide (n=1))

theorem recovered (m : ℕ) (v : W) : fromCells (cells m v) = v := by
  simp [fromCells,cells,blanks,List.filterMap_append,List.filterMap_map,
    Function.comp_def,List.map_map]

structure Data where
  m : ℕ
  h : Cell
  head : ∀ v ∈ h, v ≤ 1
  l : List W
  bounded : ∀ v ∈ l, v.length ≤ m
  fit : l.length < 2^m
  f : ℕ → W
  len : ∀ i, (f i).length = m
  unique : ∀ i < 2^m, ∀ j < 2^m, f i = f j → i=j

namespace Data
variable (d : Data)

def addr (i : ℕ) := cells d.m (d.f i)
def chunk (i : ℕ) := (d.l.drop (d.l.length-i)).headD []
@[simp] theorem addr_len (i : ℕ) : (d.addr i).length = d.m := cells_len (d.len i).le
theorem chunk_len (i : ℕ) : (d.chunk i).length ≤ d.m := by
  unfold chunk
  cases eq : d.l.drop (d.l.length-i) with
  | nil => exact Nat.zero_le _
  | cons v vs =>
    exact d.bounded v (List.mem_of_mem_drop (by rw [eq]; simp))

inductive Phase where
  | boot
  | fetch (i : ℕ)
  | emit (v : W)

noncomputable def phases : List Phase := .boot ::
  ((List.range (d.l.length+1)).map Phase.fetch ++ (candidates d.m).toList.map Phase.emit)

def prefRow : Phase → Row
  | .boot => (⟨3,d.h,blanks d.m ++ blanks d.m⟩,
      ⟨.zero,writes (d.addr d.l.length) .zero ++ writes (blanks d.m) .zero,none,some 4⟩)
  | .fetch 0 => (⟨4,d.h,d.addr 0 ++ blanks d.m⟩,
      ⟨.zero,writes (blanks d.m) .zero,none,some 0⟩)
  | .fetch (i+1) => (⟨4,d.h,d.addr (i+1) ++ blanks d.m⟩,
      ⟨.zero,writes (d.addr i) .pos ++ writes (cells d.m (d.chunk (i+1))) .zero,none,some 5⟩)
  | .emit [] => (⟨5,d.h,blanks d.m ++ blanks d.m⟩,⟨.zero,moves d.m .neg,none,some 4⟩)
  | .emit (b::v) => (⟨5,d.h,blanks d.m ++ cells d.m (b::v)⟩,
      ⟨.zero,moves d.m .zero ++ writes (cells d.m v) .zero,some b.toNat,some 5⟩)

noncomputable def rows := d.phases.map d.prefRow
noncomputable def machine (tailRows : List Row) : Desc := ⟨2*d.m,3,d.rows ++ tailRows⟩

theorem rows_bound : d.rows.length + 1 ≤ 5*2^d.m := by
  have card : (candidates d.m).card ≤ 2^(d.m+1) :=
    Finset.card_image_le.trans (Finset.card_range _).le
  have := d.fit
  simp only [rows,phases,List.length_map,List.length_cons,List.length_append,
    List.length_range,Finset.length_toList]
  rw [pow_succ] at card
  omega

theorem fetch_mem {i : ℕ} (hi : i ≤ d.l.length) : Phase.fetch i ∈ d.phases := by
  simp [phases,hi]
theorem emit_mem {v : W} (hv : v.length ≤ d.m) : Phase.emit v ∈ d.phases := by
  obtain ⟨j,eq,lt⟩ := Many.index v
  have mem : v ∈ candidates d.m := Finset.mem_image.mpr ⟨j,
    Finset.mem_range.mpr (lt.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ hv))),eq⟩
  simp [phases,mem]

theorem fetch_le {i : ℕ} (h : Phase.fetch i ∈ d.phases) : i ≤ d.l.length := by
  simpa [phases] using h
theorem emit_le {v : W} (h : Phase.emit v ∈ d.phases) : v.length ≤ d.m := by
  have mem : v ∈ candidates d.m := by simpa [phases] using h
  obtain ⟨j,jm,rfl⟩ := Finset.mem_image.mp mem
  have := Nat.size_le.mpr (Finset.mem_range.mp jm)
  rw [List.length_dropLast,Nat.size_eq_bits_len]; omega

theorem fetch_key (i : ℕ) : (d.prefRow (.fetch i)).1 = ⟨4,d.h,d.addr i ++ blanks d.m⟩ := by
  cases i <;> rfl
theorem emit_key (v : W) : (d.prefRow (.emit v)).1 = ⟨5,d.h,blanks d.m ++ cells d.m v⟩ := by
  cases v <;> simp [prefRow]
theorem boot_key : (d.prefRow .boot).1 = ⟨3,d.h,blanks d.m ++ blanks d.m⟩ := rfl

theorem unique_key {i j : Phase} (fi : i ∈ d.phases) (fj : j ∈ d.phases)
    (eq : (d.prefRow i).1 = (d.prefRow j).1) : i = j := by
  cases i <;> cases j <;> simp only [fetch_key,emit_key,boot_key,Key.mk.injEq,
    List.append_cancel_left_eq,List.append_cancel_right_eq] at eq <;> try first | rfl | omega
  · rename_i a b
    have same : d.addr a = d.addr b := by simpa using eq
    have same' := congrArg fromCells same
    simp only [addr,recovered] at same'
    rw [d.unique a ((d.fetch_le fi).trans_lt d.fit) b ((d.fetch_le fj).trans_lt d.fit) same']
  · rename_i a b
    have same : cells d.m a = cells d.m b := by simpa using eq
    have same' := congrArg fromCells same
    simp only [recovered] at same'
    rw [same']

theorem found (t : List Row) (p : Phase) (ok : p ∈ d.phases) :
    (d.machine t).table.find? (·.1 = (d.prefRow p).1) = some (d.prefRow p) := by
  have mem : d.prefRow p ∈ d.rows := List.mem_map.mpr ⟨p,ok,rfl⟩
  let test := fun e : Row => decide (e.1 = (d.prefRow p).1)
  have ex : (d.rows.find? test).isSome := List.find?_isSome.mpr ⟨_,mem,decide_eq_true rfl⟩
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ex
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
  have check := List.find?_some hr
  have eq := d.unique_key hj ok (of_decide_eq_true check)
  subst j
  change (d.rows ++ t).find? test = _
  rw [List.find?_append,hr]
  rfl

theorem low (t : List Row) (k : Key) (lo : k.state ≤ 2) :
    (d.machine t).table.find? (·.1 = k) = t.find? (·.1 = k) := by
  have nil : d.rows.find? (·.1 = k) = none := by
    apply List.find?_eq_none.mpr
    intro r hr he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    have eq := congrArg Key.state (of_decide_eq_true he)
    cases p <;> simp only [fetch_key,emit_key,boot_key] at eq <;> omega
  rw [machine,List.find?_append,nil]
  rfl

end Data
end PvsNP.Block
end

/- BlockSize -/
section
/-! The two banks of the block printer use only binary cells. -/
set_option autoImplicit false
namespace PvsNP.Block
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private def Binary (a : Bank) : Prop := ∀ s ∈ a, ∀ v ∈ s, v ≤ 1
private def Safe (a : List TapeAct) : Prop := ∀ t ∈ a, ∀ s ∈ t.1, ∀ v ∈ s, v ≤ 1

@[simp] private lemma binary_append (a b : Bank) : Binary (a ++ b) ↔ Binary a ∧ Binary b := by
  simp only [Binary,List.forall_mem_append]
@[simp] private lemma safe_append (a b : List TapeAct) : Safe (a ++ b) ↔ Safe a ∧ Safe b := by
  simp only [Safe,List.forall_mem_append]
@[simp] private lemma binary_blanks (n : ℕ) : Binary (blanks n) := by
  intro s hs v hv
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
  contradiction
@[simp] private lemma binary_cells (n : ℕ) (a : W) : Binary (cells n a) := by
  rw [cells,binary_append]
  refine ⟨?_,binary_blanks _⟩
  intro s hs v hv
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
  have eq : b.toNat = v := Option.some.inj hv
  rw [← eq]
  cases b <;> decide
@[simp] private lemma binary_addr (d : Data) (i : ℕ) : Binary (d.addr i) := binary_cells _ _
@[simp] private lemma safe_writes (a : Bank) (d : SignType) (ok : Binary a) :
    Safe (writes a d) := by
  intro t ht s hs v hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  have eq : b = s := Option.some.inj hs
  exact ok s (eq ▸ hb) v hv
@[simp] private lemma safe_moves (n : ℕ) (d : SignType) : Safe (moves n d) := by
  intro t ht s hs
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
  contradiction
@[simp] private lemma action_size (a : Bank) (d : SignType) :
    (writes a d).length = a.length := List.length_map _
@[simp] private lemma direction_size (m : ℕ) (d : SignType) :
    (moves m d).length = m := List.length_replicate

private lemma row_ok (d : Data) (q : ℕ) (a : Bank) (t : List TapeAct) (o : Cell) (s : ℕ)
    (h1 : q ≤ 10) (h2 : a.length ≤ 2*d.m) (h3 : Binary a) (h4 : t.length ≤ 2*d.m)
    (h5 : Safe t) (h6 : ∀ v ∈ o, v ≤ 1) (h7 : s ≤ 10) :
    Cheap d.m (⟨q,d.h,a⟩,⟨.zero,t,o,some s⟩) :=
  ⟨h1,d.head,h2,h3,h4,h5,h6,by simpa using h7⟩

private lemma pref_cheap (d : Data) (p : Data.Phase) (hp : p ∈ d.phases) :
    Cheap d.m (d.prefRow p) := by
  match p with
  | .boot | .fetch 0 | .emit [] =>
    rw [Data.prefRow]
    apply row_ok <;> simp <;> omega
  | .fetch (i+1) =>
    rw [Data.prefRow]
    apply row_ok <;> simp [cells_len (d.chunk_len (i+1))] <;> omega
  | .emit (b::v) =>
    have hv := d.emit_le hp
    have ht : v.length ≤ d.m := (Nat.le_succ _).trans hv
    rw [Data.prefRow]
    apply row_ok <;> simp [cells_len hv,cells_len ht] <;> first | omega | cases b <;> decide

theorem Data.size (d : Data) (t : List Row)
    (base : (encList (encPair eKey eAct) t).length ≤ 512*(2*d.m+1)) :
    (eDesc (d.machine t)).length ≤ 2048*(d.m+1)*(5*2^d.m) := by
  have all (r : Row) (h : r ∈ d.rows) : Cheap d.m r := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact pref_cheap d p hp
  exact (cheap_desc d.m d.rows t all base).trans (Nat.mul_le_mul_left _ d.rows_bound)

end PvsNP.Block
end

/- BlockTapes -/
section
set_option autoImplicit false
namespace PvsNP.Block
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

def home (u : Bank) : List Tape := u.map (fun a => ⟨0,[],[a]⟩)
def hidden (u : Bank) : List Tape := u.map (fun a => ⟨1,[a],[]⟩)
def newBank (n : ℕ) : List Tape := List.replicate n ⟨0,[],[]⟩

@[simp] theorem read_home (u : Bank) : (home u).map Tape.read = u := by
  induction u with
  | nil => rfl
  | cons a s ih => exact congrArg (a :: ·) ih
@[simp] theorem read_hidden (u : Bank) : (hidden u).map Tape.read = blanks u.length := by
  induction u with
  | nil => rfl
  | cons a s ih =>
    rw [List.length_cons,blanks,List.replicate_succ]
    exact congrArg (none :: ·) ih

@[simp] theorem writes_length (v : Bank) (dir : SignType) : (writes v dir).length = v.length :=
  by simp [writes]
@[simp] theorem moves_length (n : ℕ) (dir : SignType) : (moves n dir).length = n :=
  List.length_replicate

theorem both {p : List Tape} {a : List TapeAct} (r : List Tape) (s : List TapeAct)
    (h : p.length = a.length) :
    applyTapes (p ++ r) (a ++ s) = applyTapes p a ++ applyTapes r s := by
  induction p generalizing a with
  | nil => cases a <;> first | rfl | simp at h
  | cons b p ih =>
    cases a with
    | nil => simp at h
    | cons c a => simp only [List.cons_append,applyTapes,ih (Nat.succ.inj h)]

theorem first_write (u : Bank) (m : ℕ) (e : u.length = m) :
    applyTapes (newBank m) (writes u .zero) = home u := by
  subst m
  induction u with
  | nil => rfl
  | cons b s ih =>
    simp only [newBank,List.length_cons,List.replicate_succ,writes,List.map_cons,applyTapes,
      home] at *
    exact congrArg ((⟨0,[],[b]⟩ : Tape) :: ·) ih

theorem replace (u v : Bank) (h : u.length = v.length) :
    applyTapes (home u) (writes v .zero) = home v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | simp at h
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v => exact congrArg ((⟨0,[],[c]⟩ : Tape) :: ·) (ih v (Nat.succ.inj h))

theorem save (u v : Bank) (h : u.length = v.length) :
    applyTapes (home u) (writes v .pos) = hidden v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | simp at h
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v => exact congrArg ((⟨1,[c],[]⟩ : Tape) :: ·) (ih v (Nat.succ.inj h))

theorem return_home (u : Bank) (m : ℕ) (e : u.length = m) :
    applyTapes (hidden u) (moves m .neg) = home u := by
  subst m
  induction u with
  | nil => rfl
  | cons b s ih =>
    simp only [moves,List.length_cons,List.replicate_succ,hidden,List.map_cons,applyTapes,
      home] at *
    exact congrArg ((⟨0,[],[b]⟩ : Tape) :: ·) ih

theorem keep (u : Bank) (m : ℕ) (e : u.length = m) :
    applyTapes (hidden u) (moves m .zero) = hidden u := by
  subst m
  induction u with
  | nil => rfl
  | cons b s ih =>
    simp only [moves,List.length_cons,List.replicate_succ,hidden,List.map_cons,applyTapes] at *
    exact congrArg ((⟨1,[b],[]⟩ : Tape) :: ·) ih

@[simp] theorem no_action (ts : List Tape) : applyTapes ts [] = ts := by cases ts <;> rfl
theorem left_only {p : List Tape} {a : List TapeAct} (r : List Tape)
    (h : p.length = a.length) : applyTapes (p ++ r) a = applyTapes p a ++ r := by
  simpa using both r [] h

end PvsNP.Block
end

/- BlockRun -/
section
set_option autoImplicit false
namespace PvsNP.Block.Data
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

def cfg (q : ℕ) (p : List Tape) : SCfg := ⟨some q,1,p⟩
variable (d : Data)
def ready (i : ℕ) := cfg 4 (home (d.addr i) ++ home (blanks d.m))
def writing (i : ℕ) (v : W) := cfg 5 (hidden (d.addr i) ++ home (cells d.m v))
def done := cfg 0 (home (blanks d.m) ++ home (blanks d.m))

variable (t : List Row) (x : List ℕ) (h : x.head? = d.h)
include h

theorem one (p : Phase) (ok : p ∈ d.phases) (q : ℕ) (ts : List Tape) (o : List ℕ)
    (ke : (d.prefRow p).1 = ⟨q,d.h,ts.map Tape.read⟩) :
    stepOut (d.machine t) x (cfg q ts,o) =
      ((d.prefRow p).2.apply x (cfg q ts),o ++ (d.prefRow p).2.output.toList) := by
  have matchRow := d.found t p ok
  rw [ke] at matchRow
  simp only [stepOut,cfg,Universal.step,SCfg.key,show inputSymbol x 1 = d.h from h,matchRow]

theorem boot_run :
    stepOut (d.machine t) x (init (d.machine t),[]) = (d.ready d.l.length,[]) := by
  have init_eq : init (d.machine t) = cfg 3 (newBank d.m ++ newBank d.m) := by
    simp only [init,machine,cfg,newBank,two_mul,List.replicate_add]
  have read_new : (newBank d.m).map Tape.read = blanks d.m := by
    simp [newBank,blanks,List.map_replicate,Tape.read]
  rw [init_eq,d.one t x h .boot (by simp [phases]) _ _ _
    (by rw [boot_key,List.map_append,read_new])]
  simp only [prefRow,Act.apply,cfg,moveInput,ready]
  rw [both _ _ (by simp [newBank]), first_write _ _ (d.addr_len _),
    first_write _ _ (blanks_len _)]
  rfl

theorem fetch_run (i : ℕ) (o : List ℕ) (hi : i+1 ≤ d.l.length) :
    stepOut (d.machine t) x (d.ready (i+1),o) = (d.writing i (d.chunk (i+1)),o) := by
  rw [ready,d.one t x h (.fetch (i+1)) (d.fetch_mem hi) _ _ _
    (by rw [fetch_key,List.map_append,read_home,read_home])]
  simp only [prefRow,Act.apply,cfg,moveInput,writing]
  rw [both _ _ (by simp [home]),save _ _ (by simp),
    replace _ _ (by rw [blanks_len,cells_len (d.chunk_len _)])]
  simp

theorem finish_run (o : List ℕ) :
    stepOut (d.machine t) x (d.ready 0,o) = (d.done,o) := by
  rw [ready,d.one t x h (.fetch 0) (d.fetch_mem (Nat.zero_le _)) _ _ _
    (by rw [fetch_key,List.map_append,read_home,read_home])]
  simp only [prefRow,Act.apply,cfg,moveInput,done]
  rw [left_only _ (by simp [home]),replace _ _ (by simp)]
  simp

theorem restore_run (i : ℕ) (o : List ℕ) :
    stepOut (d.machine t) x (d.writing i [],o) = (d.ready i,o) := by
  rw [writing,d.one t x h (.emit []) (d.emit_mem (Nat.zero_le _)) _ _ _
    (by rw [emit_key,List.map_append,read_hidden,read_home,addr_len])]
  simp only [prefRow,Act.apply,cfg,moveInput,ready]
  rw [left_only _ (by simp [hidden]),return_home _ _ (by simp)]
  simp

theorem emit_run (i : ℕ) (o : List ℕ) (v : W) (hv : v.length ≤ d.m) :
    (stepOut (d.machine t) x)^[v.length+1] (d.writing i v,o) =
      (d.ready i,o ++ v.map Bool.toNat) := by
  induction v generalizing o with
  | nil => simpa using d.restore_run t x h i o
  | cons b v ih =>
    have hv' : v.length ≤ d.m := by simp at hv; omega
    have first : stepOut (d.machine t) x (d.writing i (b::v),o) =
        (d.writing i v,o ++ [b.toNat]) := by
      rw [writing,d.one t x h (.emit (b::v)) (d.emit_mem hv) _ _ _
        (by rw [emit_key,List.map_append,read_hidden,read_home,addr_len])]
      simp only [prefRow,Act.apply,cfg,moveInput,writing]
      rw [both _ _ (by simp [hidden]),keep _ _ (by simp),
        replace _ _ (by rw [cells_len hv,cells_len hv'])]
      rfl
    rw [List.length_cons,Function.iterate_succ_apply,first,ih _ hv']
    simp

theorem sequence (u l : List W) (eq : d.l = u ++ l) (o : List ℕ) :
    (stepOut (d.machine t) x)^[l.flatten.length + 2*l.length + 1]
      (d.ready l.length,o) = (d.done,o ++ l.flatten.map Bool.toNat) := by
  induction l generalizing u o with
  | nil => simpa using d.finish_run t x h o
  | cons v l ih =>
    have len : (v::l).length ≤ d.l.length := by rw [eq,List.length_append]; omega
    have cur : d.chunk (l.length+1) = v := by
      rw [chunk,eq,List.length_append,List.length_cons,Nat.add_sub_cancel,List.drop_left]
      rfl
    have fit := d.chunk_len (l.length+1)
    rw [cur] at fit
    rw [List.flatten_cons,List.length_append,List.length_cons,
      show v.length+l.flatten.length+2*(l.length+1)+1 =
        l.flatten.length+2*l.length+1+(v.length+1)+1 by omega,
      Function.iterate_succ_apply,d.fetch_run t x h _ _ len,cur,Function.iterate_add_apply,
      d.emit_run t x h _ _ _ fit, ih (u ++ [v]) (by simpa using eq)]
    simp

theorem program :
    (stepOut (d.machine t) x)^[d.l.flatten.length+2*d.l.length+2]
      (init (d.machine t),[]) = (d.done,d.l.flatten.map Bool.toNat) := by
  rw [show d.l.flatten.length+2*d.l.length+2 = d.l.flatten.length+2*d.l.length+1+1 by omega,
    Function.iterate_succ_apply,d.boot_run t x h,d.sequence t x h [] d.l (by simp),List.nil_append]

end PvsNP.Block.Data
end

/- BlockPrint -/
section
/-! The interpreter itself provides arbitrary linear-size data storage.
Both the code size and the running time bounds include all overhead. -/
set_option autoImplicit false
namespace PvsNP.Block
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many

theorem linear_print (w z a : List Bool) :
    ∃ (M : Desc) (t : ℕ), (eDesc M).length ≤ 200000*(z.length+1) ∧
      t ≤ 100*(w.length+z.length+a.length+2) ∧
      simulate M ((frame w ++ a).map Bool.toNat) t = ((z++a).map Bool.toNat,true) := by
  obtain ⟨m,l,eq,short,few,small⟩ := chunks z
  obtain ⟨f,len,inj⟩ := addresses m
  let x := (frame w ++ a).map Bool.toNat
  have hd : ∀ v ∈ x.head?, v ≤ 1 := by
    cases w with
    | nil => exact fun v h => (show 0 = v from Option.some.inj h) ▸ (by decide : 0 ≤ 1)
    | cons b w => exact fun v h => (show 1 = v from Option.some.inj h) ▸ (by decide : 1 ≤ 1)
  let d : Data := ⟨m,x.head?,hd,l,short,few,f,len,inj⟩
  let t := copyRows (2*m)
  let M := d.machine t
  refine ⟨M,2*w.length+1+(a.length+1)+(d.l.flatten.length+2*d.l.length+2),?_,?_,?_⟩
  · have sz : (eDesc M).length ≤ 2048*(m+1)*(5*2^m) := d.size t (copy_cost _)
    exact sz.trans (by nlinarith)
  · have hl : l.length < 16*(z.length+1) :=
      few.trans_le ((Nat.le_mul_of_pos_left _ (by omega : 0 < m+1)).trans small)
    change 2*w.length+1+(a.length+1)+(l.flatten.length+2*l.length+2) ≤ _
    rw [eq]; omega
  · have finished := tail_copy M (2*m) (d.low t) w a (d.l.flatten.map Bool.toNat)
      (home (blanks m) ++ home (blanks m)) (by
        rw [List.map_append,read_home,blanks,two_mul,List.replicate_add])
    dsimp only at finished
    unfold simulate
    rw [Function.iterate_add_apply]
    have main := d.program t ((frame w ++ a).map Bool.toNat) rfl
    unfold M
    rw [main]
    apply Prod.ext
    · exact finished.1.trans (by rw [show d.l.flatten = z from eq,List.map_append])
    · exact Option.isNone_iff_eq_none.mpr finished.2

end PvsNP.Block
end

/- BlockPower -/
section
/-!
# A superlinear ordinal range for the compact verifier

A printer with linear description length can store a small fixed fraction
of the output bits. The remaining bits fit into a single advice index, even
for ordinals slightly larger than the simulation cutoff.
-/

set_option autoImplicit false

namespace PvsNP
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Many

namespace GapHash

/-- Compare exponents before instantiating N, to keep the numerical bound small. -/
private theorem length_from_power {N M L D s T : ℕ} (hm : M ≠ 0) (density : 2^L ≤ D*s)
    (early : s^N ≤ T^M) :
    L*N < D.size*N + (T.log2+1)*M := by
  have cap : D ≤ 2^D.size := (Nat.size_le.mp le_rfl).le
  have rise : T^M < (2^(T.log2+1))^M :=
    Nat.pow_lt_pow_left Nat.lt_log2_self hm
  have strict : (2:ℕ)^(L*N) < 2^(D.size*N + (T.log2+1)*M) := by
    rw [pow_add, pow_mul, pow_mul, pow_mul]
    calc
      _ ≤ (2^D.size * s)^N :=
        Nat.pow_le_pow_left (density.trans (Nat.mul_le_mul_right _ cap)) _
      _ = (2^D.size)^N * s^N := mul_pow _ _ _
      _ < _ := Nat.mul_lt_mul_of_pos_left (early.trans_lt rise) (by positivity)
  exact lt_of_not_ge fun ge => strict.not_ge (Nat.pow_le_pow_right (by decide) ge)

private theorem enough_bits {L D s T : ℕ} (density : 2^L ≤ D*s)
    (early : s^1000000 ≤ T^1000001) (large : 1000000*(D.size+5) ≤ T.log2) :
    200000*(L+1-T.log2+1)+1 ≤ T.log2 := by
  have h : L*1000000 < D.size*1000000 + (T.log2+1)*1000001 :=
    length_from_power (N := 1000000) (M := 1000001) (by decide) density early
  omega

end GapHash

section

variable (print : ∀ w z a : List Bool, ∃ (M : Desc) (t : ℕ),
    (eDesc M).length ≤ 200000*(z.length+1) ∧ t ≤ 100*(w.length+z.length+a.length+2) ∧
    simulate M ((frame w ++ a).map Bool.toNat) t = ((z++a).map Bool.toNat,true))
include print

namespace GapHash

/-- A direct sampling criterion for a word of length at most the input length.
Here s may be any count controlling the density, including an ordinal. -/
theorem power_hit (D : ℕ) :
    ∃ K : ℕ, ∀ (w y : Str) (T s : ℕ), (w.length+2)^K ≤ T → y.length ≤ w.length →
      2^y.length ≤ D*s → s^1000000 ≤ T^1000001 → y ∈ sample w T := by
  let K := 1000000*(D.size+5)
  refine ⟨K, fun w y T s big fits density early => ?_⟩
  have high : 9 ≤ K := by unfold K; omega
  have pos : T ≠ 0 := (lt_of_lt_of_le (by positivity) big).ne'
  have large : K ≤ T.log2 :=
    (Nat.le_log2 pos).mpr ((Nat.pow_le_pow_left (by omega) K).trans big)
  let r := y.length+1-T.log2
  let z := y.take r
  let a := y.drop r
  have join : z ++ a = y := List.take_append_drop _ _
  have len : z.length + a.length = y.length := by rw [← List.length_append, join]
  have head : z.length ≤ r := by simp [z]
  have tail : a.length+1 ≤ T.log2 := by
    simp only [a, r, List.length_drop]
    omega
  obtain ⟨M, t, size, steps, out⟩ := print w z a
  have desc : 2^((eDesc M).length+1) ≤ T := by
    apply (Nat.le_log2 pos).mp
    have enough : 200000*(r+1)+1 ≤ T.log2 := enough_bits density early large
    omega
  have time : t ≤ T := by
    calc
      _ ≤ 200*(w.length+2) := by omega
      _ ≤ (w.length+2)^8 * (w.length+2) := Nat.mul_le_mul_right _
        ((by decide : 200 ≤ 2^8).trans (Nat.pow_le_pow_left (by omega) 8))
      _ = (w.length+2)^9 := (pow_succ _ _).symm
      _ ≤ T := (Nat.pow_le_pow_right (by omega) high).trans big
  rw [join] at out
  exact sample_intro time desc ((Nat.le_log2 pos).mp tail) out

/-- One shorter layer suffices if the gap in lengths is bounded. No
assumptions on the other layers or on the order within a layer are needed. -/
theorem layer_power_hit (D gap : ℕ) :
    ∃ K : ℕ, ∀ (x : Str) (B T : ℕ), ((input x B).length+2)^K ≤ T →
      ∀ y ∈ solutions x B,
        (∃ n < y.length, y.length ≤ n+gap ∧
          2^n ≤ D * ((solutions x B).filter (fun z => z.length = n)).card) →
        ((solutions x B).filter (fun z => rank z ≤ rank y)).card^1000000 ≤ T^1000001 →
        y ∈ sample (input x B) T := by
  obtain ⟨K, hit⟩ := power_hit print (2^gap * D)
  refine ⟨K, fun x B T big y valid dense early => hit _ _ _ _ big (fits valid) ?_ early⟩
  obtain ⟨n, short, close, low⟩ := dense
  have sub : (solutions x B).filter (fun z => z.length = n) ⊆
      (solutions x B).filter (fun z => rank z ≤ rank y) := by
    intro z hz
    obtain ⟨good, len⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨good, (rank_lt_of_shorter (len.trans_lt short)).le⟩
  calc
    _ ≤ 2^(gap+n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^gap * 2^n := pow_add _ _ _
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (low.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))

/-- A uniform positive density at every shorter length gives a single
polynomial threshold for the whole initial segment. -/
theorem dense_power_hit (D : ℕ) (pos : 0 < D) :
    ∃ K : ℕ, ∀ (x : Str) (B T : ℕ), ((input x B).length+2)^K ≤ T →
      ∀ y ∈ solutions x B,
        (∀ n < y.length, 2^n ≤ D * ((solutions x B).filter (fun z => z.length = n)).card) →
        ((solutions x B).filter (fun z => rank z ≤ rank y)).card^1000000 ≤ T^1000001 →
        y ∈ sample (input x B) T := by
  obtain ⟨K, hit⟩ := power_hit print D
  exact ⟨K, fun x B T big y valid dense early =>
    hit _ _ _ _ big (fits valid) (dense_ordinal pos valid dense) early⟩

end GapHash

namespace RawCost
open GapHash

/-- For this verifier no missing answer of ordinal at most T raised to
the power 1.000001 can persist beyond a fixed polynomial threshold. -/
theorem compact_power :
    ∃ K : ℕ, ∀ (B T : ℕ), ((input compact B).length+2)^K ≤ T →
      ∀ y ∈ solutions compact B,
        ((solutions compact B).filter (fun z => rank z ≤ rank y)).card^1000000 ≤ T^1000001 →
        y ∈ sample (input compact B) T := by
  obtain ⟨K, hit⟩ := dense_power_hit print 1 one_pos
  refine ⟨K, fun B T big y valid early => hit compact B T big y valid ?_ early⟩
  have len : y.length ≤ B := (Finset.mem_filter.mp valid).2.1
  intro n hn
  rw [one_mul]
  exact full_layer fun z hz => compact_universal (by omega) (by omega)

end RawCost
end

end PvsNP
end

open PvsNP PvsNP.RawCost
theorem solution :
    ∃ x : List Bool,
      let n := fun B : ℕ => (frame x ++ List.replicate B true).length+2
      let hole := fun B T a b : ℕ =>
        let w := frame x ++ List.replicate B true
        let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
          ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
        let outputs := (((Finset.range T ×ˢ Finset.range T).filter
          (fun p => (run p).2 = true)).image
            (fun p => (run p).1.map (fun a => decide (a = 1))))
        let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
          (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
            ((frame x ++ y).map Bool.toNat) B = ([1],true))
        let key := fun z : List Bool => z.foldr (fun v m => v.toNat + 2*m) (1:ℕ)
        ∃ y ∈ answers, y ∉ outputs ∧
          (answers.filter (fun z => key z ≤ key y)).card^a ≤ T^b
      x.length = 72 ∧
      (∀ q k : ℕ, 0 < q → ∃ B T : ℕ, (n B)^k < T ∧ hole B T (4*q) (5*q+1)) ∧
      (∃ K : ℕ, ∀ B T : ℕ, (n B)^K ≤ T → ¬ hole B T 1000000 1000001) := by
  obtain ⟨K, hit⟩ := compact_power Block.linear_print
  refine ⟨compact,compact_size.1,fun q k hq => RankCount.near_rank q k hq,K,?_⟩
  rintro B T big ⟨y,valid,missing,early⟩
  exact missing (hit B T big y valid early)
