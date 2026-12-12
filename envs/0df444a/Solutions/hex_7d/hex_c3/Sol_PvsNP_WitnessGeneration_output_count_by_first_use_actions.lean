-- Prove2me | solution 1 for PvsNP.WitnessGeneration.output_count_by_first_use_actions
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T08:20:08.741536+00:00
-- url     : https://prove2.me/submissions/747c1248-83c3-4fa9-870f-d0ddc4abe0f4

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

/-!
# Counting first-use action traces

The sequence of new transition keys need not be encoded. It is determined
by the input and the actions taken so far. This is a pointwise count,
so the replay trace may be different for each input.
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

end PvsNP.Many

namespace PvsNP.GapHash
open Many
def input (x : Str) (B : ℕ) : Str := frame x ++ List.replicate B true
def rank (y : Str) := y.foldr (fun v m => v.toNat + 2*m) (1:ℕ)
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

theorem symbol (s : Bits) :
    symDecoder.decode (List.replicate s.length false) = symDecoder.decode s := by
  cases s with
  | nil => rfl
  | cons b w =>
    change some (List.replicate w.length false).length = some w.length
    simp

theorem split_le (s : Bits) : 2*(unframe s).length + (dropFrame s).length ≤ s.length := by
  by_cases h : dropFrame s = []
  · simpa [h] using front s
  have := RawCost.split s h
  omega

end PvsNP.RankCount
end

/- RankTrim -/
section
set_option autoImplicit false
namespace PvsNP.RankCount
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal RawCost Many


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

end PvsNP.RankCount
end

/- HalfAct -/
section
/-!
# A tape-action code for a trace with a fixed number of work tapes

For a reachable row only the first m work actions matter. Each work
slot also accounts for at least one bit of the corresponding raw key.
Charging that bit here allows a two-bit token 10 for each unit of
the write field and the terminators 0, 110, 111 for the three moves.
The last raw outer frame may lack its terminator.
-/
set_option autoImplicit false
namespace PvsNP.Fib
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal RawCost

namespace Half

private def writeField : ℕ → Option (Option ℕ)
  | 0 => none
  | 1 => some none
  | n+2 => some (some n)

private theorem write_field (v : Bits) :
    writeField v.length = (Decoder.option symDecoder).decode v := by
  rcases v with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> rfl

private def readActs : ℕ → Bits → List TapeAct
  | n, false :: r => (writeField n,.zero) :: readActs 0 r
  | n, true :: false :: r => readActs (n+1) r
  | n, true :: true :: false :: r => (writeField n,.pos) :: readActs 0 r
  | n, true :: true :: true :: r => (writeField n,.neg) :: readActs 0 r
  | _, _ => []

private def units : ℕ → Bits → Bits
  | 0, r => r
  | n+1, r => true :: false :: units n r

private def stop : SignType → Bits → Bits
  | .zero, r => false :: r
  | .pos, r => true :: true :: false :: r
  | .neg, r => true :: true :: true :: r

private def pushAct (v r : Bits) : Bits :=
  units (unframe v).length (stop (signDecoder.decode (dropFrame v)) r)

private def packActs : List Bits → Bits
  | [] => []
  | v :: vs => pushAct v (packActs vs)

private theorem units_read (n a : ℕ) (r : Bits) :
    readActs a (units n r) = readActs (a+n) r := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [units,readActs,ih,show a+1+n = a+(n+1) by omega]

private theorem stop_read (n : ℕ) (d : SignType) (r : Bits) :
    readActs n (stop d r) = (writeField n,d) :: readActs 0 r := by
  cases d <;> rfl

private theorem push_read (v r : Bits) :
    readActs 0 (pushAct v r) = tapeActDecoder.decode v :: readActs 0 r := by
  rw [pushAct,units_read,Nat.zero_add,stop_read,write_field]
  rfl

private theorem pack_read (l : List Bits) :
    readActs 0 (packActs l) = l.map tapeActDecoder.decode := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [packActs,push_read,ih,List.map_cons]

private theorem units_len (n : ℕ) (r : Bits) : (units n r).length = 2*n+r.length := by
  induction n with
  | zero => simp [units]
  | succ n ih =>
    rw [units]
    simp only [List.length_cons,ih]
    omega

private theorem push_len (v r : Bits) :
    (pushAct v r).length ≤ v.length + 1 + r.length := by
  rw [pushAct,units_len]
  by_cases gone : dropFrame v = []
  · have len := front v
    rw [gone,show signDecoder.decode [] = .zero by rfl,stop,List.length_cons]
    omega
  have raw := RawCost.split v gone
  have pos := List.length_pos_of_ne_nil gone
  cases signDecoder.decode (dropFrame v) <;> simp only [stop,List.length_cons] <;> omega

private theorem packed_len (w : Bits) (m : ℕ) :
    2*(packActs ((frames w).take m)).length ≤ w.length + m + 1 := by
  induction m generalizing w with
  | zero => simp [packActs]
  | succ m ih =>
    by_cases empty : w = []
    · simp [empty,packActs]
    rw [frames_of_ne_nil empty,List.take_succ_cons,packActs]
    apply (Nat.mul_le_mul_left 2 (push_len _ _)).trans
    by_cases last : dropFrame w = []
    · rw [last,frames_nil,List.take_nil,packActs,List.length_nil]
      have raw := front w
      omega
    have tail := ih (dropFrame w)
    have raw := RawCost.split w last
    omega
end Half

theorem half_codec : ∃ (enc : Bits → ℕ → Bits) (dec : Bits → List TapeAct),
    ∀ (w : Bits) (m : ℕ), dec (enc w m) = ((frames w).map tapeActDecoder.decode).take m ∧
      2*(enc w m).length ≤ w.length + m + 1 := by
  refine ⟨fun w m => Half.packActs ((frames w).take m),Half.readActs 0,fun w m =>
    ⟨?_,Half.packed_len w m⟩⟩
  rw [Half.pack_read,List.map_take]

private theorem frame_count (w : Bits) : (frames w).length ≤ w.length := by
  by_cases empty : w = []
  · simp [empty]
  rw [frames_of_ne_nil empty,List.length_cons]
  exact Nat.succ_le_of_lt ((frame_count (dropFrame w)).trans_lt (length_dropFrame_lt empty))
termination_by w.length
decreasing_by exact length_dropFrame_lt empty

/-- Every decoded work-tape slot of a key accounts for at least one raw bit. -/
theorem key_tapes (w : Bits) : (keyDecoder.decode w).work.length ≤ w.length := by
  change ((frames (dropFrame (dropFrame w))).map symDecoder.decode).length ≤ w.length
  rw [List.length_map]
  exact (frame_count _).trans ((length_dropFrame_le _).trans (length_dropFrame_le _))

end PvsNP.Fib
end

/- HalfReplay -/
section
/-! First-use replay. The sequence of keys is determined by the
input and the actions already read. Only the first use of a key
consumes an action. Excess work-tape instructions have no effect. -/

set_option autoImplicit false

namespace PvsNP.Fib
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal RawCost RankCount

def clipped (m : ℕ) (a : Act) := {a with workTapes := a.workTapes.take m}

private theorem tapes_take (ts : List Tape) (actions : List (Option (Option ℕ) × SignType)) :
    (applyTapes ts actions).length = ts.length ∧
      applyTapes ts (actions.take ts.length) = applyTapes ts actions := by
  induction ts generalizing actions with
  | nil => simp [applyTapes]
  | cons t ts ih =>
    cases actions with
    | nil => simp [applyTapes]
    | cons a tail => simp [applyTapes,(ih tail).1,(ih tail).2]

private def advance (x : List ℕ) (s : SCfg × List ℕ) (a : Act) : SCfg × List ℕ :=
  (a.apply x s.1,s.2 ++ a.output.toList)

private theorem advance_clipped (x : List ℕ) (s : SCfg × List ℕ) (a : Act) (m : ℕ)
    (len : s.1.workTapes.length = m) :
    advance x s (clipped m a) = advance x s a := by
  subst m
  simp only [advance,clipped,Act.apply,(tapes_take _ _).2]

private def play (x : List ℕ) : ℕ → (SCfg × List ℕ) → (Key → Option Act) → List Act → List ℕ
  | 0,s,_,_ => s.2
  | n+1,s,cache,stream =>
    match s.1.state with
    | none => s.2
    | some q =>
      let k := s.1.key x q
      match cache k with
      | some a => play x n (advance x s a) cache stream
      | none =>
        match stream with
        | [] => s.2
        | a :: tail => play x n (advance x s a) (Function.update cache k (some a)) tail

private def seen (d : Desc) (cache : Key → Option Act) :=
  ∀ k a, cache k = some a →
    ∃ r : Key × Act, d.table.find? (·.1 = k) = some r ∧ clipped d.tapes r.2 = a

private theorem extend_seen (d : Desc) (cache : Key → Option Act) (ok : seen d cache)
    (k : Key) (r : Key × Act) (hit : d.table.find? (·.1 = k) = some r) :
    seen d (Function.update cache k (some (clipped d.tapes r.2))) := by
  intro j a hj
  by_cases eq : j = k
  · subst j
    simp only [Function.update_self,Option.some.injEq] at hj
    exact ⟨r,hit,hj⟩
  rw [Function.update_of_ne eq] at hj
  exact ok _ _ hj

private theorem final_output (d : Desc) (x : List ℕ) (s : SCfg × List ℕ)
    (halt : s.1.state = none) (t : ℕ) : ((stepOut d x)^[t] s).2 = s.2 := by
  have fixed : stepOut d x s = s := by simp [stepOut,Universal.step,halt]
  rw [Function.iterate_fixed fixed]

private theorem record (d : Desc) (raw : List Bits) (desc : d.table = raw.map decodeRow)
    (x : List ℕ) (n : ℕ) (s : SCfg × List ℕ) (len : s.1.workTapes.length = d.tapes)
    (cache : Key → Option Act) (ok : seen d cache) :
    ∃ l : List Bits, l.Nodup ∧
      (∀ u ∈ l, u ∈ raw ∧ (decodeRow u).1.work.length = d.tapes ∧
        cache (decodeRow u).1 = none) ∧
      play x n s cache (l.map (fun u => clipped d.tapes (decodeRow u).2)) =
        ((stepOut d x)^[n] s).2 := by
  induction n generalizing s cache with
  | zero => exact ⟨[],by simp [play]⟩
  | succ n ih =>
    cases state : s.1.state with
    | none =>
      exact ⟨[],by simp,by simp,by rw [final_output d x s state]; simp [play,state]⟩
    | some q =>
      let k := s.1.key x q
      rw [Function.iterate_succ_apply]
      cases row : d.table.find? (·.1 = k) with
      | none =>
        have miss : cache k = none := by
          cases val : cache k with
          | none => rfl
          | some a =>
            obtain ⟨r,h,_⟩ := ok k a val
            rw [row] at h
            contradiction
        have stop : stepOut d x s = ({s.1 with state := none},s.2) := by
          simp only [stepOut,Universal.step,state,← show k = s.1.key x q from rfl,row]
          simp
        refine ⟨[],by simp,by simp,?_⟩
        rw [stop,final_output d x _ rfl]
        simp only [play,state,← show k = s.1.key x q from rfl,miss,List.map_nil]
      | some r =>
        let a := clipped d.tapes r.2
        have step : stepOut d x s = advance x s a := by
          rw [show a = _ from rfl,advance_clipped _ _ _ _ len]
          simp only [stepOut,Universal.step,state,← show k = s.1.key x q from rfl,row,advance]
        rw [step]
        have size : (advance x s a).1.workTapes.length = d.tapes :=
          (tapes_take _ _).1.trans len
        cases val : cache k with
        | some b =>
          obtain ⟨u,same,eq⟩ := ok k b val
          rw [row,Option.some.injEq] at same
          subst u
          subst b
          obtain ⟨l,nd,good,run⟩ := ih _ size cache ok
          refine ⟨l,nd,good,?_⟩
          simp only [play,state,← show k = s.1.key x q from rfl,val]
          exact run
        | none =>
          have mem := List.mem_of_find?_eq_some row
          rw [desc] at mem
          obtain ⟨u,hu,eq⟩ := List.mem_map.mp mem
          have key : (decodeRow u).1 = k := by
            rw [eq]
            have selected := List.find?_some row
            exact of_decide_eq_true selected
          have width : (decodeRow u).1.work.length = d.tapes := by
            rw [key]
            simp [k,SCfg.key,len]
          let next := Function.update cache k (some a)
          obtain ⟨l,nd,good,run⟩ := ih _ size next (extend_seen d cache ok k r row)
          have fresh (v : Bits) (hv : v ∈ l) : (decodeRow v).1 ≠ k := by
            intro bad
            have none := (good v hv).2.2
            simp only [bad,next,Function.update_self] at none
            contradiction
          refine ⟨u::l,List.nodup_cons.mpr ⟨fun hit => fresh u hit key,nd⟩,?_,?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl|tail
            · exact ⟨hu,width,key.symm ▸ val⟩
            obtain ⟨inList,work,no⟩ := good v tail
            exact ⟨inList,work,by simpa only [next,Function.update_of_ne (fresh v tail)] using no⟩
          simp only [play,state,← show k = s.1.key x q from rfl,val,List.map_cons,eq]
          exact run

theorem replayable :
    ∃ run : ℕ → ℕ → List Act → List ℕ → ℕ → List ℕ, ∀ (w : Bits) (x : List ℕ) (T : ℕ),
      let d := decodeDesc w
      ∃ l : List Bits, l.Nodup ∧ (∀ u ∈ l, (decodeRow u).1.work.length = d.tapes) ∧
        2*mass l ≤ w.length ∧
        run d.tapes d.q₀ (l.map (fun u => clipped d.tapes (decodeRow u).2)) x T =
          (simulate d x T).1 := by
  refine ⟨fun m q actions x T => play x T (init ⟨m,q,[]⟩,[]) (fun _ => none) actions,?_⟩
  intro w x T d
  let raw := frames (dropFrame (dropFrame w))
  obtain ⟨l,nd,good,run⟩ := record d raw rfl x T (init d,[]) (by simp [init])
    (fun _ => none) (by intro k a h; contradiction)
  have sub : l ⊆ raw := fun u hu => (good u hu).1
  obtain ⟨l',perm,part⟩ := nd.subperm sub
  have le : mass l ≤ mass raw := by
    unfold mass
    rw [← (perm.map List.length).sum_eq]
    exact (part.map _).sum_le_sum (by intros; omega)
  have budget := (Nat.mul_le_mul_left 2 le).trans ((outer_cost _).trans
    ((length_dropFrame_le _).trans (length_dropFrame_le w)))
  exact ⟨l,nd,fun u hu => (good u hu).2.1,budget,run⟩

end PvsNP.Fib
end

/- HalfCode -/
section
set_option autoImplicit false
namespace PvsNP.ActionCount
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal PvsNP.RawCost PvsNP.RankCount
 PvsNP.Fib

class Book where
  putAct : Bits → ℕ → Bits
  getAct : Bits → List TapeAct
  ok : ∀ w m, getAct (putAct w m) = ((frames w).map tapeActDecoder.decode).take m
  size : ∀ w m, 2*(putAct w m).length ≤ w.length + m + 1

theorem book_exists : Nonempty Book := by
  obtain ⟨f,g,h⟩ := half_codec
  exact ⟨⟨f,g,fun w m => (h w m).1,fun w m => (h w m).2⟩⟩

namespace Book
variable [Book]

def count (w : Bits) := (keyDecoder.decode (unframe w)).work.length

def encodeLine (w r : Bits) :=
  let a := dropFrame w
  let b := dropFrame a
  let c := dropFrame b
  put ((unframe a).take 1) (put (putAct (unframe b) (count w))
    (tag (unframe c).length ++ (tag (dropFrame c).length ++ r)))

def decodeLine (v : Bits) : Act :=
  let c := rest (rest v)
  ⟨signDecoder.decode (get v),getAct (get (rest v)),
    symDecoder.decode (List.replicate (ofBits (unframe c)) false),
    symDecoder.decode (List.replicate (ofBits (unframe (dropFrame c))) false)⟩

def advance (v : Bits) := dropFrame (dropFrame (rest (rest v)))

omit [Book] in
theorem sign_ok (s : Bits) : signDecoder.decode (s.take 1) = signDecoder.decode s := by
  cases s <;> rfl

def action (w : Bits) : Act :=
  {(decodeRow w).2 with workTapes := (decodeRow w).2.workTapes.take (decodeRow w).1.work.length}

theorem line_ok (w r : Bits) : decodeLine (encodeLine w r) = action w := by
  simp only [decodeLine,encodeLine,get_put,rest_put,tag,unframe_frame_append,
    dropFrame_frame_append,read_tag,symbol,ok,sign_ok]
  rfl

theorem skip_ok (w r : Bits) : advance (encodeLine w r) = r := by
  simp only [advance,encodeLine,rest_put,tag,dropFrame_frame_append]

def charge (p : ℕ) := 6*p + 16*overheadN p + 8

theorem costLine (w r : Bits) (p : ℕ) :
    4*p*(encodeLine w r).length ≤ (p+4)*w.length + charge p + 4*p*r.length := by
  let a := dropFrame w
  let b := dropFrame a
  let c := dropFrame b
  let d := dropFrame c
  let g := putAct (unframe b) (count w)
  let v := (unframe a).take 1
  have bound : 2*((unframe w).length+(unframe b).length)+((unframe c).length+d.length)
      ≤ w.length := by
    unfold d c b a
    have h1 := split_le w
    have h2 := split_le (dropFrame w)
    have h3 := split_le (dropFrame (dropFrame w))
    have h4 := split_le (dropFrame (dropFrame (dropFrame w)))
    omega
  have dir : v.length ≤ 1 := by simp [v]
  have fields : 2*g.length ≤ (unframe b).length+count w+1 := size _ _
  have keys : count w ≤ (unframe w).length := key_tapes _
  have bits : 4*(g.length+v.length) ≤ w.length+6 := by omega
  have extra : 4*(g.length+v.length+(unframe c).length+d.length) ≤ 4*w.length+8 := by omega
  change 4*p*(put v (put g (tag (unframe c).length ++ (tag d.length ++ r)))).length ≤ _
  simp only [put,List.length_append,charge]
  nlinarith only [Nat.mul_le_mul_left p bits,extra,costN p g.length,
    costN p v.length,costN p (unframe c).length,costN p d.length]

def codeTable : List Bits → Bits
  | [] => []
  | w :: l => encodeLine w (codeTable l)

def readTable : ℕ → Bits → List Act
  | 0,_ => []
  | n+1,s => decodeLine s :: readTable n (advance s)

theorem table_ok (l : List Bits) : readTable l.length (codeTable l) = l.map action := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.length_cons,codeTable,readTable,line_ok,skip_ok,ih,List.map_cons]

theorem table_cost (l : List Bits) (p : ℕ) :
    4*p*(codeTable l).length ≤ (p+4)*mass l + charge p*l.length := by
  induction l with
  | nil => simp [codeTable]
  | cons w l ih =>
    have line := costLine w (codeTable l) p
    rw [codeTable,List.length_cons]
    simp only [mass,List.map_cons,List.sum_cons] at *
    nlinarith

def encode (w : Bits) (l : List Bits) :=
  tag (decodeDesc w).tapes ++ (tag (decodeDesc w).q₀ ++
    (tag l.length ++ codeTable l))

def read (v : Bits) : ℕ × ℕ × List Act :=
  ⟨ofBits (unframe v), ofBits (unframe (dropFrame v)),
    readTable (ofBits (unframe (dropFrame (dropFrame v))))
      (dropFrame (dropFrame (dropFrame v)))⟩

theorem restore (w : Bits) (l : List Bits) :
    read (encode w l) = ((decodeDesc w).tapes,(decodeDesc w).q₀,l.map action) := by
  simp only [read,encode,tag,unframe_frame_append,dropFrame_frame_append,
    read_tag,table_ok]

def per (p : ℕ) := 2*charge p+8
def loss (p : ℕ) := per p * 2^(per p + 1) + 24*overheadN p

theorem compressed (w : Bits) (p : ℕ) (l : List Bits) (nd : l.Nodup)
    (base : 2*mass l ≤ w.length) :
    8*p*(encode w l).length ≤ (p+10)*w.length + loss p := by
  have header : 2*(decodeDesc w).tapes + 2*(decodeDesc w).q₀ ≤ w.length := by
    change 2*(unframe w).length + 2*(unframe (dropFrame w)).length ≤ w.length
    have := split_le w
    have := split_le (dropFrame w)
    omega
  have small := thin l (per p) nd
  have table := table_cost l p
  have ta := costN p (decodeDesc w).tapes
  have st := costN p (decodeDesc w).q₀
  have ln := costN p l.length
  simp only [encode,List.length_append,loss]
  rw [show per p*l.length = (2*charge p+8)*l.length from rfl] at small
  nlinarith only [base,Nat.mul_le_mul_left p base,header,small,table,ta,st,ln]

end Book
end PvsNP.ActionCount
end

/- HalfUniform -/
section
set_option autoImplicit false
namespace PvsNP.ActionCount.Book
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal PvsNP.RawCost PvsNP.RankCount
open PvsNP.Many PvsNP.Fib

def outputs (I : ℕ) (x : List ℕ) (t : ℕ) : Finset (List ℕ) :=
  (Finset.range I).image fun i => (simulate (decodeDesc i.bits.dropLast) x t).1

theorem pointwise [Book] (I : ℕ) (x : List ℕ) (t : ℕ) {p M : ℕ} (pos : 0 < p)
    (room : (p+10)*I.log2 + loss p ≤ 8*p*M) : (outputs I x t).card ≤ 2^(M+1) := by
  obtain ⟨run,works⟩ := replayable
  let replay := fun z : Bits => run (read z).1 (read z).2.1 (read z).2.2 x t
  have sub : outputs I x t ⊆ (candidates M).image replay := by
    intro y hy
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hy
    have lt := (Finset.mem_range.mp mem).trans (Nat.lt_log2_self (n := I))
    let v := i.bits.dropLast
    have short : v.length ≤ I.log2 := by
      rw [show v = _ from rfl,List.length_dropLast,Nat.size_eq_bits_len]
      have := Nat.size_le.mpr lt
      omega
    obtain ⟨l,nd,keys,budget,go⟩ := works v x t
    have size : (encode v l).length ≤ M := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*p)
      exact (compressed v p l nd budget).trans ((Nat.add_le_add_right
        (Nat.mul_le_mul_left _ short) _).trans room)
    obtain ⟨q,eq,small⟩ := Many.index (encode v l)
    have good : encode v l ∈ candidates M := Finset.mem_image.mpr ⟨q,
      Finset.mem_range.mpr (small.trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_succ size))),eq⟩
    refine Finset.mem_image.mpr ⟨encode v l,good,?_⟩
    have same : l.map action = l.map (fun u => clipped (decodeDesc v).tapes (decodeRow u).2) := by
      apply List.map_congr_left
      intro u hu
      rw [action,keys u hu]
      rfl
    simp only [replay,restore,same,go]
    rfl
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    (Finset.card_image_le.trans (Finset.card_range _).le))

theorem uniform (q : ℕ) (pos : 0 < q) :
    ∃ N : ℕ, ∀ I ≥ N, ∀ (x : List ℕ) (t : ℕ), (outputs I x t).card^(8*q) ≤ I^(q+1) := by
  obtain ⟨inst⟩ := book_exists
  let p := 12*q
  have pp : 0 < p := by unfold p; omega
  let H := loss p + 16*p + 1
  refine ⟨2^H,?_⟩
  intro I hi x t
  have ip : I ≠ 0 := (lt_of_lt_of_le (by positivity) hi).ne'
  have large := (Nat.le_log2 ip).mpr hi
  let A := (p+10)*I.log2+loss p
  let M := A/(8*p)+1
  have room : A ≤ 8*p*M := by
    unfold M
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*p)).mp (Nat.lt_succ_self _) |>.le
  have small : (M+1)*(8*q) ≤ I.log2*(q+1) := by
    have upper : 8*p*(M+1) ≤ A+16*p := by
      have h := Nat.mul_div_le A (8*p)
      unfold M; nlinarith
    have spare : loss p+16*p ≤ I.log2 := by unfold H at large; omega
    unfold A p at upper
    unfold p at spare
    nlinarith
  have count := @pointwise inst I x t p M pp room
  apply (Nat.pow_le_pow_left count _).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) small).trans
    (by rw [pow_mul];exact Nat.pow_le_pow_left ((Nat.le_log2 ip).mp le_rfl) _)

end PvsNP.ActionCount.Book
end

/- HalfBound -/
section
/-! First-use traces lower the unrestricted rank exponent to 9/8+ε.
There is no enumeration of the actual set of program indices here. -/
set_option autoImplicit false
namespace PvsNP.ActionCount.Book
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal PvsNP.RawCost PvsNP.RankCount
open PvsNP.Many PvsNP.Fib
open PvsNP.GapHash (input rank)
variable [Book]

abbrev Runner := ℕ → ℕ → List Act → List ℕ → ℕ → List ℕ
def outcome (run : Runner) (w : Bits) (T : ℕ) (z : Bits × ℕ) :=
  let data := read z.1
  (run data.1 data.2.1 data.2.2 ((frame w ++ z.2.bits.dropLast).map Bool.toNat) T).map
    (fun a => decide (a = 1))

theorem sample_bound (w : Bits) {T L p M : ℕ} (pos : 0 < p)
    (limit : T ≤ 2^L) (room : (p+10)*L + loss p ≤ 8*p*M) :
    (sample w T).card ≤ 2^(M+1)*T := by
  obtain ⟨run,works⟩ := replayable
  let V := candidates M ×ˢ Finset.range T
  have sub : sample w T ⊆ V.image (outcome run w T) := by
    intro y hy
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ic,jc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp mem).1
    have lt : i < T := Finset.mem_range.mp ic
    let v := i.bits.dropLast
    have short : v.length ≤ L := by
      rw [show v = _ from rfl,List.length_dropLast,Nat.size_eq_bits_len]
      exact (Nat.sub_le _ _).trans (Nat.size_le.mpr (lt.trans_le limit))
    obtain ⟨l,nd,keys,budget,go⟩ :=
      works v ((frame w ++ j.bits.dropLast).map Bool.toNat) T
    have size : (encode v l).length ≤ M := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*p)
      exact (compressed v p l nd budget).trans ((Nat.add_le_add_right
        (Nat.mul_le_mul_left _ short) _).trans room)
    obtain ⟨q,eq,small⟩ := Many.index (encode v l)
    have good : encode v l ∈ candidates M := Finset.mem_image.mpr ⟨q,
      Finset.mem_range.mpr (small.trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_succ size))),eq⟩
    refine Finset.mem_image.mpr ⟨(encode v l,j),Finset.mem_product.mpr ⟨good,jc⟩,?_⟩
    have same : l.map action = l.map (fun u => clipped (decodeDesc v).tapes (decodeRow u).2) := by
      apply List.map_congr_left
      intro u hu
      rw [action,keys u hu]
      rfl
    simp only [outcome,restore,same,go]
    rfl
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [show V = _ from rfl,Finset.card_product,Finset.card_range]
  apply Nat.mul_le_mul_right T
  exact Finset.card_image_le.trans (Finset.card_range _).le


omit [Book] in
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

omit [Book] in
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
                   (A.filter fun z => rank z ≤ rank y).card^(8*q) ≤ T^(9*q+1) := by
  let p := 32*q
  have pp : 0 < p := by unfold p; omega
  obtain ⟨b,big,time⟩ := scaling k (9*p+180) (loss p)
  let M := (p+11)*b
  let L := 8*p*b
  let B := M+1+L+1
  let T := 2^L
  let w := input compact B
  let A := solutions compact B
  have bp : 1 ≤ b := by omega
  have room : (p+10)*L + loss p ≤ 8*p*M := by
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
  · have n : w.length+2 ≤ (9*p+180)*b := by
      simp only [w,input,List.length_append,List.length_replicate,length_frame,compact_size.1]
      unfold B M L
      nlinarith
    exact (Nat.pow_le_pow_left n k).trans_lt (time.trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold L; nlinarith)))
  · have le : A.card ≤ 2^(B+1) :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_range _).le)
    apply (Nat.pow_le_pow_left ((Finset.card_filter_le _ _).trans le) (8*q)).trans
    change _ ≤ (2^L)^(9*q+1)
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold B L M p
    nlinarith [Nat.mul_le_mul_left q bp]

end PvsNP.ActionCount.Book

namespace PvsNP.ActionCount
open PvsNP.Many PvsNP.RawCost PvsNP.GapHash

theorem rank_nine_eighths (q k : ℕ) (pos : 0 < q) :
    ∃ (B T : ℕ), let w := input compact B
                 let A := solutions compact B
                 (w.length+2)^k < T ∧ ∃ y ∈ A, y ∉ sample w T ∧
                   (A.filter fun z => rank z ≤ rank y).card^(8*q) ≤ T^(9*q+1) := by
  obtain ⟨inst⟩ := book_exists
  exact @Book.near_rank inst q k pos
end PvsNP.ActionCount
end

open PvsNP PvsNP.RawCost
theorem solution :
    (∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ I ≥ N, ∀ (v : List ℕ) (t : ℕ),
      let all := (Finset.range I).image (fun i => (simulate (decodeDesc i.bits.dropLast) v t).1)
      all.card^(8*q) ≤ I^(q+1)) ∧
    (∃ x : List Bool, x.length = 72 ∧ ∀ q k : ℕ, 0 < q → ∃ B T : ℕ,
      let w := frame x ++ List.replicate B true
      let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
        ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
      let outputs := (((Finset.range T ×ˢ Finset.range T).filter
        (fun p => (run p).2 = true)).image
          (fun p => (run p).1.map (fun a => decide (a = 1))))
      let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
        (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true))
      let key := fun z : List Bool => z.foldr (fun b m => b.toNat + 2*m) (1:ℕ)
      (w.length+2)^k < T ∧ ∃ y ∈ answers, y ∉ outputs ∧
        (answers.filter (fun z => key z ≤ key y)).card^(8*q) ≤ T^(9*q+1)) := by
  exact ⟨ActionCount.Book.uniform,compact,compact_size.1,ActionCount.rank_nine_eighths⟩
