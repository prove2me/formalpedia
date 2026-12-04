-- Prove2me | solution 1 for DoublyEffIP.Supplement.theorem_4
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:35:14.821836+00:00
-- url     : https://prove2.me/submissions/e8e47d88-23f2-4bb9-b74d-89afc3ac57be

import Mathlib
import Definitions.hex_21.hex_fb.Def_DoublyEffIP_Supplement_Circuit
import Definitions.hex_da.hex_ff.Def_DoublyEffIP_Supplement_evalCircuit
import Definitions.hex_65.hex_66.Def_DoublyEffIP_Supplement_circuitDepth
import Definitions.hex_89.hex_01.Def_DoublyEffIP_Supplement_IsImpl
import Definitions.hex_dc.hex_8c.Def_DoublyEffIP_Supplement_implShape
import Definitions.hex_5b.hex_24.Def_DoublyEffIP_Supplement_bitsIn
import Definitions.hex_66.hex_ac.Def_DoublyEffIP_Supplement_flatMat
import Definitions.hex_7c.hex_8f.Def_DoublyEffIP_Supplement_IsLogSpaceUniform
import Definitions.hex_79.hex_59.Def_DoublyEffIP_Supplement_IsSetSpaceUniform
import Definitions.hex_1a.hex_f6.Def_DoublyEffIP_Supplement_OProtocol
import Definitions.hex_90.hex_d2.Def_DoublyEffIP_Supplement_IsSoundIPPRR
import Definitions.hex_fc.hex_f1.Def_AvgCaseTI_FieldPres
import Definitions.hex_ba.hex_80.Def_TreeEdgeRankPC_Transducer

section
set_option autoImplicit false
open TreeEdgeRankPC
namespace DoublyEffIP.D4
open DoublyEffIP DoublyEffIP.Supplement
/-- Zero test in characteristic 2, field of order `2^e`: `z` on wire `z`, constants `1`, `0` on
wires `N0`, `N0+1`; the `2e+1` gates start at wire `s0`; the last one holds `z^(2^e-1) + 1`. -/
def zeroTest (e N0 z s0 : ℕ) : List Gate :=
  [Gate.add z (N0 + 1), Gate.add z (N0 + 1)]
    ++ (List.range (e - 1)).flatMap (fun t =>
        [Gate.mul (s0 + 2 * t) (s0 + 2 * t), Gate.mul (s0 + 2 * t + 1) (s0 + 2 * t + 2)])
    ++ [Gate.add (s0 + 2 * e - 1) N0]

/-- The `4e+6` gates for row `i`, starting at wire `b`; the last holds
`[M i = M (head i)] * [M i ^ 2 + M i = 0]`. -/
def gadget (e β N0 i b : ℕ) : List Gate :=
  [Gate.add i (β * (i / β)), Gate.mul i i, Gate.add (b + 1) i]
    ++ zeroTest e N0 b (b + 3)
    ++ zeroTest e N0 (b + 2) (b + 4 + 2 * e)
    ++ [Gate.mul (b + 3 + 2 * e) (b + 4 + 4 * e)]

/-- The predicate circuit on `n` inputs and a description of length `B`. -/
def circ (n B : ℕ) : Circuit :=
  let e := Nat.log 2 n
  let β := 64 * e
  if n < 2 ∨ n < β then ⟨[], []⟩ else
  let r := n / β
  let N0 := n + B
  let g := 4 * e + 6
  let L1 := N0 + 2 + n * g
  let L2 := L1 + 2 * n - 1
  { gates := [Gate.const true, Gate.const false]
      ++ (List.range n).flatMap (fun i => gadget e β N0 i (N0 + 2 + i * g))
      ++ (List.range n).map (fun i => Gate.add (N0 + 2 + i * g + (g - 1)) (N0 + 1))
      ++ (List.range (n - 1)).map (fun j => Gate.mul (L1 + 2 * j) (L1 + 2 * j + 1))
      ++ (List.range r).map (fun j => Gate.add (j * β) (B + j * β))
      ++ (List.range (r - 1)).map (fun j => Gate.mul (L2 + 2 * j) (L2 + 2 * j + 1))
      ++ [Gate.add (L2 + 2 * r - 2) N0, Gate.mul (L1 + 2 * n - 2) (L2 + 2 * r - 1)]
    outputs := [L2 + 2 * r] }

end DoublyEffIP.D4
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
/-! ## The machine: a register machine with 16 binary registers as parallel tracks -/
abbrev Cell := Bool × (Fin 16 → Option Bool)

def dec (s : Option Cell) : Cell := s.getD (false, fun _ => none)

inductive Instr where
  | out (b : Bool)
  | add (d s : Fin 16) (c : Bool)
  | clr (d : Fin 16)
  | pr (k : Fin 16)
  | jlt (a b : Fin 16) (t : ℕ)
  | jmp (t : ℕ)
  | ifbit (t : ℕ)

inductive Micro where
  | fetch
  | addS (c : Bool)
  | clrS
  | cmpS (f : Bool)
  | back (t : Fin 1024)
  | prS
  | pa (c z : Bool)
  | pb (c z : Bool)
  | pc (c z : Bool)
  | pe1
  | pe2
  deriving DecidableEq, Fintype

inductive St where
  | start
  | halt
  | on (p : Fin 1024) (m : Micro)
  deriving DecidableEq, Fintype

def adr (t : ℕ) : Fin 1024 := Fin.ofNat 1024 t

def nx (p : Fin 1024) : Fin 1024 := adr (p.val + 1)

abbrev Res := St × Option Cell × Dir × Dir × Option Bool

def xor3 (x y c : Bool) : Bool := Bool.xor (Bool.xor x y) c

def maj (x y c : Bool) : Bool := (x && y) || (x && c) || (y && c)

def wr (s : Option Cell) (k : Fin 16) (v : Option Bool) : Option Cell :=
  some ((dec s).1, Function.update (dec s).2 k v)

def delta (P : List Instr) : St → InSym → Option Cell → Res
  | .start, _, _ => (.on (adr 0) .fetch, some (true, fun _ => none), .stay, .stay, none)
  | .halt, _, s => (.halt, s, .stay, .stay, none)
  | .on p .fetch, a, s =>
    match P[p.val]? with
    | none => (.halt, s, .stay, .stay, none)
    | some (.out b) => (.on (nx p) .fetch, s, .stay, .stay, some b)
    | some (.add _ _ c) => (.on p (.addS c), s, .stay, .stay, none)
    | some (.clr _) => (.on p .clrS, s, .stay, .stay, none)
    | some (.pr _) => (.on p .prS, s, .stay, .stay, none)
    | some (.jlt _ _ _) => (.on p (.cmpS false), s, .stay, .stay, none)
    | some (.jmp t) => (.on (adr t) .fetch, s, .stay, .stay, none)
    | some (.ifbit t) =>
      match a with
      | .bit true => (.on (nx p) .fetch, s, .stay, .right, none)
      | _ => (.on (adr t) .fetch, s, .stay, .right, none)
  | .on p (.addS c), _, s =>
    match P[p.val]? with
    | some (.add d r _) =>
      if (dec s).2 d = none ∧ (dec s).2 r = none then
        (.on p (.back (nx p)), if c then wr s d (some true) else s, .stay, .stay, none)
      else
        (.on p (.addS (maj (((dec s).2 d).getD false) (((dec s).2 r).getD false) c)),
          wr s d (some (xor3 (((dec s).2 d).getD false) (((dec s).2 r).getD false) c)),
          .right, .stay, none)
    | _ => (.halt, s, .stay, .stay, none)
  | .on p .clrS, _, s =>
    match P[p.val]? with
    | some (.clr d) =>
      if (dec s).2 d = none then (.on p (.back (nx p)), s, .stay, .stay, none)
      else (.on p .clrS, wr s d none, .right, .stay, none)
    | _ => (.halt, s, .stay, .stay, none)
  | .on p (.cmpS f), _, s =>
    match P[p.val]? with
    | some (.jlt a b t) =>
      if (dec s).2 a = none ∧ (dec s).2 b = none then
        (.on p (.back (if f then adr t else nx p)), s, .stay, .stay, none)
      else
        (.on p (.cmpS (if ((dec s).2 a).getD false = ((dec s).2 b).getD false then f
          else ((dec s).2 b).getD false)), s, .right, .stay, none)
    | _ => (.halt, s, .stay, .stay, none)
  | .on p (.back t), _, s =>
    if (dec s).1 then (.on t .fetch, s, .stay, .stay, none)
    else (.on p (.back t), s, .left, .stay, none)
  | .on p .prS, _, s =>
    match P[p.val]? with
    | some (.pr k) =>
      match (dec s).2 k with
      | some c => (.on p (.pa c false), s, .stay, .stay, some true)
      | none =>
        if (dec s).1 then (.on p (.pa false true), s, .stay, .stay, some true)
        else (.on p .pe2, s, .stay, .stay, some true)
    | _ => (.halt, s, .stay, .stay, none)
  | .on p (.pa c z), _, s => (.on p (.pb c z), s, .stay, .stay, some true)
  | .on p (.pb c z), _, s => (.on p (.pc c z), s, .stay, .stay, some true)
  | .on p (.pc c z), _, s =>
    if z then (.on p .pe1, s, .stay, .stay, some c)
    else (.on p .prS, s, .right, .stay, some c)
  | .on p .pe1, _, s => (.on p .pe2, s, .stay, .stay, some true)
  | .on p .pe2, _, s => (.on p (.back (nx p)), s, .stay, .stay, some false)

def isHalt : St → Bool
  | .halt => true
  | _ => false

abbrev T (P : List Instr) : Transducer where
  Q := St
  Γ := Cell
  start := .start
  halting := isHalt
  δ := delta P

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable (P : List Instr)
/-! ## Configurations and reachability -/
def C (q : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool) : (T P).Cfg :=
  { state := q
    inPos := pos
    left := (List.range i).reverse.map f
    head := f i
    right := (List.range' (i + 1) (len - (i + 1))).map f
    out := o }

lemma C_space (q : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (h : i < len) : (C P q pos f i len o).space = len := by
  change ((List.range i).reverse.map f).length + 1
    + ((List.range' (i + 1) (len - (i + 1))).map f).length = len
  rw [List.length_map, List.length_map, List.length_reverse, List.length_range, List.length_range']
  omega

lemma map_update_of_notMem (f : ℕ → Option Cell) (i : ℕ) (s : Option Cell) (l : List ℕ)
    (h : i ∉ l) : l.map (Function.update f i s) = l.map f := by
  apply List.map_congr_left
  intro a ha
  have : a ≠ i := fun e => h (e ▸ ha)
  simp [Function.update_of_ne this]

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable (P : List Instr)
variable (x : List Bool)
lemma step_stay (q q' : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hd : delta P q (Transducer.readInput x pos) (f i) = (q', s', .stay, di, op)) :
    (T P).step x (C P q pos f i len o)
      = C P q' (Transducer.moveInput x pos di) (Function.update f i s') i len (o ++ op.toList) := by
  have h1 : (List.range i).reverse.map (Function.update f i s') = (List.range i).reverse.map f :=
    map_update_of_notMem _ _ _ _ (by simp)
  have h2 : (List.range' (i + 1) (len - (i + 1))).map (Function.update f i s')
      = (List.range' (i + 1) (len - (i + 1))).map f :=
    map_update_of_notMem _ _ _ _ (by simp [List.mem_range'_1])
  unfold Transducer.step C
  rw [h1, h2]
  simp only [T, hq, Bool.false_eq_true, if_false]
  rw [hd]
  simp [Transducer.moveWork]

lemma step_right (q q' : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hi : i < len) (hf : ∀ j, len ≤ j → f j = none)
    (hd : delta P q (Transducer.readInput x pos) (f i) = (q', s', .right, di, op)) :
    (T P).step x (C P q pos f i len o)
      = C P q' (Transducer.moveInput x pos di) (Function.update f i s') (i + 1)
          (max len (i + 2)) (o ++ op.toList) := by
  have h1 : (List.range (i+1)).reverse.map (Function.update f i s')
      = s' :: (List.range i).reverse.map f := by
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, Function.update_self]
    rw [map_update_of_notMem _ _ _ _ (by simp)]
  have h2 : (List.range' (i + 1 + 1) (max len (i + 2) - (i + 1 + 1))).map (Function.update f i s')
      = (List.range' (i + 1 + 1) (max len (i + 2) - (i + 1 + 1))).map f :=
    map_update_of_notMem _ _ _ _ (by simp [List.mem_range'_1])
  have h3 : Function.update f i s' (i+1) = f (i+1) := Function.update_of_ne (by omega) _ _
  have h4 : ((List.range' (i + 1) (len - (i + 1))).map f).headD none = f (i+1) := by
    rcases Nat.lt_or_ge (i+1) len with h | h
    · obtain ⟨d, hd'⟩ : ∃ d, len - (i+1) = d + 1 := ⟨len - (i+2), by omega⟩
      simp [hd', List.range'_succ]
    · have : len - (i+1) = 0 := by omega
      simp [this, hf (i+1) h]
  have h5 : ((List.range' (i + 1) (len - (i + 1))).map f).tail
      = (List.range' (i + 1 + 1) (max len (i + 2) - (i + 1 + 1))).map f := by
    have : max len (i + 2) - (i + 1 + 1) = len - (i+1) - 1 := by omega
    rw [this]
    rcases Nat.eq_zero_or_pos (len - (i+1)) with h | h
    · simp [h]
    · obtain ⟨d, hd'⟩ : ∃ d, len - (i+1) = d + 1 := ⟨len - (i+1) - 1, by omega⟩
      simp [hd', List.range'_succ]
  unfold Transducer.step C
  rw [h1, h2, h3]
  simp only [T, hq, Bool.false_eq_true, if_false]
  rw [hd]
  simp only [Transducer.moveWork]
  rw [h4, h5]

lemma step_left (q q' : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hi : i + 1 < len)
    (hd : delta P q (Transducer.readInput x pos) (f (i+1)) = (q', s', .left, di, op)) :
    (T P).step x (C P q pos f (i+1) len o)
      = C P q' (Transducer.moveInput x pos di) (Function.update f (i+1) s') i len
          (o ++ op.toList) := by
  have h1 : (List.range i).reverse.map (Function.update f (i+1) s')
      = (List.range i).reverse.map f :=
    map_update_of_notMem _ _ _ _ (by simp)
  have h2 : (List.range' (i + 1) (len - (i + 1))).map (Function.update f (i+1) s')
      = s' :: (List.range' (i + 1 + 1) (len - (i + 1 + 1))).map f := by
    have : len - (i+1) = (len - (i+1+1)) + 1 := by omega
    rw [this, List.range'_succ, List.map_cons, Function.update_self,
      map_update_of_notMem _ _ _ _ (by simp [List.mem_range'_1])]
  have h3 : Function.update f (i+1) s' i = f i := Function.update_of_ne (by omega) _ _
  have h4 : (List.range (i+1)).reverse.map f = f i :: (List.range i).reverse.map f := by
    rw [List.range_succ, List.reverse_append]; rfl
  unfold Transducer.step C
  rw [h1, h2, h3]
  simp only [T, hq, Bool.false_eq_true, if_false]
  rw [hd, h4]
  simp [Transducer.moveWork]

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable (P : List Instr)
variable (x : List Bool)
variable (s : ℕ)
def Reaches (c c' : (T P).Cfg) : Prop :=
  ∃ t, ((T P).step x)^[t] c = c' ∧ ∀ u ≤ t, (((T P).step x)^[u] c).space ≤ s

lemma Reaches.refl {c : (T P).Cfg} (h : c.space ≤ s) : Reaches P x s c c :=
  ⟨0, rfl, fun u hu => by
    obtain rfl : u = 0 := by omega
    exact h⟩

lemma Reaches.trans {a b c : (T P).Cfg} (h1 : Reaches P x s a b) (h2 : Reaches P x s b c) :
    Reaches P x s a c := by
  obtain ⟨t1, e1, s1⟩ := h1
  obtain ⟨t2, e2, s2⟩ := h2
  refine ⟨t2 + t1, by rw [Function.iterate_add_apply, e1, e2], fun u hu => ?_⟩
  rcases le_or_gt u t1 with h | h
  · exact s1 u h
  · obtain ⟨d, rfl⟩ : ∃ d, u = d + t1 := ⟨u - t1, by omega⟩
    rw [Function.iterate_add_apply, e1]
    exact s2 d (by omega)

lemma Reaches.single {a b : (T P).Cfg} (e : (T P).step x a = b) (ha : a.space ≤ s)
    (hb : b.space ≤ s) : Reaches P x s a b := by
  refine ⟨1, e, fun u hu => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu with rfl | rfl
  · exact ha
  · simpa [e] using hb

lemma reach_stay (q q' : St) (pos pos' : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o o' : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hi : i < len) (hs : len ≤ s)
    (hd : delta P q (Transducer.readInput x pos) (f i) = (q', s', .stay, di, op))
    (hp : Transducer.moveInput x pos di = pos') (ho : o ++ op.toList = o') :
    Reaches P x s (C P q pos f i len o) (C P q' pos' (Function.update f i s') i len o') := by
  subst hp ho
  refine Reaches.single P x s (step_stay P x q q' pos f i len o s' di op hq hd) ?_ ?_
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs

/-- A step that touches neither the work tape nor the input head. -/
lemma reach_pure (q q' : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o o' : List Bool)
    (op : Option Bool) (hq : isHalt q = false) (hi : i < len) (hs : len ≤ s)
    (hd : delta P q (Transducer.readInput x pos) (f i) = (q', f i, .stay, .stay, op))
    (ho : o ++ op.toList = o') :
    Reaches P x s (C P q pos f i len o) (C P q' pos f i len o') := by
  have := reach_stay P x s q q' pos pos f i len o o' (f i) .stay op hq hi hs hd rfl ho
  rwa [Function.update_eq_self] at this

lemma reach_right (q q' : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o o' : List Bool)
    (s' : Option Cell) (op : Option Bool) (hq : isHalt q = false)
    (hi : i < len) (hs : len ≤ s) (hs' : i + 2 ≤ s) (hf : ∀ j, len ≤ j → f j = none)
    (hd : delta P q (Transducer.readInput x pos) (f i) = (q', s', .right, .stay, op))
    (ho : o ++ op.toList = o') :
    Reaches P x s (C P q pos f i len o)
      (C P q' pos (Function.update f i s') (i+1) (max len (i+2)) o') := by
  subst ho
  refine Reaches.single P x s
    (step_right P x q q' pos f i len o s' .stay op hq hi hf hd) ?_ ?_
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs
  · show (C P q' pos _ (i+1) (max len (i+2)) _).space ≤ s
    rw [C_space _ _ _ _ _ _ _ (by omega)]; omega

lemma reach_left (q q' : St) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (hq : isHalt q = false) (hi : i + 1 < len) (hs : len ≤ s)
    (hd : delta P q (Transducer.readInput x pos) (f (i+1)) = (q', f (i+1), .left, .stay, none)) :
    Reaches P x s (C P q pos f (i+1) len o) (C P q' pos f i len o) := by
  have h := step_left P x q q' pos f i len o (f (i+1)) .stay none hq hi hd
  rw [Function.update_eq_self] at h
  simp only [Option.toList_none, List.append_nil] at h
  refine Reaches.single P x s h ?_ ?_
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs
  · show (C P q' pos f i len o).space ≤ s
    rw [C_space _ _ _ _ _ _ _ (by omega)]; exact hs

/-! ## Binary arithmetic on bit lists -/
def addL : List Bool → List Bool → Bool → List Bool
  | [], [], c => if c then [true] else []
  | x :: a, [], c => xor3 x false c :: addL a [] (maj x false c)
  | [], y :: b, c => xor3 false y c :: addL [] b (maj false y c)
  | x :: a, y :: b, c => xor3 x y c :: addL a b (maj x y c)

def cmpL : List Bool → List Bool → Bool → Bool
  | [], [], f => f
  | x :: a, [], f => cmpL a [] (if x = false then f else false)
  | [], y :: b, f => cmpL [] b (if false = y then f else y)
  | x :: a, y :: b, f => cmpL a b (if x = y then f else y)

lemma addL_step (a b : List Bool) (c : Bool) (h : ¬ (a = [] ∧ b = [])) :
    addL a b c = xor3 (a.headD false) (b.headD false) c
      :: addL a.tail b.tail (maj (a.headD false) (b.headD false) c) := by
  cases a <;> cases b <;> simp [addL] at h ⊢

lemma cmpL_step (a b : List Bool) (f : Bool) (h : ¬ (a = [] ∧ b = [])) :
    cmpL a b f = cmpL a.tail b.tail
      (if a.headD false = b.headD false then f else b.headD false) := by
  cases a <;> cases b <;> simp [cmpL] at h ⊢

lemma bits_ne (n : ℕ) (h : n ≠ 0) : n.bits ≠ [] := by
  intro e
  have := Nat.size_eq_bits_len n
  rw [e] at this
  exact h (Nat.size_eq_zero.1 this.symm)

lemma bits_head (n : ℕ) : n.bits.headD false = decide (n % 2 = 1) := by
  have h := Nat.bodd_eq_bits_head n
  have e : n.bits.headD false = n.bits.headI := by cases n.bits <;> rfl
  rw [e, ← h]
  have := Nat.mod_two_of_bodd n
  cases hb : n.bodd <;> simp [hb] at this ⊢ <;> omega

lemma bits_tail (n : ℕ) : n.bits.tail = (n / 2).bits := by
  rw [← Nat.div2_bits_eq_tail, Nat.div2_val]

lemma bits_cons (n : ℕ) (h : n ≠ 0) : n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  rw [← bits_head, ← bits_tail]
  cases e : n.bits with
  | nil => exact absurd e (bits_ne n h)
  | cons a t => rfl

lemma addL_bits : ∀ (k a b : ℕ) (c : Bool), a + b = k →
    addL a.bits b.bits c = (a + b + c.toNat).bits := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b c hk
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0
      cases c <;> simp [addL]
    have hne : ¬ (a.bits = [] ∧ b.bits = []) := by
      rintro ⟨h1, h2⟩
      refine h0 ⟨?_, ?_⟩
      · by_contra h; exact bits_ne a h h1
      · by_contra h; exact bits_ne b h h2
    rw [addL_step _ _ _ hne, bits_head, bits_head, bits_tail, bits_tail,
      ih (a/2 + b/2) (by omega) _ _ _ rfl, bits_cons (a + b + c.toNat) (by omega)]
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
      cases c <;> simp [xor3, h1, h2, Nat.add_mod]
    · congr 1
      rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
      cases c <;> simp [maj, h1, h2] <;> omega

lemma cmpL_bits : ∀ (k a b : ℕ) (f : Bool), a + b = k →
    cmpL a.bits b.bits f = decide (a < b ∨ (a = b ∧ f = true)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b f hk
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0
      cases f <;> simp [cmpL]
    have hne : ¬ (a.bits = [] ∧ b.bits = []) := by
      rintro ⟨h1, h2⟩
      refine h0 ⟨?_, ?_⟩
      · by_contra h; exact bits_ne a h h1
      · by_contra h; exact bits_ne b h h2
    rw [cmpL_step _ _ _ hne, bits_head, bits_head, bits_tail, bits_tail,
      ih (a/2 + b/2) (by omega) _ _ _ rfl, decide_eq_decide]
    rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
    cases f <;> simp [h1, h2] <;> omega

lemma addL_length_le (a b : ℕ) (c : Bool) (M : ℕ) (h : a + b + c.toNat ≤ M) :
    (addL a.bits b.bits c).length ≤ M.size := by
  rw [addL_bits _ a b c rfl, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

lemma bits_length_le (a M : ℕ) (h : a ≤ M) : a.bits.length ≤ M.size := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le_size h

/-! ## Walking loops on the tape -/
def tr (f : ℕ → Option Cell) (k : Fin 16) (j : ℕ) : Option Bool := (dec (f j)).2 k

def mk' (f : ℕ → Option Cell) (j : ℕ) : Bool := (dec (f j)).1

def setT (f : ℕ → Option Cell) (i : ℕ) (k : Fin 16) (v : Option Bool) : ℕ → Option Cell :=
  Function.update f i (wr (f i) k v)

lemma tr_setT (f : ℕ → Option Cell) (i : ℕ) (k k' : Fin 16) (v : Option Bool) (j : ℕ) :
    tr (setT f i k v) k' j = if j = i ∧ k' = k then v else tr f k' j := by
  unfold tr setT
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    simp [wr, dec, Function.update_apply]
  · rw [Function.update_of_ne h]
    simp [h]

lemma mk_setT (f : ℕ → Option Cell) (i : ℕ) (k : Fin 16) (v : Option Bool) (j : ℕ) :
    mk' (setT f i k v) j = mk' f j := by
  unfold mk' setT
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    simp [wr, dec]
  · rw [Function.update_of_ne h]

lemma blank_setT (f : ℕ → Option Cell) (i len : ℕ) (k : Fin 16) (v : Option Bool) (hi : i < len)
    (hf : ∀ j, len ≤ j → f j = none) : ∀ j, len ≤ j → setT f i k v j = none := by
  intro j hj
  unfold setT
  rw [Function.update_of_ne (by omega)]
  exact hf j hj

lemma head?_tr (f : ℕ → Option Cell) (k : Fin 16) (i : ℕ) (l : List Bool)
    (h : ∀ j, tr f k (i + j) = l[j]?) : (dec (f i)).2 k = l.head? := by
  have := h 0
  rw [Nat.add_zero] at this
  rw [List.head?_eq_getElem?]
  exact this

lemma tail_tr (f : ℕ → Option Cell) (k : Fin 16) (i : ℕ) (l : List Bool)
    (h : ∀ j, tr f k (i + j) = l[j]?) : ∀ j, tr f k (i + 1 + j) = l.tail[j]? := by
  intro j
  rw [show i + 1 + j = i + (j + 1) by omega, h, List.getElem?_tail]

lemma head?_getD (l : List Bool) : l.head?.getD false = l.headD false := by
  cases l <;> rfl

lemma reach_back (p t : Fin 1024) (pos : ℕ) (f : ℕ → Option Cell)
    (len : ℕ) (o : List Bool) (hs : len ≤ s) (hm : ∀ j, mk' f j = decide (j = 0)) :
    ∀ i, i < len → Reaches P x s (C P (.on p (.back t)) pos f i len o)
      (C P (.on t .fetch) pos f 0 len o) := by
  unfold mk' at hm
  intro i
  induction i with
  | zero =>
    intro hi
    exact reach_pure P x s _ _ pos f 0 len o o none rfl hi hs (by simp [delta, hm]) (by simp)
  | succ i ih =>
    intro hi
    refine (reach_left P x s _ (.on p (.back t)) pos f i len o rfl hi hs ?_).trans P x s
      (ih (by omega))
    simp [delta, hm]

lemma reach_add (p : Fin 1024) (d r : Fin 16) (c0 : Bool) (hP : P[p.val]? = some (.add d r c0))
    (pos : ℕ) (o : List Bool) : ∀ (n : ℕ) (a b : List Bool) (c : Bool) (i : ℕ)
    (f : ℕ → Option Cell) (len : ℕ), a.length + b.length = n →
    (∀ j, tr f d (i + j) = a[j]?) → (∀ j, tr f r (i + j) = b[j]?) →
    (∀ j, len ≤ j → f j = none) → i < len → len ≤ s → i + (addL a b c).length + 1 ≤ s →
    ∃ (f' : ℕ → Option Cell) (i' len' : ℕ),
      Reaches P x s (C P (.on p (.addS c)) pos f i len o)
        (C P (.on p (.back (nx p))) pos f' i' len' o) ∧
      (∀ j, len' ≤ j → f' j = none) ∧ i' < len' ∧ len' ≤ s ∧
      (∀ j, mk' f' j = mk' f j) ∧
      (∀ j k, k ≠ d → tr f' k j = tr f k j) ∧
      (∀ j, j < i → tr f' d j = tr f d j) ∧
      (∀ j, tr f' d (i + j) = (addL a b c)[j]?) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c i f len hn ha hb hf hi hs hsz
    have h1 := head?_tr f d i a ha
    have h2 := head?_tr f r i b hb
    by_cases he : a = [] ∧ b = []
    · obtain ⟨rfl, rfl⟩ := he
      simp only [List.head?_nil] at h1 h2
      cases c with
      | false =>
        refine ⟨f, i, len, ?_, hf, hi, hs, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩
        · exact reach_pure P x s _ _ pos f i len o o none rfl hi hs
            (by simp [delta, hP, h1, h2]) (by simp)
        · simpa [addL] using ha
      | true =>
        refine ⟨setT f i d (some true), i, len, ?_, blank_setT f i len d _ hi hf, hi, hs,
          mk_setT _ _ _ _, ?_, ?_, ?_⟩
        · exact reach_stay P x s _ _ pos pos f i len o o _ .stay none rfl hi hs
            (by simp [delta, hP, h1, h2]) rfl (by simp)
        · intro j k hk
          simp [tr_setT, hk]
        · intro j hj
          rw [tr_setT, if_neg (by omega)]
        · intro j
          rw [tr_setT]
          cases j with
          | zero => simp [addL]
          | succ j =>
            rw [if_neg (by omega), ha]
            simp [addL]
    · have hstep := addL_step a b c he
      have hlen : (addL a b c).length
          = (addL a.tail b.tail (maj (a.headD false) (b.headD false) c)).length + 1 := by
        rw [hstep, List.length_cons]
      set c' := maj (a.headD false) (b.headD false) c with hc'
      set g := setT f i d (some (xor3 (a.headD false) (b.headD false) c)) with hg
      have hne : ¬ ((dec (f i)).2 d = none ∧ (dec (f i)).2 r = none) := by
        rw [h1, h2, List.head?_eq_none_iff, List.head?_eq_none_iff]
        exact he
      have r1 : Reaches P x s (C P (.on p (.addS c)) pos f i len o)
          (C P (.on p (.addS c')) pos g (i+1) (max len (i+2)) o) := by
        refine reach_right P x s _ _ pos f i len o o (wr (f i) d (some
          (xor3 (a.headD false) (b.headD false) c))) none rfl hi hs (by omega) hf ?_ (by simp)
        simp only [delta, hP]
        rw [if_neg hne, h1, h2, head?_getD, head?_getD]
      have hlt : a.tail.length + b.tail.length < n := by
        rw [List.length_tail, List.length_tail]
        have : 0 < a.length ∨ 0 < b.length := by
          rcases a with _ | ⟨_, _⟩
          · rcases b with _ | ⟨_, _⟩
            · exact absurd ⟨rfl, rfl⟩ he
            · simp
          · simp
        omega
      have hga : ∀ j, tr g d (i + 1 + j) = a.tail[j]? := by
        intro j
        rw [hg, tr_setT, if_neg (by omega)]
        exact tail_tr f d i a ha j
      have hgb : ∀ j, tr g r (i + 1 + j) = b.tail[j]? := by
        intro j
        rw [hg, tr_setT, if_neg (by omega)]
        exact tail_tr f r i b hb j
      obtain ⟨f', i', len', r2, e1, e2, e3, e4, e5, e6, e7⟩ :=
        ih _ hlt a.tail b.tail c' (i+1) g (max len (i+2)) rfl hga hgb
          (fun j hj => by
            rw [hg]
            exact blank_setT f i len d _ hi hf j (by omega))
          (by omega) (by omega) (by omega)
      refine ⟨f', i', len', r1.trans P x s r2, e1, e2, e3, ?_, ?_, ?_, ?_⟩
      · intro j
        rw [e4, hg, mk_setT]
      · intro j k hk
        rw [e5 j k hk, hg, tr_setT, if_neg (by simp [hk])]
      · intro j hj
        rw [e6 j (by omega), hg, tr_setT, if_neg (by omega)]
      · intro j
        rw [hstep]
        cases j with
        | zero =>
          rw [Nat.add_zero, e6 i (by omega), hg, tr_setT]
          simp
        | succ j =>
          rw [show i + (j+1) = i + 1 + j by omega, e7]
          simp

lemma reach_clr (p : Fin 1024) (d : Fin 16) (hP : P[p.val]? = some (.clr d))
    (pos : ℕ) (o : List Bool) : ∀ (a : List Bool) (i : ℕ)
    (f : ℕ → Option Cell) (len : ℕ),
    (∀ j, tr f d (i + j) = a[j]?) →
    (∀ j, len ≤ j → f j = none) → i < len → len ≤ s → i + a.length + 1 ≤ s →
    ∃ (f' : ℕ → Option Cell) (i' len' : ℕ),
      Reaches P x s (C P (.on p .clrS) pos f i len o)
        (C P (.on p (.back (nx p))) pos f' i' len' o) ∧
      (∀ j, len' ≤ j → f' j = none) ∧ i' < len' ∧ len' ≤ s ∧
      (∀ j, mk' f' j = mk' f j) ∧
      (∀ j k, k ≠ d → tr f' k j = tr f k j) ∧
      (∀ j, j < i → tr f' d j = tr f d j) ∧
      (∀ j, tr f' d (i + j) = none) := by
  intro a
  induction a with
  | nil =>
    intro i f len ha hf hi hs _
    have h1 := head?_tr f d i [] ha
    simp only [List.head?_nil] at h1
    refine ⟨f, i, len, ?_, hf, hi, hs, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩
    · exact reach_pure P x s _ _ pos f i len o o none rfl hi hs
        (by simp [delta, hP, h1]) (by simp)
    · simpa using ha
  | cons y t ih =>
    intro i f len ha hf hi hs hsz
    have h1 := head?_tr f d i _ ha
    simp only [List.head?_cons] at h1
    simp only [List.length_cons] at hsz
    set g := setT f i d none with hg
    have r1 : Reaches P x s (C P (.on p .clrS) pos f i len o)
        (C P (.on p .clrS) pos g (i+1) (max len (i+2)) o) :=
      reach_right P x s _ _ pos f i len o o (wr (f i) d none) none rfl hi hs (by omega) hf
        (by simp [delta, hP, h1]) (by simp)
    obtain ⟨f', i', len', r2, e1, e2, e3, e4, e5, e6, e7⟩ :=
      ih (i+1) g (max len (i+2))
        (fun j => by
          rw [hg, tr_setT, if_neg (by omega)]
          exact tail_tr f d i _ ha j)
        (fun j hj => by
          rw [hg]
          exact blank_setT f i len d _ hi hf j (by omega))
        (by omega) (by omega) (by omega)
    refine ⟨f', i', len', r1.trans P x s r2, e1, e2, e3, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [e4, hg, mk_setT]
    · intro j k hk
      rw [e5 j k hk, hg, tr_setT, if_neg (by simp [hk])]
    · intro j hj
      rw [e6 j (by omega), hg, tr_setT, if_neg (by omega)]
    · intro j
      cases j with
      | zero =>
        rw [Nat.add_zero, e6 i (by omega), hg, tr_setT]
        simp
      | succ j =>
        rw [show i + (j+1) = i + 1 + j by omega, e7]

lemma reach_cmp (p : Fin 1024) (a0 b0 : Fin 16) (t : ℕ) (hP : P[p.val]? = some (.jlt a0 b0 t))
    (pos : ℕ) (o : List Bool) (f : ℕ → Option Cell) : ∀ (n : ℕ) (a b : List Bool) (c : Bool)
    (i len : ℕ), a.length + b.length = n →
    (∀ j, tr f a0 (i + j) = a[j]?) → (∀ j, tr f b0 (i + j) = b[j]?) →
    (∀ j, len ≤ j → f j = none) → i < len → len ≤ s → i + a.length + 1 ≤ s →
    i + b.length + 1 ≤ s →
    ∃ i' len',
      Reaches P x s (C P (.on p (.cmpS c)) pos f i len o)
        (C P (.on p (.back (if cmpL a b c then adr t else nx p))) pos f i' len' o) ∧
      (∀ j, len' ≤ j → f j = none) ∧ i' < len' ∧ len' ≤ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c i len hn ha hb hf hi hs hsa hsb
    have h1 := head?_tr f a0 i a ha
    have h2 := head?_tr f b0 i b hb
    by_cases he : a = [] ∧ b = []
    · obtain ⟨rfl, rfl⟩ := he
      simp only [List.head?_nil] at h1 h2
      refine ⟨i, len, ?_, hf, hi, hs⟩
      exact reach_pure P x s _ _ pos f i len o o none rfl hi hs
        (by simp [delta, hP, h1, h2, cmpL]) (by simp)
    · set c' := (if a.headD false = b.headD false then c else b.headD false) with hc'
      have hne : ¬ ((dec (f i)).2 a0 = none ∧ (dec (f i)).2 b0 = none) := by
        rw [h1, h2, List.head?_eq_none_iff, List.head?_eq_none_iff]
        exact he
      have hpos : 0 < a.length ∨ 0 < b.length := by
        rcases a with _ | ⟨_, _⟩
        · rcases b with _ | ⟨_, _⟩
          · exact absurd ⟨rfl, rfl⟩ he
          · simp
        · simp
      have r1 : Reaches P x s (C P (.on p (.cmpS c)) pos f i len o)
          (C P (.on p (.cmpS c')) pos f (i+1) (max len (i+2)) o) := by
        have := reach_right P x s (.on p (.cmpS c)) (.on p (.cmpS c')) pos f i len o o (f i) none
          rfl hi hs (by omega) hf (by
            simp only [delta, hP]
            rw [if_neg hne, h1, h2, head?_getD, head?_getD]) (by simp)
        rwa [Function.update_eq_self] at this
      have hla : a.tail.length = a.length - 1 := List.length_tail
      have hlb : b.tail.length = b.length - 1 := List.length_tail
      obtain ⟨i', len', r2, e1, e2, e3⟩ :=
        ih (a.tail.length + b.tail.length) (by omega) a.tail b.tail c' (i+1) (max len (i+2)) rfl
          (tail_tr f a0 i a ha) (tail_tr f b0 i b hb) (fun j hj => hf j (by omega))
          (by omega) (by omega) (by omega) (by omega)
      refine ⟨i', len', ?_, e1, e2, e3⟩
      rw [cmpL_step a b c he]
      exact r1.trans P x s r2

def dbl (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

lemma reach_print (p : Fin 1024) (k : Fin 16) (hP : P[p.val]? = some (.pr k)) (pos : ℕ)
    (f : ℕ → Option Cell) (hm : ∀ j, (dec (f j)).1 = decide (j = 0)) :
    ∀ (l : List Bool) (i len : ℕ) (o : List Bool),
      (∀ j, (dec (f (i + j))).2 k = l[j]?) → (i = 0 → l ≠ []) →
      (∀ j, len ≤ j → f j = none) → i < len → len ≤ s → i + l.length + 1 ≤ s →
      ∃ i' len', Reaches P x s (C P (.on p .prS) pos f i len o)
          (C P (.on p (.back (nx p))) pos f i' len' (o ++ dbl (dbl l ++ [false]))) ∧
        (∀ j, len' ≤ j → f j = none) ∧ i' < len' ∧ len' ≤ s := by
  intro l
  induction l with
  | nil =>
    intro i len o hl hne hf hi hs _
    have h0 : (dec (f i)).2 k = none := by simpa using hl 0
    have hi0 : i ≠ 0 := fun h => hne h rfl
    refine ⟨i, len, ?_, hf, hi, hs⟩
    refine (reach_pure P x s _ (.on p .pe2) pos f i len o (o ++ [true]) (some true) rfl hi hs
      (by simp [delta, hP, h0, hm, hi0]) rfl).trans P x s ?_
    exact reach_pure P x s _ (.on p (.back (nx p))) pos f i len _ _ (some false) rfl hi hs
      (by simp [delta]) (by simp [dbl])
  | cons a t ih =>
    intro i len o hl _ hf hi hs hsz
    have h0 : (dec (f i)).2 k = some a := by simpa using hl 0
    simp only [List.length_cons] at hsz
    have r1 := reach_pure P x s (.on p .prS) (.on p (.pa a false)) pos f i len o
      (o ++ [true]) (some true) rfl hi hs (by simp [delta, hP, h0]) rfl
    have r2 := reach_pure P x s (.on p (.pa a false)) (.on p (.pb a false)) pos f i
      len (o ++ [true]) (o ++ [true, true]) (some true) rfl hi hs (by simp [delta]) (by simp)
    have r3 := reach_pure P x s (.on p (.pb a false)) (.on p (.pc a false)) pos f i
      len (o ++ [true, true]) (o ++ [true, true, true]) (some true) rfl hi hs (by simp [delta])
      (by simp)
    have r4 := reach_right P x s (.on p (.pc a false)) (.on p .prS) pos f i
      len (o ++ [true, true, true]) (o ++ [true, true, true, a]) (f i) (some a) rfl hi hs
      (by omega) hf (by simp [delta]) (by simp)
    rw [Function.update_eq_self] at r4
    obtain ⟨i', len', r, e1, e2, e3⟩ := ih (i+1) (max len (i+2)) (o ++ [true, true, true, a])
      (fun j => by
        rw [show i + 1 + j = i + (j + 1) by omega, hl]; simp)
      (by omega) (fun j hj => hf j (by omega)) (by omega) (by omega) (by omega)
    refine ⟨i', len', ?_, e1, e2, e3⟩
    have e : o ++ [true, true, true, a] ++ dbl (dbl t ++ [false])
        = o ++ dbl (dbl (a :: t) ++ [false]) := by
      simp [dbl]
    rw [e] at r
    exact r1.trans P x s (r2.trans P x s (r3.trans P x s (r4.trans P x s r)))

/-! ## Instructions -/
def rg (V : List ℕ) (k : Fin 16) : ℕ := V.getD k.val 0

lemma rg_set (V : List ℕ) (hV : V.length = 16) (d k : Fin 16) (v : ℕ) :
    rg (V.set d.val v) k = if k = d then v else rg V k := by
  unfold rg
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = d
  · subst h; simp [hV]
  · have : d.val ≠ k.val := fun e => h (Fin.ext e.symm)
    simp [h, this]

def cellOf (V : List ℕ) (j : ℕ) : Cell := (decide (j = 0), fun k => (rg V k).bits[j]?)

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable (P : List Instr)
variable (x : List Bool)
variable (s : ℕ)
variable (M : ℕ)
def Good (V : List ℕ) (f : ℕ → Option Cell) (len : ℕ) : Prop :=
  V.length = 16 ∧ (∀ k, rg V k ≤ M) ∧ (∀ j, dec (f j) = cellOf V j) ∧
    (∀ j, len ≤ j → f j = none) ∧ 0 < len ∧ len ≤ s

def Go (p pos : ℕ) (V : List ℕ) (o : List Bool) (p' pos' : ℕ) (V' : List ℕ) (o' : List Bool) :
    Prop :=
  ∀ f len, Good s M V f len → ∃ f' len', Good s M V' f' len' ∧
    Reaches P x s (C P (.on (adr p) .fetch) pos f 0 len o)
      (C P (.on (adr p') .fetch) pos' f' 0 len' o')

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable (P : List Instr)
variable (x : List Bool)
variable (s : ℕ)
variable (M : ℕ)
variable {P x s M}
lemma Go.trans {p1 p2 p3 i1 i2 i3 : ℕ} {V1 V2 V3 : List ℕ} {o1 o2 o3 : List Bool}
    (h1 : Go P x s M p1 i1 V1 o1 p2 i2 V2 o2) (h2 : Go P x s M p2 i2 V2 o2 p3 i3 V3 o3) :
    Go P x s M p1 i1 V1 o1 p3 i3 V3 o3 := by
  intro f len hg
  obtain ⟨f2, l2, g2, r2⟩ := h1 f len hg
  obtain ⟨f3, l3, g3, r3⟩ := h2 f2 l2 g2
  exact ⟨f3, l3, g3, r2.trans P x s r3⟩

lemma Go.refl (p i : ℕ) (V : List ℕ) (o : List Bool) : Go P x s M p i V o p i V o := by
  intro f len hg
  refine ⟨f, len, hg, Reaches.refl P x s ?_⟩
  rw [C_space _ _ _ _ _ _ _ hg.2.2.2.2.1]
  exact hg.2.2.2.2.2

lemma adr_val (hP : P.length < 1024) (p : ℕ) (i : Instr) (h : P[p]? = some i) :
    (adr p).val = p := by
  have : p < P.length := (List.getElem?_eq_some_iff.1 h).1
  show p % 1024 = p
  exact Nat.mod_eq_of_lt (by omega)

lemma fetch_eq (hP : P.length < 1024) (p : ℕ) (i : Instr) (h : P[p]? = some i) :
    P[(adr p).val]? = some i ∧ nx (adr p) = adr (p+1) := by
  have e := adr_val hP p i h
  refine ⟨by rw [e]; exact h, ?_⟩
  unfold nx
  rw [e]

/-- A single step of the control: the work tape is untouched. -/
lemma Go.ctl {p p' i i' : ℕ} {V : List ℕ} {o o' : List Bool} (di : Dir) (op : Option Bool)
    (hd : ∀ c, delta P (.on (adr p) .fetch) (Transducer.readInput x i) c
      = (.on (adr p') .fetch, c, .stay, di, op))
    (hp : Transducer.moveInput x i di = i') (ho : o ++ op.toList = o') :
    Go P x s M p i V o p' i' V o' := by
  intro f len hg
  refine ⟨f, len, hg, ?_⟩
  have := reach_stay P x s (.on (adr p) .fetch) (.on (adr p') .fetch) i i' f 0 len o o' (f 0) di op
    rfl hg.2.2.2.2.1 hg.2.2.2.2.2 (hd _) hp ho
  rwa [Function.update_eq_self] at this

lemma go_out (hP : P.length < 1024) (p i : ℕ) (V : List ℕ) (o : List Bool) (b : Bool)
    (h : P[p]? = some (.out b)) : Go P x s M p i V o (p+1) i V (o ++ [b]) := by
  obtain ⟨h1, h2⟩ := fetch_eq hP p _ h
  exact Go.ctl .stay (some b) (fun c => by simp only [delta, h1, h2]) rfl rfl

lemma go_jmp (hP : P.length < 1024) (p i t : ℕ) (V : List ℕ) (o : List Bool)
    (h : P[p]? = some (.jmp t)) : Go P x s M p i V o t i V o := by
  obtain ⟨h1, _⟩ := fetch_eq hP p _ h
  exact Go.ctl .stay none (fun c => by simp only [delta, h1]) rfl (by simp)

lemma go_ifbit_true (hP : P.length < 1024) (p i t : ℕ) (V : List ℕ) (o : List Bool)
    (h : P[p]? = some (.ifbit t)) (hr : Transducer.readInput x i = .bit true)
    (hi : i ≤ x.length) : Go P x s M p i V o (p+1) (i+1) V o := by
  obtain ⟨h1, h2⟩ := fetch_eq hP p _ h
  exact Go.ctl .right none (fun c => by simp only [delta, h1, h2, hr])
    (by simp only [Transducer.moveInput]; omega) (by simp)

lemma go_ifbit_false (hP : P.length < 1024) (p i t : ℕ) (V : List ℕ) (o : List Bool)
    (h : P[p]? = some (.ifbit t)) (hr : Transducer.readInput x i ≠ .bit true)
    (hi : i ≤ x.length) : Go P x s M p i V o t (i+1) V o := by
  obtain ⟨h1, _⟩ := fetch_eq hP p _ h
  refine Go.ctl .right none (fun c => ?_) (by simp only [Transducer.moveInput]; omega) (by simp)
  simp only [delta, h1]

lemma go_add (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (p i : ℕ) (V : List ℕ) (o : List Bool)
    (d r : Fin 16) (c : Bool) (h : P[p]? = some (.add d r c)) (v : ℕ)
    (hv : rg V d + rg V r + c.toNat = v) (hvM : v ≤ M) :
    Go P x s M p i V o (p+1) i (V.set d.val v) o := by
  obtain ⟨h1, h2⟩ := fetch_eq hP p _ h
  intro f len hg
  obtain ⟨hl, hb, hdec, hf, hlen, hs⟩ := hg
  have htr : ∀ k j, tr f k j = (rg V k).bits[j]? := fun k j => by unfold tr; rw [hdec]; rfl
  have hm : ∀ j, mk' f j = decide (j = 0) := fun j => by unfold mk'; rw [hdec]; rfl
  have r1 := reach_pure P x s (.on (adr p) .fetch) (.on (adr p) (.addS c)) i f 0 len o o none
    rfl hlen hs (by simp [delta, h1]) (by simp)
  have hsz := addL_length_le (rg V d) (rg V r) c M (by omega)
  obtain ⟨f', i', len', r2, e1, e2, e3, e4, e5, _, e7⟩ :=
    reach_add P x s (adr p) d r c h1 i o _ (rg V d).bits (rg V r).bits c 0 f len rfl
      (fun j => by rw [Nat.zero_add]; exact htr _ _) (fun j => by rw [Nat.zero_add]; exact htr _ _)
      hf hlen hs (by omega)
  have hm' : ∀ j, mk' f' j = decide (j = 0) := fun j => by rw [e4, hm]
  have r3 := reach_back P x s (adr p) (nx (adr p)) i f' len' o e3 hm' i' e2
  rw [h2] at r3 r2
  refine ⟨f', len', ⟨by simpa using hl, ?_, ?_, e1, by omega, e3⟩,
    r1.trans P x s (r2.trans P x s r3)⟩
  · intro k
    rw [rg_set V hl]
    split
    · exact hvM
    · exact hb k
  · intro j
    refine Prod.ext (hm' j) (funext fun k => ?_)
    show tr f' k j = ((rg (V.set d.val v) k).bits)[j]?
    rw [rg_set V hl]
    split
    · next hk =>
      subst hk
      have := e7 j
      rw [Nat.zero_add, addL_bits _ _ _ _ rfl, hv] at this
      exact this
    · next hk => rw [e5 j k hk, htr]

lemma go_clr (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (p i : ℕ) (V : List ℕ) (o : List Bool)
    (d : Fin 16) (h : P[p]? = some (.clr d)) :
    Go P x s M p i V o (p+1) i (V.set d.val 0) o := by
  obtain ⟨h1, h2⟩ := fetch_eq hP p _ h
  intro f len hg
  obtain ⟨hl, hb, hdec, hf, hlen, hs⟩ := hg
  have htr : ∀ k j, tr f k j = (rg V k).bits[j]? := fun k j => by unfold tr; rw [hdec]; rfl
  have hm : ∀ j, mk' f j = decide (j = 0) := fun j => by unfold mk'; rw [hdec]; rfl
  have r1 := reach_pure P x s (.on (adr p) .fetch) (.on (adr p) .clrS) i f 0 len o o none
    rfl hlen hs (by simp [delta, h1]) (by simp)
  have hsz := bits_length_le (rg V d) M (hb d)
  obtain ⟨f', i', len', r2, e1, e2, e3, e4, e5, _, e7⟩ :=
    reach_clr P x s (adr p) d h1 i o (rg V d).bits 0 f len
      (fun j => by rw [Nat.zero_add]; exact htr _ _) hf hlen hs (by omega)
  have hm' : ∀ j, mk' f' j = decide (j = 0) := fun j => by rw [e4, hm]
  have r3 := reach_back P x s (adr p) (nx (adr p)) i f' len' o e3 hm' i' e2
  rw [h2] at r3 r2
  refine ⟨f', len', ⟨by simpa using hl, ?_, ?_, e1, by omega, e3⟩,
    r1.trans P x s (r2.trans P x s r3)⟩
  · intro k
    rw [rg_set V hl]
    split
    · omega
    · exact hb k
  · intro j
    refine Prod.ext (hm' j) (funext fun k => ?_)
    show tr f' k j = ((rg (V.set d.val 0) k).bits)[j]?
    rw [rg_set V hl]
    split
    · next hk =>
      subst hk
      have := e7 j
      rw [Nat.zero_add] at this
      simpa using this
    · next hk => rw [e5 j k hk, htr]

lemma go_jlt (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (p i t : ℕ) (V : List ℕ)
    (o : List Bool) (a b : Fin 16) (h : P[p]? = some (.jlt a b t)) :
    Go P x s M p i V o (if rg V a < rg V b then t else p+1) i V o := by
  obtain ⟨h1, h2⟩ := fetch_eq hP p _ h
  intro f len hg
  have hg' := hg
  obtain ⟨hl, hb, hdec, hf, hlen, hs⟩ := hg
  have htr : ∀ k j, tr f k j = (rg V k).bits[j]? := fun k j => by unfold tr; rw [hdec]; rfl
  have hm : ∀ j, mk' f j = decide (j = 0) := fun j => by unfold mk'; rw [hdec]; rfl
  have r1 := reach_pure P x s (.on (adr p) .fetch) (.on (adr p) (.cmpS false)) i f 0 len o o none
    rfl hlen hs (by simp [delta, h1]) (by simp)
  have hsa := bits_length_le (rg V a) M (hb a)
  have hsb := bits_length_le (rg V b) M (hb b)
  obtain ⟨i', len', r2, e1, e2, e3⟩ :=
    reach_cmp P x s (adr p) a b t h1 i o f _ (rg V a).bits (rg V b).bits false 0 len rfl
      (fun j => by rw [Nat.zero_add]; exact htr _ _) (fun j => by rw [Nat.zero_add]; exact htr _ _)
      hf hlen hs (by omega) (by omega)
  have e : (if cmpL (rg V a).bits (rg V b).bits false then adr t else nx (adr p))
      = adr (if rg V a < rg V b then t else p+1) := by
    rw [cmpL_bits _ _ _ _ rfl, h2]
    by_cases hab : rg V a < rg V b <;> simp [hab]
  rw [e] at r2
  have r3 := reach_back P x s (adr p) (adr (if rg V a < rg V b then t else p+1)) i f len' o e3 hm
    i' e2
  exact ⟨f, len', ⟨hl, hb, hdec, e1, by omega, e3⟩, r1.trans P x s (r2.trans P x s r3)⟩

lemma frame_eq (l : List Bool) : Encoding.frame l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show true :: a :: Encoding.frame t = _
    rw [ih]; rfl

lemma go_pr (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (p i : ℕ) (V : List ℕ) (o : List Bool)
    (k : Fin 16) (h : P[p]? = some (.pr k)) :
    Go P x s M p i V o (p+1) i V (o ++ dbl (encBin (rg V k))) := by
  obtain ⟨h1, h2⟩ := fetch_eq hP p _ h
  intro f len hg
  have hg' := hg
  obtain ⟨hl, hb, hdec, hf, hlen, hs⟩ := hg
  have hm : ∀ j, (dec (f j)).1 = decide (j = 0) := fun j => by rw [hdec]; rfl
  have r1 := reach_pure P x s (.on (adr p) .fetch) (.on (adr p) .prS) i f 0 len o o none
    rfl hlen hs (by simp [delta, h1]) (by simp)
  have hsz := bits_length_le (rg V k) M (hb k)
  have key : ∃ i' len', Reaches P x s (C P (.on (adr p) .prS) i f 0 len o)
        (C P (.on (adr p) (.back (nx (adr p)))) i f i' len' (o ++ dbl (encBin (rg V k)))) ∧
      (∀ j, len' ≤ j → f j = none) ∧ i' < len' ∧ len' ≤ s := by
    by_cases h0 : rg V k = 0
    · have hc : (dec (f 0)).2 k = none := by rw [hdec]; simp [cellOf, h0]
      have hm0 : (dec (f 0)).1 = true := by rw [hm]; rfl
      refine ⟨0, len, ?_, hf, hlen, hs⟩
      have p1 := reach_pure P x s (.on (adr p) .prS) (.on (adr p) (.pa false true)) i f 0
        len o (o ++ [true]) (some true) rfl hlen hs (by simp [delta, h1, hc, hm0]) rfl
      have p2 := reach_pure P x s (.on (adr p) (.pa false true)) (.on (adr p) (.pb false true))
        i f 0 len (o ++ [true]) (o ++ [true, true]) (some true) rfl hlen hs (by simp [delta])
        (by simp)
      have p3 := reach_pure P x s (.on (adr p) (.pb false true)) (.on (adr p) (.pc false true))
        i f 0 len (o ++ [true, true]) (o ++ [true, true, true]) (some true) rfl hlen hs
        (by simp [delta]) (by simp)
      have p4 := reach_pure P x s (.on (adr p) (.pc false true)) (.on (adr p) .pe1)
        i f 0 len (o ++ [true, true, true]) (o ++ [true, true, true, false]) (some false) rfl
        hlen hs (by simp [delta]) (by simp)
      have p5 := reach_pure P x s (.on (adr p) .pe1) (.on (adr p) .pe2)
        i f 0 len (o ++ [true, true, true, false]) (o ++ [true, true, true, false, true])
        (some true) rfl hlen hs (by simp [delta]) (by simp)
      have p6 := reach_pure P x s (.on (adr p) .pe2) (.on (adr p) (.back (nx (adr p))))
        i f 0 len (o ++ [true, true, true, false, true])
        (o ++ dbl (encBin (rg V k))) (some false) rfl hlen hs (by simp [delta])
        (by simp [h0, encBin, SqrtLogSpace.countWord, Encoding.frame, dbl])
      exact p1.trans P x s (p2.trans P x s (p3.trans P x s (p4.trans P x s
        (p5.trans P x s p6))))
    · have henc : encBin (rg V k) = dbl (rg V k).bits ++ [false] := by
        rw [encBin, SqrtLogSpace.countWord, if_neg h0, frame_eq]
      rw [henc]
      exact reach_print P x s (adr p) k h1 i f hm (rg V k).bits 0 len o
        (fun j => by rw [hdec]; simp [cellOf]) (fun _ => bits_ne _ h0) hf hlen hs (by omega)
  obtain ⟨i', len', r2, e1, e2, e3⟩ := key
  have r3 := reach_back P x s (adr p) (nx (adr p)) i f len' (o ++ dbl (encBin (rg V k))) e3 hm i' e2
  rw [h2] at r3 r2
  exact ⟨f, len', ⟨hl, hb, hdec, e1, by omega, e3⟩, r1.trans P x s (r2.trans P x s r3)⟩

/-! ## Structured programs -/
abbrev Code := ℕ → List Instr

def one (i : Instr) : Code := fun _ => [i]

def nil : Code := fun _ => []

def sq (a b : Code) : Code := fun p => a p ++ b (p + (a p).length)

def ite' (a b : Fin 16) (c1 c2 : Code) : Code := fun p =>
  [Instr.jlt a b (p+2), Instr.jmp (p+2+(c1 (p+2)).length+1)] ++ (c1 (p+2)
    ++ ([Instr.jmp (p+2+(c1 (p+2)).length+1 + (c2 (p+2+(c1 (p+2)).length+1)).length)]
      ++ c2 (p+2+(c1 (p+2)).length+1)))

def wh (a b : Fin 16) (c : Code) : Code := fun p =>
  [Instr.jlt a b (p+2), Instr.jmp (p+2+(c (p+2)).length+1)] ++ (c (p+2) ++ [Instr.jmp p])

def scan (k : Fin 16) : Code := fun p => [Instr.ifbit (p+3), Instr.add k 0 true, Instr.jmp p]

def skip : Code := fun p => [Instr.ifbit (p+1)]

variable (P x s M) in
def H (c : Code) (i : ℕ) (V : List ℕ) (i' : ℕ) (V' : List ℕ) (E : List Bool) : Prop :=
  ∀ p, c p <+: P.drop p → ∀ o, Go P x s M p i V o (p + (c p).length) i' V' (o ++ E)

lemma pre_append {a b : List Instr} {p : ℕ} (h : a ++ b <+: P.drop p) :
    a <+: P.drop p ∧ b <+: P.drop (p + a.length) := by
  obtain ⟨t, ht⟩ := h
  constructor
  · exact ⟨b ++ t, by rw [← ht, List.append_assoc]⟩
  · refine ⟨t, ?_⟩
    rw [← List.drop_drop, ← ht, List.append_assoc, List.drop_left]

lemma pre_cons {a : Instr} {b : List Instr} {p : ℕ} (h : a :: b <+: P.drop p) :
    P[p]? = some a ∧ b <+: P.drop (p+1) := by
  have h' : [a] ++ b <+: P.drop p := h
  obtain ⟨⟨t, ht⟩, h2⟩ := pre_append h'
  refine ⟨?_, h2⟩
  have : (P.drop p)[0]? = some a := by rw [← ht]; rfl
  rwa [List.getElem?_drop, Nat.add_zero] at this

lemma H.sq {c1 c2 : Code} {i i1 i2 : ℕ} {V V1 V2 : List ℕ} {E1 E2 : List Bool}
    (h1 : H P x s M c1 i V i1 V1 E1) (h2 : H P x s M c2 i1 V1 i2 V2 E2) :
    H P x s M (PartT.sq c1 c2) i V i2 V2 (E1 ++ E2) := by
  intro p hp o
  obtain ⟨p1, p2⟩ := pre_append hp
  have g1 := h1 p p1 o
  have g2 := h2 _ p2 (o ++ E1)
  have e : p + (PartT.sq c1 c2 p).length = p + (c1 p).length + (c2 (p + (c1 p).length)).length := by
    simp [PartT.sq, Nat.add_assoc]
  rw [e, ← List.append_assoc]
  exact g1.trans g2

lemma H.nil (i : ℕ) (V : List ℕ) (hl : V.length = 16) : H P x s M PartT.nil i V i V [] := by
  intro p _ o
  have := hl
  simp only [PartT.nil, List.length_nil, Nat.add_zero, List.append_nil]
  exact Go.refl _ _ _ _

lemma H.out (hP : P.length < 1024) (b : Bool) (i : ℕ) (V : List ℕ) :
    H P x s M (one (.out b)) i V i V [b] := by
  intro p hp o
  exact go_out hP p i V o b (pre_cons hp).1

lemma H.add (hP : P.length < 1024) (hM : M.size + 1 ≤ s) {i : ℕ} {V : List ℕ}
    (d r : Fin 16) (c : Bool) (v : ℕ) (hv : rg V d + rg V r + c.toNat = v) (hvM : v ≤ M) :
    H P x s M (one (.add d r c)) i V i (V.set d.val v) [] := by
  intro p hp o
  rw [List.append_nil]
  exact go_add hP hM p i V o d r c (pre_cons hp).1 v hv hvM

lemma H.clr (hP : P.length < 1024) (hM : M.size + 1 ≤ s) {i : ℕ} {V : List ℕ} (d : Fin 16) :
    H P x s M (one (.clr d)) i V i (V.set d.val 0) [] := by
  intro p hp o
  rw [List.append_nil]
  exact go_clr hP hM p i V o d (pre_cons hp).1

lemma H.pr (hP : P.length < 1024) (hM : M.size + 1 ≤ s) {i : ℕ} {V : List ℕ} (k : Fin 16)
    (v : ℕ) (hv : rg V k = v) :
    H P x s M (one (.pr k)) i V i V (dbl (encBin v)) := by
  intro p hp o
  subst hv
  exact go_pr hP hM p i V o k (pre_cons hp).1

/-- `d := d + 1`, using the zero register. -/
def inc (d : Fin 16) : Code := one (.add d 0 true)

/-- `d := r` (for `d ≠ r`). -/
def cset (d r : Fin 16) : Code := PartT.sq (one (.clr d)) (one (.add d r false))

lemma H.inc (hP : P.length < 1024) (hM : M.size + 1 ≤ s) {i : ℕ} {V : List ℕ} (d : Fin 16)
    (v : ℕ) (h0 : rg V 0 = 0) (hv : rg V d + 1 = v) (hvM : v ≤ M) :
    H P x s M (PartT.inc d) i V i (V.set d.val v) [] :=
  H.add hP hM d 0 true v (by rw [h0]; simpa using hv) hvM

lemma H.cset (hP : P.length < 1024) (hM : M.size + 1 ≤ s) {i : ℕ} {V : List ℕ} (d r : Fin 16)
    (v : ℕ) (hl : V.length = 16) (hdr : r ≠ d) (hv : rg V r = v) (hvM : v ≤ M) :
    H P x s M (PartT.cset d r) i V i (V.set d.val v) [] := by
  have h := H.sq (H.clr (x := x) (i := i) (V := V) hP hM d)
    (H.add (x := x) (i := i) (V := V.set d.val 0) hP hM d r false v
      (by rw [rg_set V hl, rg_set V hl, if_pos rfl, if_neg hdr, hv]; simp) hvM)
  rw [List.set_set] at h
  exact h

def lits : List Bool → Code
  | [] => PartT.nil
  | b :: t => PartT.sq (one (.out b)) (lits t)

lemma H.lits (hP : P.length < 1024) (i : ℕ) (V : List ℕ) (hl : V.length = 16) (l : List Bool) :
    H P x s M (PartT.lits l) i V i V l := by
  induction l with
  | nil => exact H.nil i V hl
  | cons b t ih => exact H.sq (H.out hP b i V) ih

def gate (m : Bool) (a b : Fin 16) : Code :=
  PartT.sq (PartT.lits (true :: dbl (encBin (if m then 1 else 0))))
    (PartT.sq (one (.pr a)) (PartT.sq (one (.pr b)) (one (.out false))))

def gateOut (g : Gate) : List Bool := true :: Encoding.frame (encGate g)

lemma dbl_append (l m : List Bool) : dbl (l ++ m) = dbl l ++ dbl m := by
  simp [dbl]

def G (m : Bool) (a b : ℕ) : Gate := if m then .mul a b else .add a b

lemma gateOut_G (m : Bool) (a b : ℕ) : gateOut (G m a b)
    = (true :: dbl (encBin (if m then 1 else 0)))
        ++ (dbl (encBin a) ++ (dbl (encBin b) ++ [false])) := by
  cases m <;>
  · simp only [G, gateOut, encGate, Bool.false_eq_true, if_false, if_true]
    rw [frame_eq]
    simp [dbl_append]

lemma H.gate (hP : P.length < 1024) (hM : M.size + 1 ≤ s) {i : ℕ} {V : List ℕ} (m : Bool)
    (a b : Fin 16) (va vb : ℕ) (hl : V.length = 16) (ha : rg V a = va) (hb : rg V b = vb) :
    H P x s M (PartT.gate m a b) i V i V (gateOut (G m va vb)) := by
  rw [gateOut_G]
  exact H.sq (H.lits hP i V hl _) (H.sq (H.pr hP hM a va ha)
    (H.sq (H.pr hP hM b vb hb) (H.out hP false i V)))

lemma H.wh (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (a b : Fin 16) (c : Code) (i : ℕ)
    (V : ℕ → List ℕ) (E : ℕ → List Bool) (N : ℕ) (V0 V1 : List ℕ) (E0 : List Bool)
    (h0 : V0 = V 0) (h1 : V N = V1) (hE : (List.range' 0 N).flatMap E = E0)
    (hlt : ∀ k, k < N → rg (V k) a < rg (V k) b)
    (hge : ¬ rg (V N) a < rg (V N) b)
    (hbody : ∀ k, k < N → H P x s M c i (V k) i (V (k+1)) (E k)) :
    H P x s M (PartT.wh a b c) i V0 i V1 E0 := by
  subst h0 h1 hE
  intro p hp o
  have hp' : Instr.jlt a b (p+2) :: Instr.jmp (p+2+(c (p+2)).length+1)
      :: (c (p+2) ++ [Instr.jmp p]) <+: P.drop p := hp
  obtain ⟨i1, hp1⟩ := pre_cons hp'
  obtain ⟨i2, hp2⟩ := pre_cons hp1
  obtain ⟨hc, hp3⟩ := pre_append hp2
  obtain ⟨i3, _⟩ := pre_cons hp3
  have elen : p + (PartT.wh a b c p).length = p+2+(c (p+2)).length+1 := by
    simp [PartT.wh]; omega
  rw [elen]
  have loop : ∀ d k, d + k = N → ∀ o, Go P x s M p i (V k) o (p+2+(c (p+2)).length+1) i (V N)
      (o ++ (List.range' k d).flatMap E) := by
    intro d
    induction d with
    | zero =>
      intro k hk o
      obtain rfl : k = N := by omega
      have j1 := go_jlt (x := x) hP hM p i (p+2) (V k) o a b i1
      rw [if_neg hge] at j1
      have j2 := go_jmp (x := x) (s := s) (M := M) hP (p+1) i _ (V k) o i2
      simpa using j1.trans j2
    | succ d ih =>
      intro k hk o
      have j1 := go_jlt (x := x) hP hM p i (p+2) (V k) o a b i1
      rw [if_pos (hlt k (by omega))] at j1
      have j2 := hbody k (by omega) (p+2) hc o
      have j3 := go_jmp (x := x) (s := s) (M := M) hP (p+1+1+(c (p+2)).length) i p (V (k+1))
        (o ++ E k) i3
      rw [show p+1+1+(c (p+2)).length = p+2+(c (p+2)).length by omega] at j3
      have j4 := ih (k+1) (by omega) (o ++ E k)
      rw [List.range'_succ, List.flatMap_cons, ← List.append_assoc]
      exact j1.trans (j2.trans (j3.trans j4))
  exact loop N 0 (by omega) o

lemma H.ite (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (a b : Fin 16) (c1 c2 : Code)
    (i i' : ℕ) (V V' : List ℕ) (E : List Bool)
    (h1 : rg V a < rg V b → H P x s M c1 i V i' V' E)
    (h2 : ¬ rg V a < rg V b → H P x s M c2 i V i' V' E) :
    H P x s M (ite' a b c1 c2) i V i' V' E := by
  intro p hp o
  have hp' : Instr.jlt a b (p+2) :: Instr.jmp (p+2+(c1 (p+2)).length+1)
      :: (c1 (p+2) ++ (Instr.jmp (p+2+(c1 (p+2)).length+1
          + (c2 (p+2+(c1 (p+2)).length+1)).length) :: c2 (p+2+(c1 (p+2)).length+1)))
      <+: P.drop p := hp
  obtain ⟨i1, hp1⟩ := pre_cons hp'
  obtain ⟨i2, hp2⟩ := pre_cons hp1
  obtain ⟨hc1, hp3⟩ := pre_append hp2
  obtain ⟨i3, hc2⟩ := pre_cons hp3
  have elen : p + (ite' a b c1 c2 p).length
      = p+2+(c1 (p+2)).length+1 + (c2 (p+2+(c1 (p+2)).length+1)).length := by
    simp [ite']; omega
  rw [elen]
  have j1 := go_jlt (x := x) hP hM p i (p+2) V o a b i1
  by_cases h : rg V a < rg V b
  · rw [if_pos h] at j1
    have j2 := h1 h (p+2) hc1 o
    have j3 := go_jmp (x := x) (s := s) (M := M) hP (p+1+1+(c1 (p+2)).length) i' _ V' (o ++ E) i3
    rw [show p+1+1+(c1 (p+2)).length = p+2+(c1 (p+2)).length by omega] at j3
    exact j1.trans (j2.trans j3)
  · rw [if_neg h] at j1
    have j2 := go_jmp (x := x) (s := s) (M := M) hP (p+1) i _ V o i2
    have e : p+1+1+(c1 (p+2)).length+1 = p+2+(c1 (p+2)).length+1 := by omega
    rw [e] at hc2
    have j3 := h2 h _ hc2 o
    exact j1.trans (j2.trans j3)

lemma H.scan (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (k : Fin 16) (i d i' : ℕ)
    (V V' : List ℕ) (hl : V.length = 16) (h0 : rg V 0 = 0) (hk : k ≠ 0)
    (hr : ∀ j, j < d → Transducer.readInput x (i+j) = .bit true)
    (hf : Transducer.readInput x (i+d) ≠ .bit true) (hlen : i + d ≤ x.length)
    (hi' : i + d + 1 = i') (hV' : V.set k.val (rg V k + d) = V') (hb : rg V k + d ≤ M) :
    H P x s M (PartT.scan k) i V i' V' [] := by
  subst hi' hV'
  intro p hp o
  have hp' : Instr.ifbit (p+3) :: Instr.add k 0 true :: Instr.jmp p :: [] <+: P.drop p := hp
  obtain ⟨i1, hp1⟩ := pre_cons hp'
  obtain ⟨i2, hp2⟩ := pre_cons hp1
  obtain ⟨i3, _⟩ := pre_cons hp2
  rw [List.append_nil]
  show Go P x s M p i V o (p+3) _ _ o
  have loop : ∀ d (i : ℕ) (V : List ℕ), V.length = 16 → rg V 0 = 0 →
      (∀ j, j < d → Transducer.readInput x (i+j) = .bit true) →
      Transducer.readInput x (i+d) ≠ .bit true → i + d ≤ x.length → rg V k + d ≤ M →
      Go P x s M p i V o (p+3) (i+d+1) (V.set k.val (rg V k + d)) o := by
    intro d
    induction d with
    | zero =>
      intro i V hl h0 _ hf hlen _
      have e : V.set k.val (rg V k + 0) = V := by
        have : k.val < V.length := by omega
        rw [Nat.add_zero]
        unfold rg
        rw [List.getD_eq_getElem _ _ this, List.set_getElem_self]
      rw [e]
      exact go_ifbit_false hP p i (p+3) V o i1 hf (by omega)
    | succ d ih =>
      intro i V hl h0 hr hf hlen hb
      have j1 := go_ifbit_true (s := s) (M := M) hP p i (p+3) V o i1
        (by simpa using hr 0 (by omega)) (by omega)
      have j2 := go_add (x := x) hP hM (p+1) (i+1) V o k 0 true i2 (rg V k + 1)
        (by rw [h0]; simp) (by omega)
      have j3 := go_jmp (x := x) (s := s) (M := M) hP (p+1+1) (i+1) p (V.set k.val (rg V k + 1)) o i3
      have j4 := ih (i+1) (V.set k.val (rg V k + 1)) (by simpa using hl)
        (by rw [rg_set V hl, if_neg (Ne.symm hk)]; exact h0)
        (fun j hj => by
          rw [show i+1+j = i+(j+1) by omega]; exact hr _ (by omega))
        (by rw [show i+1+d = i+(d+1) by omega]; exact hf) (by omega)
        (by rw [rg_set V hl, if_pos rfl]; omega)
      rw [rg_set V hl, if_pos rfl, List.set_set,
        show rg V k + 1 + d = rg V k + (d+1) by omega,
        show i+1+d+1 = i+(d+1)+1 by omega] at j4
      exact j1.trans (j2.trans (j3.trans j4))
  exact loop d i V hl h0 hr hf hlen hb

lemma H.skip (hP : P.length < 1024) (i : ℕ) (V : List ℕ) (hi : i ≤ x.length) :
    H P x s M PartT.skip i V (i+1) V [] := by
  intro p hp o
  have h := (pre_cons (a := .ifbit (p+1)) (b := []) hp).1
  rw [List.append_nil]
  show Go P x s M p i V o (p+1) (i+1) V o
  by_cases hr : Transducer.readInput x i = .bit true
  · exact go_ifbit_true hP p i _ V o h hr hi
  · exact go_ifbit_false hP p i _ V o h hr hi

/-! ## The program -/
def ztBody : Code :=
  sq (gate true 11 11) <| sq (inc 11) <| sq (cset 6 11) <| sq (inc 6) <| sq (gate true 11 6) <|
  sq (inc 11) <| sq (inc 12) (one (.clr 6))

def zt (z : Fin 16) : Code :=
  sq (one (.clr 12)) <| sq (inc 12) <| sq (gate false z 4) <| sq (gate false z 4) <|
  sq (wh 12 5 ztBody) <| sq (inc 11) (gate false 11 3)

def modStep : Code :=
  ite' 7 14 (sq (one (.clr 10)) (cset 9 8)) nil

def row : Code :=
  sq (gate false 8 9) <| sq (gate true 8 8) <| sq (cset 11 13) <| sq (inc 11) <|
  sq (gate false 11 8) <| sq (inc 11) <| sq (inc 11) <| sq (zt 13) <|
  sq (cset 15 11) <| sq (inc 15) <| sq (cset 14 13) <| sq (inc 14) <| sq (inc 14) <|
  sq (inc 11) <| sq (inc 11) <| sq (zt 14) <| sq (inc 11) <| sq (gate true 15 11) <|
  sq (cset 13 11) <| sq (inc 13) <| sq (inc 13) <| sq (one (.clr 11)) <| sq (one (.clr 12)) <|
  sq (one (.clr 14)) <| sq (one (.clr 15)) <| sq (inc 8) <| sq (inc 10) <| sq (cset 14 10) <|
  sq (inc 14) <| sq modStep (one (.clr 14))

def sec3Body : Code := sq (gate false 10 4) <| sq (one (.add 10 9 false)) (inc 8)

def sec4Body : Code :=
  sq (cset 14 11) <| sq (inc 14) <| sq (gate true 11 14) <| sq (inc 11) <| sq (inc 11) <|
  sq (inc 8) (one (.clr 14))

def sec5Body : Code :=
  sq (gate false 8 10) <| sq (one (.add 8 7 false)) <| sq (one (.add 10 7 false))
    (one (.add 14 7 false))

def sec6Body : Code :=
  sq (cset 9 11) <| sq (inc 9) <| sq (gate true 11 9) <| sq (inc 11) <| sq (inc 11) <|
  sq (one (.add 14 7 false)) (one (.clr 9))

def fin : Code :=
  sq (gate false 11 3) <| sq (inc 11) <| sq (gate true 15 11) <| sq (inc 11) <|
  sq (one (.out false)) <| sq (one (.out true)) <| sq (one (.pr 11)) <|
  sq (one (.out false)) (one (.out false))

def sec6 : Code :=
  sq (cset 11 15) <| sq (inc 11) <| sq (cset 14 7) <| sq (one (.add 14 7 false)) <|
  sq (one (.clr 9)) <| sq (wh 14 12 sec6Body) fin

def sec5 : Code :=
  sq (one (.clr 12)) <| sq (one (.add 12 1 false)) <| sq (inc 12) <| sq (one (.clr 8)) <|
  sq (one (.clr 10)) <| sq (one (.add 10 2 false)) <| sq (cset 14 7) <|
  sq (wh 14 12 sec5Body) sec6

def sec4 : Code :=
  sq (one (.clr 8)) <| sq (inc 8) <| sq (cset 11 13) <| sq (wh 8 1 sec4Body) <|
  sq (cset 15 11) sec5

def sec3 : Code :=
  sq (one (.clr 9)) <| sq (one (.add 9 5 false)) <| sq (one (.add 9 9 false)) <|
  sq (one (.add 9 9 false)) <| sq (inc 9) <| sq (inc 9) <| sq (inc 9) <| sq (inc 9) <|
  sq (inc 9) <| sq (one (.clr 10)) <| sq (one (.add 10 3 false)) <| sq (inc 10) <|
  sq (inc 10) <| sq (one (.add 10 9 false)) <| sq (inc 9) <| sq (one (.clr 8)) <|
  sq (wh 8 1 sec3Body) sec4

def big : Code :=
  sq (one (.clr 14)) <| sq (one (.add 3 1 false)) <| sq (one (.add 3 2 false)) <|
  sq (one (.add 4 3 false)) <| sq (inc 4) <| sq (lits (gateOut (.const true))) <|
  sq (lits (gateOut (.const false))) <| sq (one (.add 13 3 false)) <| sq (inc 13) <|
  sq (inc 13) <| sq (wh 8 1 row) sec3

def triv : Code := sq (one (.out false)) (one (.out false))

def logBody : Code := sq (inc 5) (one (.add 6 6 false))

def main : Code :=
  sq skip <| sq (scan 1) <| sq (scan 2) <| sq (cset 14 1) <| sq (inc 14) <| sq (inc 6) <|
  sq (inc 6) <| sq (wh 6 14 logBody) <| sq (one (.clr 14)) <| sq (one (.clr 6)) <|
  sq (one (.add 7 5 false)) <| sq (one (.add 7 7 false)) <| sq (one (.add 7 7 false)) <|
  sq (one (.add 7 7 false)) <| sq (one (.add 7 7 false)) <| sq (one (.add 7 7 false)) <|
  sq (one (.add 7 7 false)) <| sq (inc 14) <|
  ite' 1 7 triv (ite' 5 14 triv big)

lemma main_length : (main 0).length < 1024 := by
  decide +kernel

/-! ## Correctness of the pieces -/
def R (n B e p i h m c t b x u : ℕ) : List ℕ :=
  [0, n, B, n+B, n+B+1, e, p, 64*e, i, h, m, c, t, b, x, u]

def Gs (l : List Gate) : List Bool := l.flatMap gateOut

lemma Gs_append (l m : List Gate) : Gs (l ++ m) = Gs l ++ Gs m := by
  simp [Gs]

lemma Gs_flatMap {α : Type} (l : List α) (f : α → List Gate) :
    Gs (l.flatMap f) = l.flatMap (fun a => Gs (f a)) := by
  simp [Gs, List.flatMap_assoc]

lemma Gs_map {α : Type} (l : List α) (f : α → Gate) :
    Gs (l.map f) = l.flatMap (fun a => gateOut (f a)) := by
  simp [Gs, List.flatMap_map]

/-- The bound on all register values. -/
def W (n B e : ℕ) : ℕ := n * (4*e+6) + 200 * n + 4 * B + 200

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable (P : List Instr)
variable (x : List Bool)
variable (s : ℕ)
variable (M : ℕ)
variable {P x s M}
variable {n B e : ℕ} {x' : List Bool} (hP : P.length < 1024) (hM : M.size + 1 ≤ s)
include hP hM
/-- `ev` discharges a register equation, `bd` a bound. -/
lemma zt_spec (hW : W n B e ≤ M) (he : 1 ≤ e) (henn : e ≤ n) (z : Fin 16)
    (pos i h m s0 t b x u zv : ℕ)
    (hz1 : rg (R n B e 0 i h m s0 1 b x u) z = zv)
    (hs0 : s0 + 2 * e ≤ W n B e) :
    H P x' s M (zt z) pos (R n B e 0 i h m s0 t b x u) pos (R n B e 0 i h m (s0+2*e-1) e b x u)
      (Gs (zeroTest e (n+B) zv s0)) := by
  unfold W at hs0 hW
  have es : s0 + 2*e - 1 = s0 + 2*(e-1) + 1 := by omega
  have eout : Gs (zeroTest e (n+B) zv s0)
      = gateOut (G false zv (n+B+1)) ++ (gateOut (G false zv (n+B+1)) ++
        ((List.range' 0 (e-1)).flatMap (fun k => gateOut (G true (s0+2*k) (s0+2*k)) ++
          gateOut (G true (s0+2*k+1) (s0+2*k+2))) ++ gateOut (G false (s0+2*e-1) (n+B)))) := by
    simp [zeroTest, Gs, G, List.range_eq_range', List.flatMap_assoc]
  rw [eout]
  refine H.sq (E1 := []) (H.clr hP hM 12) ?_
  refine H.sq (E1 := []) (H.inc hP hM 12 1 rfl rfl (by omega)) ?_
  refine H.sq (H.gate hP hM false z 4 zv (n+B+1) rfl hz1 rfl) ?_
  refine H.sq (H.gate hP hM false z 4 zv (n+B+1) rfl hz1 rfl) ?_
  refine H.sq (H.wh hP hM 12 5 ztBody pos (fun k => R n B e 0 i h m (s0+2*k) (1+k) b x u)
    (fun k => gateOut (G true (s0+2*k) (s0+2*k)) ++ gateOut (G true (s0+2*k+1) (s0+2*k+2)))
    (e-1) _ (R n B e 0 i h m (s0+2*(e-1)) e b x u) _ rfl
    (by simp [show 1+(e-1) = e by omega]) rfl
    (fun k hk => by show 1+k < e; omega) (by show ¬ (1+(e-1) < e); omega) ?_) ?_
  · intro k hk
    have er : R n B e 0 i h m (s0+2*(k+1)) (1+(k+1)) b x u
        = R n B e 0 i h m (s0+2*k+1+1) (1+k+1) b x u := by
      rw [show s0+2*(k+1) = s0+2*k+1+1 by omega, show 1+(k+1) = 1+k+1 by omega]
    have ee : gateOut (G true (s0+2*k) (s0+2*k)) ++ gateOut (G true (s0+2*k+1) (s0+2*k+2))
        = gateOut (G true (s0+2*k) (s0+2*k)) ++
          (gateOut (G true (s0+2*k+1) (s0+2*k+1+1)) ++ []) := by
      rw [List.append_nil]
    rw [er, ee]
    refine H.sq (H.gate hP hM true 11 11 (s0+2*k) (s0+2*k) rfl rfl rfl) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (s0+2*k+1) rfl rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.cset hP hM 6 11 (s0+2*k+1) rfl (by decide) rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.inc hP hM 6 (s0+2*k+1+1) rfl rfl (by omega)) ?_
    refine H.sq (H.gate hP hM true 11 6 (s0+2*k+1) (s0+2*k+1+1) rfl rfl rfl) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (s0+2*k+1+1) rfl rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.inc hP hM 12 (1+k+1) rfl rfl (by omega)) ?_
    exact H.clr hP hM 6
  · refine H.sq (E1 := []) (H.inc hP hM 11 (s0+2*e-1) rfl (by rw [es]; rfl) (by omega)) ?_
    exact H.gate hP hM false 11 3 (s0+2*e-1) (n+B) rfl rfl rfl

lemma mod_spec (r0 r1 r2 r3 r4 r5 r6 β i h m r11 r12 r13 r15 pos h' m' : ℕ)
    (hβ : β ≤ M) (hi : i ≤ M) (hm : m ≤ β)
    (hc : (m < β ∧ h' = h ∧ m' = m) ∨ (m = β ∧ h' = i ∧ m' = 0)) :
    H P x' s M modStep pos
      [r0, r1, r2, r3, r4, r5, r6, β, i, h, m, r11, r12, r13, m+1, r15] pos
      [r0, r1, r2, r3, r4, r5, r6, β, i, h', m', r11, r12, r13, m+1, r15] [] := by
  refine H.ite hP hM 7 14 _ _ pos pos _ _ _ (fun hlt => ?_) (fun hge => ?_)
  · have hlt' : β < m+1 := hlt
    rcases hc with ⟨h1, _, _⟩ | ⟨_, h2, h3⟩
    · omega
    rw [h2, h3]
    refine H.sq (E1 := []) (E2 := []) (H.clr hP hM 10) ?_
    exact H.cset hP hM 9 8 i rfl (by decide) rfl hi
  · have hge' : ¬ β < m+1 := hge
    rcases hc with ⟨_, h2, h3⟩ | ⟨h1, _, _⟩
    · rw [h2, h3]
      exact H.nil _ _ rfl
    · omega

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
lemma row_spec (hW : W n B e ≤ M) (he : 1 ≤ e) (hβ : 64 * e ≤ n) (pos k : ℕ) (hk : k < n) :
    H P x' s M row pos
      (R n B e 0 k (64*e*(k/(64*e))) (k%(64*e)) 0 0 (n+B+2+k*(4*e+6)) 0 0) pos
      (R n B e 0 (k+1) (64*e*((k+1)/(64*e))) ((k+1)%(64*e)) 0 0 (n+B+2+(k+1)*(4*e+6)) 0 0)
      (Gs (gadget e (64*e) (n+B) k (n+B+2+k*(4*e+6)))) := by
  have henn : e ≤ n := by omega
  have hW' := hW
  unfold W at hW'
  have hkg : k*(4*e+6) + (4*e+6) ≤ n*(4*e+6) := by
    have := Nat.mul_le_mul_right (4*e+6) (show k+1 ≤ n by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hsucc : (k+1)*(4*e+6) = k*(4*e+6) + (4*e+6) := by rw [Nat.add_mul, Nat.one_mul]
  rw [hsucc]
  obtain ⟨g, hg⟩ : ∃ g, k*(4*e+6) = g := ⟨_, rfl⟩
  rw [hg] at hkg ⊢
  obtain ⟨b, hb⟩ : ∃ b, n+B+2+g = b := ⟨_, rfl⟩
  rw [hb]
  have hhk : 64*e*(k/(64*e)) ≤ k := Nat.mul_div_le k (64*e)
  have hmlt : k%(64*e) < 64*e := Nat.mod_lt _ (by omega)
  have hdm : 64*e*(k/(64*e)) + k%(64*e) = k := Nat.div_add_mod k (64*e)
  obtain ⟨h, hh⟩ : ∃ h, 64*e*(k/(64*e)) = h := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, k%(64*e) = m := ⟨_, rfl⟩
  rw [hh] at hhk hdm ⊢
  rw [hm] at hmlt hdm ⊢
  obtain ⟨h', hh'⟩ : ∃ h', 64*e*((k+1)/(64*e)) = h' := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', (k+1)%(64*e) = m' := ⟨_, rfl⟩
  rw [hh', hm']
  have eout : Gs (gadget e (64*e) (n+B) k b)
      = gateOut (G false k h) ++ (gateOut (G true k k) ++ (gateOut (G false (b+1) k) ++
        (Gs (zeroTest e (n+B) b (b+1+1+1)) ++
        (Gs (zeroTest e (n+B) (b+1+1) (b+1+1+1+2*e-1+1+1)) ++
        (gateOut (G true (b+1+1+1+2*e-1+1) (b+1+1+1+2*e-1+1+1+2*e-1+1)) ++ []))))) := by
    have e1 : b+1+1+1 = b+3 := by omega
    have e2 : b+1+1 = b+2 := by omega
    have e3 : b+1+1+1+2*e-1+1+1 = b+4+2*e := by omega
    have e4 : b+1+1+1+2*e-1+1 = b+3+2*e := by omega
    have e5 : b+1+1+1+2*e-1+1+1+2*e-1+1 = b+4+4*e := by omega
    rw [e5, e3, e4, e1, e2]
    simp only [gadget, Gs_append, hh]
    simp [Gs, G]
  rw [eout]
  refine H.sq (H.gate hP hM false 8 9 k h rfl rfl rfl) ?_
  refine H.sq (H.gate hP hM true 8 8 k k rfl rfl rfl) ?_
  refine H.sq (E1 := []) (H.cset hP hM 11 13 b rfl (by decide) rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 11 (b+1) rfl rfl (by omega)) ?_
  refine H.sq (H.gate hP hM false 11 8 (b+1) k rfl rfl rfl) ?_
  refine H.sq (E1 := []) (H.inc hP hM 11 (b+1+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 11 (b+1+1+1) rfl rfl (by omega)) ?_
  refine H.sq (zt_spec hP hM hW he henn 13 pos k h m (b+1+1+1) 0 b 0 0 b rfl
    (by unfold W; omega)) ?_
  refine H.sq (E1 := []) (H.cset hP hM 15 11 (b+1+1+1+2*e-1) rfl (by decide) rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 15 (b+1+1+1+2*e-1+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.cset hP hM 14 13 b rfl (by decide) rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 14 (b+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 14 (b+1+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 11 (b+1+1+1+2*e-1+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 11 (b+1+1+1+2*e-1+1+1) rfl rfl (by omega)) ?_
  refine H.sq (zt_spec hP hM hW he henn 14 pos k h m (b+1+1+1+2*e-1+1+1) e b (b+1+1)
    (b+1+1+1+2*e-1+1) (b+1+1) rfl (by unfold W; omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 11 (b+1+1+1+2*e-1+1+1+2*e-1+1) rfl rfl (by omega)) ?_
  refine H.sq (H.gate hP hM true 15 11 (b+1+1+1+2*e-1+1) (b+1+1+1+2*e-1+1+1+2*e-1+1)
    rfl rfl rfl) ?_
  refine H.sq (E1 := []) (H.cset hP hM 13 11 (b+1+1+1+2*e-1+1+1+2*e-1+1) rfl (by decide) rfl
    (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 13 (b+1+1+1+2*e-1+1+1+2*e-1+1+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 13 (n+B+2+(g+(4*e+6))) rfl
    (by show b+1+1+1+2*e-1+1+1+2*e-1+1+1+1 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.clr hP hM 11) ?_
  refine H.sq (E1 := []) (H.clr hP hM 12) ?_
  refine H.sq (E1 := []) (H.clr hP hM 14) ?_
  refine H.sq (E1 := []) (H.clr hP hM 15) ?_
  refine H.sq (E1 := []) (H.inc hP hM 8 (k+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 10 (m+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.cset hP hM 14 10 (m+1) rfl (by decide) rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 14 (m+1+1) rfl rfl (by omega)) ?_
  have hk1 : k + 1 = (m+1) + 64*e*(k/(64*e)) := by rw [hh]; omega
  have hcase : (m+1 < 64*e ∧ h' = h ∧ m' = m+1) ∨ (m+1 = 64*e ∧ h' = k+1 ∧ m' = 0) := by
    rcases Nat.lt_or_ge (m+1) (64*e) with hc | hc
    · have e1 : m' = m+1 := by
        rw [← hm', hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      have e2 : h' = h := by
        have := Nat.div_add_mod (k+1) (64*e)
        omega
      exact Or.inl ⟨hc, e2, e1⟩
    · have hm1 : m + 1 = 64*e := by omega
      have e1 : m' = 0 := by
        rw [← hm', hk1, Nat.add_mul_mod_self_left, hm1, Nat.mod_self]
      have e2 : h' = k+1 := by
        have := Nat.div_add_mod (k+1) (64*e)
        omega
      exact Or.inr ⟨hm1, e2, e1⟩
  refine H.sq (E1 := []) (E2 := []) (mod_spec hP hM 0 n B (n+B) (n+B+1) e 0 (64*e) (k+1) h (m+1)
    0 0 (n+B+2+(g+(4*e+6))) 0 pos h' m' (by omega) (by omega) (by omega) hcase) ?_
  exact H.clr hP hM 14

/-- The output of everything after the row loop. -/
def tail3 (n B e : ℕ) : List Bool :=
  (List.range' 0 n).flatMap (fun i => gateOut (G false
    (n+B+2+i*(4*e+6)+(4*e+6-1)) (n+B+1)))

def L1 (n B e : ℕ) : ℕ := n+B+2+n*(4*e+6)

def tail4 (n B e : ℕ) : List Bool :=
  (List.range' 0 (n-1)).flatMap (fun j => gateOut (G true (L1 n B e+2*j) (L1 n B e+2*j+1)))

def tail5 (n B e : ℕ) : List Bool :=
  (List.range' 0 (n/(64*e))).flatMap (fun j => gateOut (G false (j*(64*e)) (B+j*(64*e))))

def L2 (n B e : ℕ) : ℕ := L1 n B e + 2 * (n-1) + 1

def tail6 (n B e : ℕ) : List Bool :=
  (List.range' 0 (n/(64*e)-1)).flatMap
    (fun j => gateOut (G true (L2 n B e+2*j) (L2 n B e+2*j+1)))

def tailF (n B e : ℕ) : List Bool :=
  gateOut (G false (L2 n B e + 2*(n/(64*e)-1)) (n+B)) ++
    (gateOut (G true (L1 n B e + 2*(n-1)) (L2 n B e + 2*(n/(64*e)-1)+1)) ++
      ([false] ++ ([true] ++ (dbl (encBin (L2 n B e + 2*(n/(64*e)-1)+1+1)) ++
        ([false] ++ [false])))))

set_option linter.unusedVariables false in
lemma sec6_spec (hW : W n B e ≤ M) (he : 1 ≤ e) (hβ : 64 * e ≤ n) (pos i m b x h : ℕ)
    (hx : x ≤ M) :
    ∃ V, H P x' s M sec6 pos (R n B e 0 i h m (L1 n B e + 2*(n-1)) (n+1) b x
        (L1 n B e + 2*(n-1))) pos V (tail6 n B e ++ tailF n B e) := by
  have hW' := hW
  unfold W at hW'
  obtain ⟨β, hβe⟩ : ∃ β, 64*e = β := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, n/β = r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := hr ▸ (Nat.one_le_div_iff (by omega)).2 (hβe ▸ hβ)
  have hrβ : r * β ≤ n := hr ▸ Nat.div_mul_le_self n β
  have hrn : r ≤ n := hr ▸ Nat.div_le_self _ _
  have hL1 : L1 n B e = n+B+2+n*(4*e+6) := rfl
  have hL2' : L2 n B e = L1 n B e + 2*(n-1) + 1 := rfl
  obtain ⟨u, hu⟩ : ∃ u, L1 n B e + 2*(n-1) = u := ⟨_, rfl⟩
  rw [hu]
  have hmono : ∀ k, k + 2 ≤ r → (k+2)*β ≤ n := fun k hk =>
    (Nat.mul_le_mul_right β hk).trans hrβ
  have hL2 : L2 n B e = u + 1 := by omega
  have ef : tail6 n B e = (List.range' 0 (r-1)).flatMap
      (fun j => gateOut (G true (L2 n B e+2*j) (L2 n B e+2*j+1))) := by
    rw [tail6, hβe, hr]
  have eF : tailF n B e = gateOut (G false (L2 n B e + 2*(r-1)) (n+B)) ++
      (gateOut (G true u (L2 n B e + 2*(r-1)+1)) ++
        ([false] ++ ([true] ++ (dbl (encBin (L2 n B e + 2*(r-1)+1+1)) ++
          ([false] ++ [false]))))) := by
    rw [tailF, hβe, hr, hu]
  rw [ef, eF]
  refine ⟨R n B e 0 i 0 m (L2 n B e + 2*(r-1)+1+1) (n+1) b ((r-1+2)*β) u, ?_⟩
  refine H.sq (E1 := []) (H.cset hP hM 11 15 u rfl (by decide) rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 11 (L2 n B e) rfl (by show u+1 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.cset hP hM 14 7 β rfl (by decide) hβe (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 14 7 false (2*β) (by rw [← hβe]; show 64*e+64*e+0 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.clr hP hM 9) ?_
  refine H.sq (H.wh hP hM 14 12 sec6Body pos
    (fun k => R n B e 0 i 0 m (L2 n B e + 2*k) (n+1) b ((k+2)*β) u)
    (fun j => gateOut (G true (L2 n B e+2*j) (L2 n B e+2*j+1)))
    (r-1) _ (R n B e 0 i 0 m (L2 n B e + 2*(r-1)) (n+1) b ((r-1+2)*β) u) _ rfl rfl rfl
    (fun k hk => by
      have := hmono k (by omega)
      show (k+2)*β < n+1
      omega)
    (by
      show ¬ ((r-1+2)*β < n+1)
      have h1 : n < (r+1)*β := by
        have := Nat.lt_div_mul_add (a := n) (b := β) (by omega)
        rw [Nat.add_mul, Nat.one_mul]; rw [hr] at this; exact this
      rw [show r-1+2 = r+1 by omega]
      omega) ?_) ?_
  · intro k hk
    have h2 := hmono k (by omega)
    have hk3 : (k+1+2)*β = (k+2)*β+β := by
      rw [show k+1+2 = (k+2)+1 by omega, Nat.add_mul, Nat.one_mul]
    have er : R n B e 0 i 0 m (L2 n B e + 2*(k+1)) (n+1) b ((k+1+2)*β) u
        = R n B e 0 i 0 m (L2 n B e+2*k+1+1) (n+1) b ((k+2)*β+β) u := by
      rw [hk3, show L2 n B e + 2*(k+1) = L2 n B e+2*k+1+1 by omega]
    have ee : gateOut (G true (L2 n B e+2*k) (L2 n B e+2*k+1))
        = gateOut (G true (L2 n B e+2*k) (L2 n B e+2*k+1)) ++ [] := by rw [List.append_nil]
    rw [er, ee]
    refine H.sq (E1 := []) (H.cset hP hM 9 11 (L2 n B e+2*k) rfl (by decide) rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.inc hP hM 9 (L2 n B e+2*k+1) rfl rfl (by omega)) ?_
    refine H.sq (H.gate hP hM true 11 9 (L2 n B e+2*k) (L2 n B e+2*k+1) rfl rfl rfl) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (L2 n B e+2*k+1) rfl rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (L2 n B e+2*k+1+1) rfl rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.add hP hM 14 7 false ((k+2)*β+β) (by rw [← hβe]; rfl) (by omega)) ?_
    exact H.clr hP hM 9
  · set c := L2 n B e + 2*(r-1) with hc
    refine H.sq (H.gate hP hM false 11 3 c (n+B) rfl rfl rfl) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (c+1) rfl rfl (by omega)) ?_
    refine H.sq (H.gate hP hM true 15 11 u (c+1) rfl rfl rfl) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (c+1+1) rfl rfl (by omega)) ?_
    refine H.sq (H.out hP false _ _) ?_
    refine H.sq (H.out hP true _ _) ?_
    refine H.sq (H.pr hP hM 11 (c+1+1) rfl) ?_
    exact H.sq (H.out hP false _ _) (H.out hP false _ _)

lemma sec5_spec (hW : W n B e ≤ M) (he : 1 ≤ e) (hβ : 64 * e ≤ n) (pos i m b x h t : ℕ) :
    ∃ V, H P x' s M sec5 pos (R n B e 0 i h m (L1 n B e + 2*(n-1)) t b x
        (L1 n B e + 2*(n-1))) pos V (tail5 n B e ++ (tail6 n B e ++ tailF n B e)) := by
  have hW' := hW
  unfold W at hW'
  obtain ⟨β, hβe⟩ : ∃ β, 64*e = β := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, n/β = r := ⟨_, rfl⟩
  have hrβ : r * β ≤ n := hr ▸ Nat.div_mul_le_self n β
  have hmono : ∀ k, k + 1 ≤ r → (k+1)*β ≤ n := fun k hk =>
    (Nat.mul_le_mul_right β hk).trans hrβ
  obtain ⟨V, h6⟩ : ∃ V, H P x' s M sec6 pos (R n B e 0 (r*β) h (B+r*β)
      (L1 n B e + 2*(n-1)) (n+1) b ((r+1)*β) (L1 n B e + 2*(n-1))) pos V
      (tail6 n B e ++ tailF n B e) := sec6_spec (x' := x') hP hM hW he hβ pos (r*β) (B+r*β) b ((r+1)*β) h
    (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have ef : tail5 n B e = (List.range' 0 r).flatMap
      (fun j => gateOut (G false (j*β) (B+j*β))) := by
    rw [tail5, hβe, hr]
  rw [ef]
  obtain ⟨u, hu⟩ : ∃ u, L1 n B e + 2*(n-1) = u := ⟨_, rfl⟩
  rw [hu] at h6 ⊢
  refine ⟨V, ?_⟩
  refine H.sq (E1 := []) (H.clr hP hM 12) ?_
  refine H.sq (E1 := []) (H.add hP hM 12 1 false n (by show 0+n+0 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 12 (n+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.clr hP hM 8) ?_
  refine H.sq (E1 := []) (H.clr hP hM 10) ?_
  refine H.sq (E1 := []) (H.add hP hM 10 2 false B (by show 0+B+0 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.cset hP hM 14 7 β rfl (by decide) hβe (by omega)) ?_
  refine H.sq (H.wh hP hM 14 12 sec5Body pos
    (fun k => R n B e 0 (k*β) h (B+k*β) u (n+1) b ((k+1)*β) u)
    (fun j => gateOut (G false (j*β) (B+j*β)))
    r _ (R n B e 0 (r*β) h (B+r*β) u (n+1) b ((r+1)*β) u) _
    (by simp [R]) rfl rfl
    (fun k hk => by
      have := hmono k (by omega)
      show (k+1)*β < n+1
      omega)
    (by
      show ¬ ((r+1)*β < n+1)
      have h1 : n < (r+1)*β := by
        have := Nat.lt_div_mul_add (a := n) (b := β) (by omega)
        rw [Nat.add_mul, Nat.one_mul]; rw [hr] at this; exact this
      omega) ?_) h6
  intro k hk
  have h2 := hmono k (by omega)
  have a1 : (k+1)*β = k*β+β := by rw [Nat.add_mul, Nat.one_mul]
  have a2 : (k+1+1)*β = (k+1)*β+β := by rw [Nat.add_mul (k+1), Nat.one_mul]
  have er : R n B e 0 ((k+1)*β) h (B+(k+1)*β) u (n+1) b ((k+1+1)*β) u
      = R n B e 0 (k*β+β) h (B+k*β+β) u (n+1) b ((k+1)*β+β) u := by
    rw [a2, show B+(k+1)*β = B+k*β+β by omega, a1]
  have ee : gateOut (G false (k*β) (B+k*β)) = gateOut (G false (k*β) (B+k*β)) ++ [] := by
    rw [List.append_nil]
  rw [er, ee]
  refine H.sq (H.gate hP hM false 8 10 (k*β) (B+k*β) rfl rfl rfl) ?_
  refine H.sq (E1 := []) (H.add hP hM 8 7 false (k*β+β) (by rw [← hβe]; rfl) (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 10 7 false (B+k*β+β) (by rw [← hβe]; rfl) (by omega)) ?_
  exact H.add hP hM 14 7 false ((k+1)*β+β) (by rw [← hβe]; rfl) (by omega)

lemma sec4_spec (hW : W n B e ≤ M) (he : 1 ≤ e) (hβ : 64 * e ≤ n) (pos i m c x h t u : ℕ) :
    ∃ V, H P x' s M sec4 pos (R n B e 0 i h m c t (L1 n B e) 0 u) pos V
      (tail4 n B e ++ (tail5 n B e ++ (tail6 n B e ++ tailF n B e))) := by
  have _ := x
  have hW' := hW
  unfold W at hW'
  have hn : 1 ≤ n := by omega
  have hL1 : L1 n B e = n+B+2+n*(4*e+6) := rfl
  obtain ⟨V, h5⟩ := sec5_spec (x' := x') hP hM hW he hβ pos (1+(n-1)) m (L1 n B e) 0 h t
  refine ⟨V, ?_⟩
  refine H.sq (E1 := []) (H.clr hP hM 8) ?_
  refine H.sq (E1 := []) (H.inc hP hM 8 1 rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.cset hP hM 11 13 (L1 n B e) rfl (by decide) rfl (by omega)) ?_
  refine H.sq (H.wh hP hM 8 1 sec4Body pos
    (fun k => R n B e 0 (1+k) h m (L1 n B e+2*k) t (L1 n B e) 0 u)
    (fun j => gateOut (G true (L1 n B e+2*j) (L1 n B e+2*j+1)))
    (n-1) _ (R n B e 0 (1+(n-1)) h m (L1 n B e+2*(n-1)) t (L1 n B e) 0 u) _ rfl rfl rfl
    (fun k hk => by show 1+k < n; omega) (by show ¬ (1+(n-1) < n); omega) ?_) ?_
  · intro k hk
    have er : R n B e 0 (1+(k+1)) h m (L1 n B e+2*(k+1)) t (L1 n B e) 0 u
        = R n B e 0 (1+k+1) h m (L1 n B e+2*k+1+1) t (L1 n B e) 0 u := by
      rw [show 1+(k+1) = 1+k+1 by omega,
        show L1 n B e+2*(k+1) = L1 n B e+2*k+1+1 by omega]
    have ee : gateOut (G true (L1 n B e+2*k) (L1 n B e+2*k+1))
        = gateOut (G true (L1 n B e+2*k) (L1 n B e+2*k+1)) ++ [] := by rw [List.append_nil]
    rw [er, ee]
    refine H.sq (E1 := []) (H.cset hP hM 14 11 (L1 n B e+2*k) rfl (by decide) rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.inc hP hM 14 (L1 n B e+2*k+1) rfl rfl (by omega)) ?_
    refine H.sq (H.gate hP hM true 11 14 (L1 n B e+2*k) (L1 n B e+2*k+1) rfl rfl rfl) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (L1 n B e+2*k+1) rfl rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.inc hP hM 11 (L1 n B e+2*k+1+1) rfl rfl (by omega)) ?_
    refine H.sq (E1 := []) (H.inc hP hM 8 (1+k+1) rfl rfl (by omega)) ?_
    exact H.clr hP hM 14
  · refine H.sq (E1 := []) (H.cset hP hM 15 11 (L1 n B e+2*(n-1)) rfl (by decide) rfl
      (by omega)) ?_
    exact h5

lemma sec3_spec (hW : W n B e ≤ M) (he : 1 ≤ e) (hβ : 64 * e ≤ n) (pos i m h : ℕ) :
    ∃ V, H P x' s M sec3 pos (R n B e 0 i h m 0 0 (L1 n B e) 0 0) pos V
      (tail3 n B e ++ (tail4 n B e ++ (tail5 n B e ++ (tail6 n B e ++ tailF n B e)))) := by
  have hW' := hW
  unfold W at hW'
  have henn : e ≤ n := by omega
  obtain ⟨g, hg⟩ : ∃ g, 4*e+6 = g := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, n+B+2+(g-1) = y := ⟨_, rfl⟩
  have hng : n*(4*e+6) = n*g := by rw [hg]
  have ef : tail3 n B e = (List.range' 0 n).flatMap
      (fun i => gateOut (G false (n+B+2+i*g+(g-1)) (n+B+1))) := by
    rw [tail3, hg]
  rw [ef]
  obtain ⟨V, h4⟩ := sec4_spec (x' := x') hP hM hW he hβ pos n (y+n*g) 0 0 g 0 0
  refine ⟨V, ?_⟩
  refine H.sq (E1 := []) (H.clr hP hM 9) ?_
  refine H.sq (E1 := []) (H.add hP hM 9 5 false e (by simp [rg, R]) (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 9 9 false (2*e) (by simp [rg, R]; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 9 9 false (4*e) (by simp [rg, R]; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 9 (4*e+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 9 (4*e+2) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 9 (4*e+3) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 9 (4*e+4) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 9 (g-1) rfl (by simp [rg, R]; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.clr hP hM 10) ?_
  refine H.sq (E1 := []) (H.add hP hM 10 3 false (n+B) (by simp [rg, R])
    (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 10 (n+B+1) (by simp [rg, R]) (by simp [rg, R]) (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 10 (n+B+2) (by simp [rg, R]) (by simp [rg, R]) (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 10 9 false y (by simp [rg, R]; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 9 g rfl (by simp [rg, R]; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.clr hP hM 8) ?_
  have hmono : ∀ k, k + 1 ≤ n → k*g + g ≤ n*g := fun k hk => by
    have := Nat.mul_le_mul_right g hk
    rwa [Nat.add_mul, Nat.one_mul] at this
  refine H.sq (H.wh hP hM 8 1 sec3Body pos
    (fun k => R n B e 0 k g (y+k*g) 0 0 (L1 n B e) 0 0)
    (fun j => gateOut (G false (n+B+2+j*g+(g-1)) (n+B+1)))
    n _ (R n B e 0 n g (y+n*g) 0 0 (L1 n B e) 0 0) _
    (by simp [R]) rfl rfl
    (fun k hk => hk) (by show ¬ n < n; omega) ?_) h4
  intro k hk
  have h2 := hmono k (by omega)
  have a1 : y+(k+1)*g = y+k*g+g := by rw [Nat.add_mul, Nat.one_mul]; omega
  have er : R n B e 0 (k+1) g (y+(k+1)*g) 0 0 (L1 n B e) 0 0
      = R n B e 0 (k+1) g (y+k*g+g) 0 0 (L1 n B e) 0 0 := by rw [a1]
  have ee : gateOut (G false (n+B+2+k*g+(g-1)) (n+B+1))
      = gateOut (G false (y+k*g) (n+B+1)) ++ [] := by
    rw [List.append_nil, show n+B+2+k*g+(g-1) = y+k*g by omega]
  rw [er, ee]
  refine H.sq (H.gate hP hM false 10 4 (y+k*g) (n+B+1) rfl rfl rfl) ?_
  refine H.sq (E1 := []) (H.add hP hM 10 9 false (y+k*g+g) rfl (by omega)) ?_
  exact H.inc hP hM 8 (k+1) rfl rfl (by omega)

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable (P : List Instr)
variable (x : List Bool)
variable (s : ℕ)
variable (M : ℕ)
variable {P x s M}
lemma output_eq (n B e0 : ℕ) (he : Nat.log 2 n = e0) (h2 : ¬ n < 2) (hβ : ¬ n < 64 * e0)
    (he1 : 1 ≤ e0) :
    encCircuit (circ n B)
      = gateOut (.const true) ++ (gateOut (.const false) ++
        ((List.range' 0 n).flatMap (fun i =>
          Gs (gadget e0 (64*e0) (n+B) i (n+B+2+i*(4*e0+6)))) ++
        (tail3 n B e0 ++ (tail4 n B e0 ++ (tail5 n B e0 ++ (tail6 n B e0 ++ tailF n B e0)))))) := by
  have henc : ∀ l : List Gate, Encoding.encodeList encGate l = Gs l ++ [false] := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [Encoding.encodeList, ih, Gs, gateOut]
  have hr1 : 1 ≤ n/(64*e0) := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have hn : 1 ≤ n := by omega
  have eL2 : n+B+2+n*(4*e0+6) + 2*n - 1 = L2 n B e0 := by
    unfold L2 L1; omega
  have f1 : L2 n B e0 + 2*(n/(64*e0)) - 2 = L2 n B e0 + 2*(n/(64*e0)-1) := by omega
  have f2 : n+B+2+n*(4*e0+6) + 2*n - 2 = L1 n B e0 + 2*(n-1) := by unfold L1; omega
  have f3 : L2 n B e0 + 2*(n/(64*e0)) - 1 = L2 n B e0 + 2*(n/(64*e0)-1)+1 := by omega
  have f4 : L2 n B e0 + 2*(n/(64*e0)) = L2 n B e0 + 2*(n/(64*e0)-1)+1+1 := by omega
  have hc : ¬ (n < 2 ∨ n < 64 * e0) := by omega
  unfold encCircuit circ
  simp only [he, if_neg hc]
  rw [eL2, f1, f2, f3, f4, henc]
  simp only [Encoding.encodeList, frame_eq (encBin _)]
  simp only [Gs_append, Gs_flatMap, Gs_map, ← List.range_eq_range', tail3, tail4, tail5, tail6,
    tailF, L1]
  simp [Gs, G, List.append_assoc]

lemma len_x (n B : ℕ) : (implShape n B).length = n + B + 2 := by
  simp [implShape, Encoding.encodeNat]
  omega

lemma read_n (n B p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ n) :
    Transducer.readInput (implShape n B) p = .bit true := by
  have : (implShape n B)[p-1]? = some true := by
    unfold implShape Encoding.encodeNat
    rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, if_pos (by omega)]
  simp [Transducer.readInput, show p ≠ 0 by omega, this]

lemma read_n0 (n B : ℕ) : Transducer.readInput (implShape n B) (n+1) = .bit false := by
  have : (implShape n B)[n]? = some false := by
    unfold implShape Encoding.encodeNat
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  simp [Transducer.readInput, this]

lemma read_B (n B p : ℕ) (h1 : n + 2 ≤ p) (h2 : p ≤ n + B + 1) :
    Transducer.readInput (implShape n B) p = .bit true := by
  have : (implShape n B)[p-1]? = some true := by
    unfold implShape Encoding.encodeNat
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, if_pos (by simp; omega)]
  simp [Transducer.readInput, show p ≠ 0 by omega, this]

lemma read_B0 (n B : ℕ) : Transducer.readInput (implShape n B) (n+B+2) = .bit false := by
  have : (implShape n B)[n+B+1]? = some false := by
    unfold implShape Encoding.encodeNat
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp
  simp [Transducer.readInput, this]

lemma big_spec (hP : P.length < 1024) (hM : M.size + 1 ≤ s) (n B e pos : ℕ)
    (hW : W n B e ≤ M) (he : 1 ≤ e) (hβ : 64 * e ≤ n) :
    ∃ V, H P x s M big pos [0, n, B, 0, 0, e, 0, 64*e, 0, 0, 0, 0, 0, 0, 1, 0] pos V
      (gateOut (.const true) ++ (gateOut (.const false) ++
        ((List.range' 0 n).flatMap (fun i =>
          Gs (gadget e (64*e) (n+B) i (n+B+2+i*(4*e+6)))) ++
        (tail3 n B e ++ (tail4 n B e ++ (tail5 n B e ++ (tail6 n B e ++ tailF n B e))))))) := by
  have hW' := hW
  unfold W at hW'
  obtain ⟨V, h3⟩ := sec3_spec (x' := x) hP hM hW he hβ pos n (n%(64*e)) (64*e*(n/(64*e)))
  refine ⟨V, ?_⟩
  refine H.sq (E1 := []) (H.clr hP hM 14) ?_
  refine H.sq (E1 := []) (H.add hP hM 3 1 false n (by show 0+n+0 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 3 2 false (n+B) rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 4 3 false (n+B) (by show 0+(n+B)+0 = _; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 4 (n+B+1) rfl rfl (by omega)) ?_
  refine H.sq (H.lits hP _ _ rfl _) ?_
  refine H.sq (H.lits hP _ _ rfl _) ?_
  refine H.sq (E1 := []) (H.add hP hM 13 3 false (n+B) (by show 0+(n+B)+0 = _; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 13 (n+B+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 13 (n+B+2) rfl rfl (by omega)) ?_
  refine H.sq (H.wh hP hM 8 1 row pos
    (fun k => R n B e 0 k (64*e*(k/(64*e))) (k%(64*e)) 0 0 (n+B+2+k*(4*e+6)) 0 0)
    (fun i => Gs (gadget e (64*e) (n+B) i (n+B+2+i*(4*e+6))))
    n _ (R n B e 0 n (64*e*(n/(64*e))) (n%(64*e)) 0 0 (L1 n B e) 0 0) _
    (by simp [R]) rfl rfl
    (fun k hk => hk) (by show ¬ n < n; omega)
    (fun k hk => row_spec hP hM hW he hβ pos k hk)) h3

lemma main_spec (n B s M : ℕ) (hM : M.size + 1 ≤ s) (hMW : W n B (Nat.log 2 n) ≤ M) :
    ∃ pos V, H (main 0) (implShape n B) s M main 0 (List.replicate 16 0) pos V
      (encCircuit (circ n B)) := by
  have hP := main_length
  generalize hPdef : main 0 = P at hP ⊢
  clear hPdef
  obtain ⟨e, he⟩ : ∃ e, Nat.log 2 n = e := ⟨_, rfl⟩
  rw [he] at hMW
  have hW' := hMW
  unfold W at hW'
  have hen : e ≤ n := he ▸ Nat.log_le_self 2 n
  obtain ⟨x, hx⟩ : ∃ x, implShape n B = x := ⟨_, rfl⟩
  rw [hx]
  have hxl : x.length = n+B+2 := hx ▸ len_x n B
  have hpow : ∀ k, k < e → 2^(k+1) ≤ n := fun k hk => by
    have h0 : n ≠ 0 := by
      intro h
      rw [h] at he
      simp at he
      omega
    exact (Nat.pow_le_pow_right (by omega) (show k+1 ≤ e by omega)).trans
      (he ▸ Nat.pow_log_le_self 2 h0)
  have hpowe : 2^(e+1) ≤ 2*n+2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have : e = 0 := by rw [← he, h]; simp
      rw [this, h]; simp
    · have := Nat.pow_log_le_self 2 (x := n) (by omega)
      rw [he] at this
      rw [pow_succ]; omega
  have hlt : n < 2^(e+1) := he ▸ Nat.lt_pow_succ_log_self (by omega) _
  have key : ∃ pos V, H P x s M (ite' 1 7 triv (ite' 5 14 triv big)) (n+B+3)
      [0, n, B, 0, 0, e, 0, 64*e, 0, 0, 0, 0, 0, 0, 1, 0] pos V (encCircuit (circ n B)) := by
    have htriv : (n < 2 ∨ n < 64*e) → ∀ V : List ℕ, H P x s M triv (n+B+3) V (n+B+3) V
        (encCircuit (circ n B)) := by
      intro h V
      have : encCircuit (circ n B) = [false] ++ [false] := by
        have hc : circ n B = ⟨[], []⟩ := by
          unfold circ
          simp only [he, if_pos h]
        rw [hc]; rfl
      rw [this]
      exact H.sq (H.out hP false _ _) (H.out hP false _ _)
    by_cases h1 : n < 64*e
    · exact ⟨_, _, H.ite hP hM 1 7 _ _ _ _ _ _ _ (fun _ => htriv (Or.inr h1) _)
        (fun h => absurd (show n < 64*e from h1) h)⟩
    by_cases h2 : e < 1
    · have hn2 : n < 2 := by
        have : e = 0 := by omega
        rw [this] at hlt
        simpa using hlt
      refine ⟨_, _, H.ite hP hM 1 7 _ _ _ _ _ _ _ (fun h => absurd (show n < 64*e from h) h1)
        (fun _ => H.ite hP hM 5 14 _ _ _ _ _ _ _ (fun _ => htriv (Or.inl hn2) _)
          (fun h => absurd (show e < 1 from h2) h))⟩
    have he1 : 1 ≤ e := by omega
    have hn2 : ¬ n < 2 := by omega
    obtain ⟨V, hb⟩ := big_spec (x := x) hP hM n B e (n+B+3) hMW he1 (by omega)
    rw [output_eq n B e he hn2 h1 he1]
    refine ⟨n+B+3, V, H.ite hP hM 1 7 _ _ _ _ _ _ _ (fun h => absurd (show n < 64*e from h) h1)
      (fun _ => H.ite hP hM 5 14 _ _ _ _ _ _ _ (fun h => absurd (show e < 1 from h) h2)
        (fun _ => hb))⟩
  obtain ⟨pos, V, key⟩ := key
  refine ⟨pos, V, ?_⟩
  unfold main
  refine H.sq (E1 := []) (H.skip hP 0 _ (by omega)) ?_
  refine H.sq (E1 := []) (H.scan hP hM 1 1 n (n+2) _ [0, n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    rfl rfl (by decide)
    (fun j hj => hx ▸ read_n n B (1+j) (by omega) (by omega))
    (by rw [show 1+n = n+1 by omega, ← hx, read_n0]; simp) (by omega) (by omega)
    (by show List.set (List.replicate 16 0) 1 (0+n) = _; rw [Nat.zero_add]; rfl)
    (by show 0+n ≤ M; omega)) ?_
  refine H.sq (E1 := []) (H.scan hP hM 2 (n+2) B (n+B+3) _
    [0, n, B, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl rfl (by decide)
    (fun j hj => hx ▸ read_B n B (n+2+j) (by omega) (by omega))
    (by rw [show n+2+B = n+B+2 by omega, ← hx, read_B0]; simp) (by omega) (by omega)
    (by show List.set _ 2 (0+B) = _; rw [Nat.zero_add]; rfl)
    (by show 0+B ≤ M; omega)) ?_
  refine H.sq (E1 := []) (H.cset hP hM 14 1 n rfl (by decide) rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 14 (n+1) rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 6 1 rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 6 2 rfl rfl (by omega)) ?_
  refine H.sq (E1 := []) (H.wh hP hM 6 14 logBody (n+B+3)
    (fun k => [0, n, B, 0, 0, k, 2^(k+1), 0, 0, 0, 0, 0, 0, 0, n+1, 0]) (fun _ => []) e _
    [0, n, B, 0, 0, e, 2^(e+1), 0, 0, 0, 0, 0, 0, 0, n+1, 0] [] rfl rfl (by simp)
    (fun k hk => by
      have := hpow k hk
      show 2^(k+1) < n+1
      omega)
    (by show ¬ 2^(e+1) < n+1; omega) ?_) ?_
  · intro k hk
    have h2 := hpow k hk
    have a1 : 2^(k+1+1) = 2^(k+1) + 2^(k+1) := by rw [pow_succ]; omega
    have er : ([0, n, B, 0, 0, k+1, 2^(k+1+1), 0, 0, 0, 0, 0, 0, 0, n+1, 0] : List ℕ)
        = [0, n, B, 0, 0, k+1, 2^(k+1)+2^(k+1), 0, 0, 0, 0, 0, 0, 0, n+1, 0] := by rw [a1]
    rw [er]
    refine H.sq (E1 := []) (E2 := []) (H.inc hP hM 5 (k+1) rfl rfl (by omega)) ?_
    exact H.add hP hM 6 6 false (2^(k+1)+2^(k+1)) rfl (by omega)
  refine H.sq (E1 := []) (H.clr hP hM 14) ?_
  refine H.sq (E1 := []) (H.clr hP hM 6) ?_
  refine H.sq (E1 := []) (H.add hP hM 7 5 false e (by show 0+e+0 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 7 7 false (2*e) (by show e+e+0 = _; omega) (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 7 7 false (4*e) (by show 2*e+2*e+0 = _; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 7 7 false (8*e) (by show 4*e+4*e+0 = _; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 7 7 false (16*e) (by show 8*e+8*e+0 = _; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 7 7 false (32*e) (by show 16*e+16*e+0 = _; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.add hP hM 7 7 false (64*e) (by show 32*e+32*e+0 = _; omega)
    (by omega)) ?_
  refine H.sq (E1 := []) (H.inc hP hM 14 1 rfl rfl (by omega)) ?_
  exact key

/-- A log-space transducer generates `circ`. -/
theorem uniform_circ :
    ∃ (T : Transducer) (c : ℕ), ∀ n B : ℕ,
      T.ComputesWithin (implShape n B) (encCircuit (circ n B)) (c * (Nat.log 2 (n + B + 2) + 1)) := by
  refine ⟨PartT.T (main 0), 12, fun n B => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, 12 * (Nat.log 2 (n + B + 2) + 1) = s := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, 100 * (n + B + 2)^2 = M := ⟨_, rfl⟩
  rw [hs]
  have hM : M.size + 1 ≤ s := by
    have h1 : M.size ≤ 2 * Nat.log 2 (n+B+2) + 9 := by
      rw [Nat.size_le]
      have h2 : n+B+2 < 2 ^ (Nat.log 2 (n+B+2) + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have h3 : 2 ^ (2 * Nat.log 2 (n+B+2) + 9) = 128 * (2 ^ (Nat.log 2 (n+B+2) + 1))^2 := by
        rw [← pow_mul, show 2 * Nat.log 2 (n+B+2) + 9 = (Nat.log 2 (n+B+2) + 1) * 2 + 7 by omega,
          pow_add]
        ring
      have h4 := Nat.pow_le_pow_left h2.le 2
      rw [h3, ← hMdef]
      have : 0 < (n+B+2)^2 := Nat.pow_pos (by omega)
      omega
    omega
  have hs1 : 1 ≤ s := by omega
  have hMW : W n B (Nat.log 2 n) ≤ M := by
    have hen : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have h1 : n * (4 * Nat.log 2 n + 6) ≤ n * (4 * n + 6) := Nat.mul_le_mul_left _ (by omega)
    unfold W
    rw [← hMdef]
    nlinarith
  obtain ⟨pos, V, go⟩ := main_spec n B s M hM hMW
  have hinit : (PartT.T (main 0)).init = C (main 0) .start 0 (fun _ => none) 0 1 [] := rfl
  set f0 : ℕ → Option Cell :=
    Function.update (fun _ => none) 0 (some (true, fun _ => none)) with hf0
  have r0 : Reaches (main 0) (implShape n B) s (PartT.T (main 0)).init
      (C (main 0) (.on (adr 0) .fetch) 0 f0 0 1 []) := by
    rw [hinit]
    exact reach_stay (main 0) _ s _ _ 0 0 (fun _ => none) 0 1 [] [] _ .stay none rfl (by omega) hs1
      rfl rfl rfl
  have g0 : Good s M (List.replicate 16 0) f0 1 := by
    have hv : ∀ k : Fin 16, rg (List.replicate 16 0) k = 0 := fun k => by
      unfold rg
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    refine ⟨rfl, fun k => by rw [hv]; omega, fun j => ?_, fun j hj => ?_, by omega, hs1⟩
    · by_cases h : j = 0
      · subst h
        simp [hf0, dec, cellOf, hv, -List.reduceReplicate]
      · rw [hf0, Function.update_of_ne h]
        simp [dec, cellOf, h, hv, -List.reduceReplicate]
    · rw [hf0, Function.update_of_ne (by omega)]
  have go' := go 0 (by simp) []
  obtain ⟨f, len, g, r⟩ := go' f0 1 g0
  rw [Nat.zero_add, List.nil_append] at r
  have hend : Reaches (main 0) (implShape n B) s
      (C (main 0) (.on (adr (main 0).length) .fetch) pos f 0 len (encCircuit (circ n B)))
      (C (main 0) .halt pos f 0 len (encCircuit (circ n B))) := by
    refine reach_pure (main 0) _ s _ _ pos f 0 len _ _ none rfl g.2.2.2.2.1 g.2.2.2.2.2 ?_
      (by simp)
    have e : (adr (main 0).length).val = (main 0).length :=
      Nat.mod_eq_of_lt main_length
    have : (main 0)[(adr (main 0).length).val]? = none := by
      rw [e]; exact List.getElem?_eq_none le_rfl
    simp only [delta, this]
  obtain ⟨t, et, st⟩ := (r0.trans _ _ _ r).trans _ _ _ hend
  have hhalt : ∀ u, ((PartT.T (main 0)).step (implShape n B))^[u]
      (C (main 0) .halt pos f 0 len (encCircuit (circ n B)))
      = C (main 0) .halt pos f 0 len (encCircuit (circ n B)) := by
    intro u
    exact Function.iterate_fixed rfl u
  refine ⟨⟨t, ?_, ?_⟩, fun u => ?_⟩
  · unfold Transducer.run
    rw [et]; rfl
  · unfold Transducer.run
    rw [et]; rfl
  · unfold Transducer.run
    rcases le_or_gt u t with h | h
    · exact st u h
    · obtain ⟨d, rfl⟩ : ∃ d, u = d + t := ⟨u - t, by omega⟩
      rw [Function.iterate_add_apply, et, hhalt, C_space _ _ _ _ _ _ _ g.2.2.2.2.1]
      exact g.2.2.2.2.2

end DoublyEffIP.D4.PartT
end

section
set_option autoImplicit false
open TreeEdgeRankPC
namespace DoublyEffIP.D4
open DoublyEffIP DoublyEffIP.Supplement
alias uniform_circ := DoublyEffIP.D4.PartT.uniform_circ

end DoublyEffIP.D4
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
/-! ### Copied from the Theorem 7 disproof: codes, determinism, blindness, folds -/
/-! ### Self-delimiting codes -/
lemma frame_prefix : ∀ (a b r s : List Bool), Encoding.frame a ++ r = Encoding.frame b ++ s →
    a = b ∧ r = s := by
  intro a
  induction a with
  | nil =>
    intro b r s h
    cases b with
    | nil => simpa [Encoding.frame] using h
    | cons y ys => simp [Encoding.frame] at h
  | cons x xs ih =>
    intro b r s h
    cases b with
    | nil => simp [Encoding.frame] at h
    | cons y ys =>
      have h' : x = y ∧ Encoding.frame xs ++ r = Encoding.frame ys ++ s := by
        simpa [Encoding.frame] using h
      obtain ⟨h1, h2⟩ := ih _ _ _ h'.2
      exact ⟨by rw [h'.1, h1], h2⟩

lemma toNat_bits (n : ℕ) : BinaryArithmetic.toNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [BinaryArithmetic.toNat]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    simp only [BinaryArithmetic.toNat, ih, Nat.bit_val, BinaryArithmetic.bitVal]
    cases b <;> simp <;> omega

lemma toNat_countWord (n : ℕ) : BinaryArithmetic.toNat (countWord n) = n := by
  unfold countWord
  split
  · next h => simp [h, BinaryArithmetic.toNat, BinaryArithmetic.bitVal]
  · exact toNat_bits n

lemma encBin_prefix (m n : ℕ) (r s : List Bool) (h : encBin m ++ r = encBin n ++ s) :
    m = n ∧ r = s := by
  obtain ⟨h1, h2⟩ := frame_prefix _ _ _ _ h
  refine ⟨?_, h2⟩
  have := congrArg BinaryArithmetic.toNat h1
  rwa [toNat_countWord, toNat_countWord] at this

lemma encGate_inj (g g' : Gate) (h : encGate g = encGate g') : g = g' := by
  have key : ∀ (m n : ℕ) (r s : List Bool), encBin m ++ r = encBin n ++ s → m = n ∧ r = s :=
    encBin_prefix
  cases g with
  | add i j =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      obtain ⟨-, h⟩ := key _ _ _ _ h
      obtain ⟨hi, h⟩ := key _ _ _ _ h
      have hj := key j j' [] [] (by rw [h])
      rw [hi, hj.1]
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | const b =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | gen =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 0 3 _ [] (by rw [h, List.append_nil])).1 (by decide)
  | mul i j =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      obtain ⟨-, h⟩ := key _ _ _ _ h
      obtain ⟨hi, h⟩ := key _ _ _ _ h
      have hj := key j j' [] [] (by rw [h])
      rw [hi, hj.1]
    | const b =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | gen =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 1 3 _ [] (by rw [h, List.append_nil])).1 (by decide)
  | const b =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | const b' =>
      simp only [encGate] at h
      obtain ⟨-, h⟩ := key _ _ _ _ h
      simp only [List.cons.injEq, and_true] at h
      rw [h]
    | gen =>
      simp only [encGate] at h
      exact absurd (key 2 3 _ [] (by rw [h, List.append_nil])).1 (by decide)
  | gen =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 3 0 [] _ (by rw [← h, List.append_nil])).1 (by decide)
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 3 1 [] _ (by rw [← h, List.append_nil])).1 (by decide)
    | const b' =>
      simp only [encGate] at h
      exact absurd (key 3 2 [] _ (by rw [← h, List.append_nil])).1 (by decide)
    | gen => rfl

lemma encodeList_prefix {α : Type*} (enc : α → List Bool)
    (henc : ∀ a b, enc a = enc b → a = b) : ∀ (l l' : List α) (r s : List Bool),
    Encoding.encodeList enc l ++ r = Encoding.encodeList enc l' ++ s → l = l' ∧ r = s := by
  intro l
  induction l with
  | nil =>
    intro l' r s h
    cases l' with
    | nil => simpa [Encoding.encodeList] using h
    | cons y ys => simp [Encoding.encodeList] at h
  | cons x xs ih =>
    intro l' r s h
    cases l' with
    | nil => simp [Encoding.encodeList] at h
    | cons y ys =>
      simp only [Encoding.encodeList, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨h1, h2⟩ := frame_prefix _ _ _ _ h
      obtain ⟨h3, h4⟩ := ih _ _ _ h2
      exact ⟨by rw [henc _ _ h1, h3], h4⟩

lemma encCircuit_inj (C C' : Circuit) (h : encCircuit C = encCircuit C') : C = C' := by
  unfold encCircuit at h
  obtain ⟨h1, h2⟩ := encodeList_prefix encGate encGate_inj _ _ _ _ h
  have hb : ∀ a b : ℕ, encBin a = encBin b → a = b := fun a b hab =>
    (encBin_prefix a b [] [] (by rw [hab])).1
  have h3 := (encodeList_prefix encBin hb C.outputs C'.outputs [] [] (by rw [h2])).1
  cases C
  cases C'
  simp_all

/-! ### Determinism -/
lemma run_halted (T : Transducer) (x : List Bool) (t j : ℕ)
    (h : T.halting (T.run x t).state = true) : T.run x (t + j) = T.run x t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have : T.run x (t + (j + 1)) = T.step x (T.run x (t + j)) := by
      simp only [Transducer.run, ← add_assoc, Function.iterate_succ_apply']
    rw [this, ih]
    simp [Transducer.step, h]

lemma computes_det (T : Transducer) (x y y' : List Bool) (s s' : ℕ)
    (h : T.ComputesWithin x y s) (h' : T.ComputesWithin x y' s') : y = y' := by
  obtain ⟨⟨t, ht, ho⟩, -⟩ := h
  obtain ⟨⟨t', ht', ho'⟩, -⟩ := h'
  have h1 := run_halted T x t t' ht
  have h2 := run_halted T x t' t ht'
  rw [add_comm] at h2
  rw [← ho, ← ho', ← h1, h2]

lemma isImpl_det (T : Transducer) (sh : List Bool) (C C' : Circuit)
    (h : IsImpl T sh C) (h' : IsImpl T sh C') : C = C' := by
  obtain ⟨s, h⟩ := h
  obtain ⟨s', h'⟩ := h'
  exact encCircuit_inj _ _ (computes_det _ _ _ _ _ _ h h')

lemma trace_det {α : Type*} (f : α → Option α) : ∀ (n m : ℕ) (a b c : α),
    Trace f n a b → Trace f m a c → f b = none → f c = none → n = m ∧ b = c := by
  intro n
  induction n with
  | zero =>
    intro m a b c h h' hb hc
    cases h
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | cons hs _ => rw [hb] at hs; cases hs
  | succ n ih =>
    intro m a b c h h' hb hc
    cases h with
    | cons hs ht =>
      cases h' with
      | refl => rw [hc] at hs; cases hs
      | cons hs' ht' =>
        rw [hs] at hs'
        cases hs'
        obtain ⟨h1, h2⟩ := ih _ _ _ _ ht ht' hb hc
        exact ⟨by rw [h1], h2⟩

lemma halted_none (M : PrimitiveMachine) (c : LocatedCfg M)
    (h : ∃ b : Bool, c.config.state = Sum.inl b) : locatedStep M c = none := by
  obtain ⟨b, hb⟩ := h
  simp [locatedStep, PrimitiveMachine.step, hb]

lemma haltsAt_det (M : PrimitiveMachine) (u : List Bool) (t t' : ℕ) (f f' : LocatedCfg M)
    (h : HaltsAt M u t f) (h' : HaltsAt M u t' f') : t = t' ∧ f = f' :=
  trace_det _ _ _ _ _ _ h.1 h'.1 (halted_none M _ h.2) (halted_none M _ h'.2)

lemma mk1_nth_nat (y : List Bool) (n : ℕ) :
    (Turing.Tape.mk₁ (y.map some)).nth (n : ℤ) = y[n]? := by
  have h : (Turing.Tape.mk₁ (y.map some)).nth (n : ℤ) = (y.map some).getI n := by
    simp [Turing.Tape.mk₁, Turing.Tape.mk₂]
  rw [h]
  by_cases hn : n < y.length
  · rw [List.getI_eq_getElem _ (by simpa using hn)]
    simp [hn]
  · rw [List.getI_eq_default _ (by simpa using not_lt.1 hn),
      List.getElem?_eq_none (not_lt.1 hn)]
    rfl

lemma mk1_inj (y y' : List Bool)
    (h : Turing.Tape.mk₁ (y.map some) = Turing.Tape.mk₁ (y'.map some)) : y = y' := by
  apply List.ext_getElem?
  intro n
  rw [← mk1_nth_nat, ← mk1_nth_nat, h]

lemma outputs_det (M : PrimitiveMachine) (out : Fin M.tapeCount) (u y y' : List Bool)
    (h : Outputs M out u y) (h' : Outputs M out u y') : y = y' := by
  obtain ⟨t, f, hh, -, ho⟩ := h
  obtain ⟨t', f', hh', -, ho'⟩ := h'
  obtain ⟨-, rfl⟩ := haltsAt_det _ _ _ _ _ _ hh hh'
  exact mk1_inj _ _ (ho.symm.trans ho')

lemma computesIn_det (M : PrimitiveMachine) (out : Fin M.tapeCount) (u y y' : List Bool)
    (t t' : ℕ) (h : ComputesIn M out u y t) (h' : ComputesIn M out u y' t') : y = y' := by
  obtain ⟨f, hh, ho⟩ := h
  obtain ⟨f', hh', ho'⟩ := h'
  obtain ⟨-, rfl⟩ := haltsAt_det _ _ _ _ _ _ hh hh'
  exact mk1_inj _ _ (ho.symm.trans ho')

/-! ### Blindness of a short run -/
structure Inv (M : PrimitiveMachine) (u : List Bool) (N n : ℕ) (c c' : M.Cfg) (p : ℤ) :
    Prop where
  lo : -(n : ℤ) ≤ p
  hi : p ≤ (n : ℤ)
  state : c.state = c'.state
  other : ∀ i, i ≠ M.inputTape → c.tapes i = c'.tapes i
  agree : ∀ z : ℤ, p + z < (N : ℤ) → (c.tapes M.inputTape).nth z = (c'.tapes M.inputTape).nth z
  far : ∀ z : ℤ, (n : ℤ) < p + z →
    (c.tapes M.inputTape).nth z = (Turing.Tape.mk₁ (u.map some)).nth (p + z)

lemma inv_mono (M : PrimitiveMachine) (u : List Bool) (N n : ℕ) (c c' d d' : M.Cfg) (p : ℤ)
    (I : Inv M u N n c c' p) (hs : d.state = d'.state)
    (hd : d.tapes = c.tapes) (hd' : d'.tapes = c'.tapes) :
    Inv M u N (n + 1) d d' p := by
  have h1 := I.lo
  have h2 := I.hi
  refine ⟨by push_cast; omega, by push_cast; omega, hs, ?_, ?_, ?_⟩
  · intro i hi; rw [hd, hd']; exact I.other i hi
  · intro z hz; rw [hd, hd']; exact I.agree z hz
  · intro z hz; rw [hd]; exact I.far z (by push_cast at hz; omega)

lemma inv_step (M : PrimitiveMachine) (u : List Bool) (N n : ℕ) (hn : n < N)
    (c c' d : M.Cfg) (p : ℤ) (I : Inv M u N n c c' p) (hs : M.step c = some d) :
    ∃ d' p', M.step c' = some d' ∧ Inv M u N (n + 1) d d' p' := by
  have hlo := I.lo
  have hhi := I.hi
  unfold PrimitiveMachine.step at hs ⊢
  rw [← I.state]
  cases hc : c.state with
  | inl b => rw [hc] at hs; simp at hs
  | inr q =>
    rw [hc] at hs
    simp only at hs ⊢
    have hhead : (c'.tapes (M.scan q)).head = (c.tapes (M.scan q)).head := by
      by_cases h : M.scan q = M.inputTape
      · rw [h]
        have := I.agree 0 (by omega)
        simpa using this.symm
      · rw [I.other _ h]
    rw [hhead]
    cases htr : M.transition q (c.tapes (M.scan q)).head with
    | inl ans =>
      rw [htr] at hs
      simp only [Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, p, rfl, inv_mono M u N n c c' _ _ p I rfl rfl rfl⟩
    | inr qa =>
      obtain ⟨q', act⟩ := qa
      rw [htr] at hs
      simp only [Option.some.injEq] at hs ⊢
      subst hs
      by_cases h : M.scan q = M.inputTape
      swap
      · refine ⟨_, p, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
        · intro i hi
          simp only [Function.update_apply]
          split
          · rw [I.other _ h]
          · exact I.other i hi
        · intro z hz
          simp only [Function.update_of_ne (Ne.symm h)]
          exact I.agree z hz
        · intro z hz
          simp only [Function.update_of_ne (Ne.symm h)]
          exact I.far z (by push_cast at hz; omega)
      · cases act with
        | move dir =>
          cases dir with
          | left =>
            refine ⟨_, p - 1, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
            · intro i hi
              simp only [h, Function.update_of_ne hi]
              exact I.other i hi
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_left_nth]
              exact I.agree _ (by omega)
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_left_nth]
              rw [I.far (z - 1) (by push_cast at hz; omega)]
              congr 1
              omega
          | right =>
            refine ⟨_, p + 1, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
            · intro i hi
              simp only [h, Function.update_of_ne hi]
              exact I.other i hi
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_right_nth]
              exact I.agree _ (by omega)
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_right_nth]
              rw [I.far (z + 1) (by push_cast at hz; omega)]
              congr 1
              omega
        | write sym =>
          refine ⟨_, p, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
          · intro i hi
            simp only [h, Function.update_of_ne hi]
            exact I.other i hi
          · intro z hz
            simp only [h, Function.update_self, Turing.Tape.write_nth]
            split
            · rfl
            · exact I.agree z hz
          · intro z hz
            simp only [h, Function.update_self, Turing.Tape.write_nth]
            have hz0 : z ≠ 0 := by push_cast at hz; omega
            rw [if_neg hz0]
            exact I.far z (by push_cast at hz; omega)

lemma monitor_config {M : PrimitiveMachine} (c : LocatedCfg M) (cfg : M.Cfg) :
    (c.monitor cfg).config = cfg := by
  unfold LocatedCfg.monitor
  cases h : c.config.state with
  | inl b => rfl
  | inr q =>
    simp only [Sum.elim_inr]
    cases h' : M.transition q (c.config.tapes (M.scan q)).head with
    | inl b => rfl
    | inr x => rfl

lemma inv_trace (M : PrimitiveMachine) (u : List Bool) (N : ℕ) :
    ∀ (t n : ℕ), n + t < N → ∀ (a b a' : LocatedCfg M) (p : ℤ),
    Trace (locatedStep M) t a b → Inv M u N n a.config a'.config p →
    ∃ b' p', Trace (locatedStep M) t a' b' ∧ Inv M u N (n + t) b.config b'.config p' := by
  intro t
  induction t with
  | zero =>
    intro n _ a b a' p h I
    cases h
    exact ⟨a', p, Trace.refl _, I⟩
  | succ t ih =>
    intro n hn a b a' p h I
    cases h with
    | @cons _ _ m _ hs ht =>
      unfold locatedStep at hs
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨d, hd, hm⟩ := hs
      obtain ⟨d', p', hd', I'⟩ := inv_step M u N n (by omega) _ _ _ p I hd
      have I'' : Inv M u N (n + 1) m.config (a'.monitor d').config p' := by
        rw [← hm, monitor_config, monitor_config]; exact I'
      obtain ⟨b', p'', hb, Ib⟩ := ih (n + 1) (by omega) _ _ _ p' ht I''
      refine ⟨b', p'', Trace.cons (b := a'.monitor d') ?_ hb, ?_⟩
      · simp [locatedStep, hd']
      · have e : n + (t + 1) = n + 1 + t := by omega
        rw [e]; exact Ib

lemma blind (M : PrimitiveMachine) (out : Fin M.tapeCount) (pre s s' y : List Bool) (t : ℕ)
    (ht : t + y.length + 2 < pre.length)
    (h : ComputesIn M out (pre ++ s) y t) : ComputesIn M out (pre ++ s') y t := by
  obtain ⟨f, ⟨htr, b, hb⟩, ho⟩ := h
  have I0 : Inv M (pre ++ s) pre.length 0 (locatedInit M (pre ++ s)).config
      (locatedInit M (pre ++ s')).config 0 := by
    refine ⟨by simp, by simp, rfl, ?_, ?_, ?_⟩
    · intro i hi
      simp [locatedInit, PrimitiveMachine.init, hi]
    · intro z hz
      simp only [locatedInit, PrimitiveMachine.init, if_true]
      cases z with
      | ofNat k =>
        have hk : k < pre.length := by simp at hz; omega
        change (Turing.Tape.mk₁ _).nth (k : ℤ) = (Turing.Tape.mk₁ _).nth (k : ℤ)
        rw [mk1_nth_nat, mk1_nth_nat, List.getElem?_append_left hk,
          List.getElem?_append_left hk]
      | negSucc k => rfl
    · intro z _
      simp [locatedInit, PrimitiveMachine.init]
  obtain ⟨f', p, htr', I⟩ := inv_trace M (pre ++ s) pre.length t 0 (by omega) _ _ _ 0 htr I0
  rw [zero_add] at I
  refine ⟨f', ⟨htr', b, by rw [← I.state]; exact hb⟩, ?_⟩
  by_cases hout : out = M.inputTape
  · exfalso
    have hlo := I.lo
    have hhi := I.hi
    have h1 := I.far ((pre.length - 1 : ℕ) - p) (by omega)
    rw [← hout, ho] at h1
    have e1 : p + (((pre.length - 1 : ℕ) : ℤ) - p) = ((pre.length - 1 : ℕ) : ℤ) := by omega
    have e2 : (((pre.length - 1 : ℕ) : ℤ) - p)
        = (((((pre.length - 1 : ℕ) : ℤ) - p).toNat : ℕ) : ℤ) := by omega
    rw [e1, e2, mk1_nth_nat, mk1_nth_nat] at h1
    rw [List.getElem?_eq_none (by omega), List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega)] at h1
    cases h1
  · rw [← I.other out hout]; exact ho

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {R : Type*} [CommRing R]
def gateVal (α : R) (vs : List R) : Gate → R
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .const b => if b then 1 else 0
  | .gen => α

def vals (α : R) (gs : List Gate) (inp : List R) : List R :=
  gs.foldl (fun vs g => vs ++ [gateVal α vs g]) inp

lemma evalCircuit_eq (α : R) (C : Circuit) (inp : List R) :
    evalCircuit α C inp = C.outputs.map fun o => (vals α C.gates inp).getD o 0 := by
  have h : (fun (vs : List R) (g : Gate) => vs ++ [match g with
      | .add i j => vs.getD i 0 + vs.getD j 0
      | .mul i j => vs.getD i 0 * vs.getD j 0
      | .const b => if b then 1 else 0
      | .gen => α]) = fun vs g => vs ++ [gateVal α vs g] := by
    funext vs g
    cases g <;> rfl
  unfold evalCircuit vals
  rw [← h]
  rfl

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
def depVal (ds : List ℕ) : Gate → ℕ
  | .add i j => max (ds.getD i 0) (ds.getD j 0) + 1
  | .mul i j => max (ds.getD i 0) (ds.getD j 0) + 1
  | _ => 0

def deps (gs : List Gate) (ds : List ℕ) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [depVal ds g]) ds

lemma circuitDepth_eq (n : ℕ) (C : Circuit) :
    circuitDepth n C
      = C.outputs.foldl (fun m o => max m ((deps C.gates (List.replicate n 0)).getD o 0)) 0 := by
  have h : (fun (ds : List ℕ) (g : Gate) => ds ++ [match g with
      | .add i j => max (ds.getD i 0) (ds.getD j 0) + 1
      | .mul i j => max (ds.getD i 0) (ds.getD j 0) + 1
      | _ => 0]) = fun ds g => ds ++ [depVal ds g] := by
    funext ds g
    cases g <;> rfl
  unfold circuitDepth deps
  rw [← h]
  rfl

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {α β : Type*} (f : List α → β → α)
def app (gs : List β) (l : List α) : List α := gs.foldl (fun vs g => vs ++ [f vs g]) l

lemma app_append (gs hs : List β) (l : List α) : app f (gs ++ hs) l = app f hs (app f gs l) := by
  simp [app, List.foldl_append]

lemma app_length (gs : List β) : ∀ l : List α, (app f gs l).length = l.length + gs.length := by
  induction gs with
  | nil => intro l; rfl
  | cons g gs ih =>
    intro l
    change (app f gs (l ++ [f l g])).length = _
    rw [ih]; simp; omega

lemma app_getD_lt (d : α) (gs : List β) : ∀ (l : List α) (i : ℕ), i < l.length →
    (app f gs l).getD i d = l.getD i d := by
  induction gs with
  | nil => intro l i _; rfl
  | cons g gs ih =>
    intro l i hi
    change (app f gs (l ++ [f l g])).getD i d = _
    rw [ih _ _ (by simp; omega), List.getD_append _ _ _ _ hi]

lemma app_getD_gate (d : α) (gs : List β) (l : List α) (m : ℕ) (hm : m < gs.length) :
    (app f gs l).getD (l.length + m) d = f (app f (gs.take m) l) gs[m] := by
  have h : gs = gs.take m ++ ([gs[m]] ++ gs.drop (m + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hm, List.take_append_drop]
  conv_lhs => rw [h, app_append, app_append]
  have hlen : (app f (gs.take m) l).length = l.length + m := by
    rw [app_length, List.length_take]; omega
  rw [app_getD_lt _ _ _ _ _ (by rw [app_length]; simp [hlen])]
  change (app f (gs.take m) l ++ [f (app f (gs.take m) l) gs[m]]).getD (l.length + m) d = _
  rw [List.getD_append_right _ _ _ _ (by omega), hlen]
  simp

/-- A value read from a wire below the current length is the final value of that wire. -/
lemma app_take_getD (d : α) (gs : List β) (l : List α) (m i : ℕ) (hm : m ≤ gs.length)
    (hi : i < l.length + m) :
    (app f (gs.take m) l).getD i d = (app f gs l).getD i d := by
  conv_rhs => rw [← List.take_append_drop m gs, app_append]
  exact (app_getD_lt _ _ _ _ _ (by rw [app_length, List.length_take]; omega)).symm

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
lemma prod_tree {R : Type*} [CommMonoid R] (k : ℕ) (V : ℕ → R)
    (hmul : ∀ j < k - 1, V (k + j) = V (2 * j) * V (2 * j + 1)) (hk : 1 ≤ k) :
    V (2 * k - 2) = ∏ i ∈ Finset.range k, V i := by
  have h : ∀ j ≤ k - 1, ∏ i ∈ Finset.Ico (2 * j) (k + j), V i = ∏ i ∈ Finset.range k, V i := by
    intro j
    induction j with
    | zero => intro _; rw [mul_zero, add_zero, Finset.range_eq_Ico]
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      rw [Finset.prod_eq_prod_Ico_succ_bot (show 2 * j < k + j by omega),
        Finset.prod_eq_prod_Ico_succ_bot (show 2 * j + 1 < k + j by omega),
        show k + (j + 1) = k + j + 1 by omega,
        Finset.prod_Ico_succ_top (show 2 * (j + 1) ≤ k + j by omega),
        hmul j (by omega), show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      ac_rfl
  have := h (k - 1) le_rfl
  rw [show 2 * (k - 1) = 2 * k - 2 by omega, show k + (k - 1) = 2 * k - 2 + 1 by omega,
    Finset.prod_Ico_succ_top le_rfl] at this
  simpa using this

/-! ### Words of length at most `D` -/
def shortWords (D : ℕ) : Finset (List Bool) :=
  (Finset.range (D + 1)).biUnion fun n =>
    (Finset.univ : Finset (List.Vector Bool n)).image fun v => v.toList

lemma mem_shortWords (D : ℕ) (y : List Bool) (h : y.length ≤ D) : y ∈ shortWords D := by
  unfold shortWords
  rw [Finset.mem_biUnion]
  exact ⟨y.length, Finset.mem_range.2 (by omega),
    Finset.mem_image.2 ⟨⟨y, rfl⟩, Finset.mem_univ _, rfl⟩⟩

lemma card_shortWords (D : ℕ) : (shortWords D).card ≤ 2 ^ (D + 1) := by
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ n ∈ Finset.range (D + 1),
      ((Finset.univ : Finset (List.Vector Bool n)).image fun v => v.toList).card ≤ 2 ^ n := by
    intro n _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, card_vector, Fintype.card_bool]
  refine (Finset.sum_le_sum h).trans ?_
  exact (Nat.geomSum_lt le_rfl (fun k hk => Finset.mem_range.1 hk)).le

/-! ### Polynomial versus exponential -/
lemma poly_lt_exp (K d : ℕ) : ∃ m0 : ℕ, ∀ m ≥ m0, K * m ^ d < 2 ^ m := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) (by norm_num)
  have h' := h.def (c := 1 / ((K : ℝ) + 1)) (by positivity)
  rw [Filter.eventually_atTop] at h'
  obtain ⟨m0, hm0⟩ := h'
  refine ⟨m0, fun m hm => ?_⟩
  have := hm0 m hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have : (K : ℝ) * (m : ℝ) ^ d < 2 ^ m := by
    have hm' : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
    nlinarith
  exact_mod_cast this

lemma frame_append (a b : List Bool) :
    Encoding.frame (a ++ b)
      = a.foldr (fun b rest => true :: b :: rest) (Encoding.frame b) := by
  simp [Encoding.frame, List.foldr_append]

lemma foldr_frame (a s : List Bool) :
    a.foldr (fun b rest => true :: b :: rest) s
      = a.foldr (fun b rest => true :: b :: rest) [] ++ s := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]

lemma foldr_frame_length (a : List Bool) :
    (a.foldr (fun b rest => true :: b :: rest) []).length = 2 * a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]; omega

/-! ### Segments of a gate list -/
def Seg (P : ℕ → Gate → Prop) (s : ℕ) (l : List Gate) : Prop :=
  ∀ t g, l[t]? = some g → P (s + t) g

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {P : ℕ → Gate → Prop}
lemma seg_nil (s : ℕ) : Seg P s [] := by
  intro t g h; simp at h

lemma seg_cons (s : ℕ) (g : Gate) (l : List Gate) :
    Seg P s (g :: l) ↔ P s g ∧ Seg P (s + 1) l := by
  constructor
  · intro h
    refine ⟨h 0 g rfl, fun t g' ht => ?_⟩
    have := h (t + 1) g' (by simpa using ht)
    rwa [show s + (t + 1) = s + 1 + t by omega] at this
  · rintro ⟨h0, h1⟩ t g' ht
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      exact ht ▸ h0
    | succ t =>
      have := h1 t g' (by simpa using ht)
      rwa [show s + (t + 1) = s + 1 + t by omega]

lemma seg_append (s : ℕ) (l1 l2 : List Gate) :
    Seg P s (l1 ++ l2) ↔ Seg P s l1 ∧ Seg P (s + l1.length) l2 := by
  induction l1 generalizing s with
  | nil => simp [seg_nil]
  | cons g l ih =>
    rw [List.cons_append, seg_cons, seg_cons, ih, List.length_cons,
      show s + (l.length + 1) = s + 1 + l.length by omega, and_assoc]

lemma flatMap_range_length (f : ℕ → List Gate) (len : ℕ) (hf : ∀ i, (f i).length = len)
    (n : ℕ) : ((List.range n).flatMap f).length = n * len := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, add_mul]

lemma seg_flatMap (f : ℕ → List Gate) (len : ℕ) (hf : ∀ i, (f i).length = len) (s n : ℕ) :
    Seg P s ((List.range n).flatMap f) ↔ ∀ i < n, Seg P (s + i * len) (f i) := by
  induction n with
  | zero => simp [seg_nil]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, seg_append, flatMap_range_length f len hf, ih,
      List.flatMap_singleton]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma seg_map (f : ℕ → Gate) (s n : ℕ) :
    Seg P s ((List.range n).map f) ↔ ∀ i < n, P (s + i) (f i) := by
  constructor
  · intro h i hi
    exact h i (f i) (by simp [hi])
  · intro h t g ht
    rw [List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
    rw [List.getElem_range] at h2
    subst h2
    exact h t (by simpa using h1)

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
lemma zt_length (e N0 z s0 : ℕ) (he : 1 ≤ e) : (zeroTest e N0 z s0).length = 2 * e + 1 := by
  unfold zeroTest
  rw [List.length_append, List.length_append,
    flatMap_range_length _ 2 (fun _ => rfl)]
  simp; omega

lemma gadget_length (e β N0 i b : ℕ) (he : 1 ≤ e) : (gadget e β N0 i b).length = 4 * e + 6 := by
  unfold gadget
  simp only [List.length_append, zt_length _ _ _ _ he, List.length_cons, List.length_nil]
  omega

lemma seg_zt (P : ℕ → Gate → Prop) (e N0 z s0 : ℕ) (he : 1 ≤ e) :
    Seg P s0 (zeroTest e N0 z s0) ↔
      P s0 (Gate.add z (N0 + 1)) ∧ P (s0 + 1) (Gate.add z (N0 + 1)) ∧
      (∀ u < e - 1, P (s0 + 2 + u * 2) (Gate.mul (s0 + 2 * u) (s0 + 2 * u)) ∧
        P (s0 + 2 + u * 2 + 1) (Gate.mul (s0 + 2 * u + 1) (s0 + 2 * u + 2))) ∧
      P (s0 + 2 * e) (Gate.add (s0 + 2 * e - 1) N0) := by
  unfold zeroTest
  rw [seg_append, seg_append, seg_flatMap _ 2 (fun _ => rfl)]
  simp only [seg_cons, seg_nil, and_true, List.length_cons, List.length_nil, List.length_append,
    flatMap_range_length (fun t => [Gate.mul (s0 + 2 * t) (s0 + 2 * t),
      Gate.mul (s0 + 2 * t + 1) (s0 + 2 * t + 2)]) 2 (fun _ => rfl), zero_add, Nat.reduceAdd,
    and_assoc]
  rw [show s0 + (2 + (e - 1) * 2) = s0 + 2 * e by omega]

lemma seg_gadget (P : ℕ → Gate → Prop) (e β N0 i b : ℕ) (he : 1 ≤ e) :
    Seg P b (gadget e β N0 i b) ↔
      P b (Gate.add i (β * (i / β))) ∧ P (b + 1) (Gate.mul i i) ∧
      P (b + 2) (Gate.add (b + 1) i) ∧
      Seg P (b + 3) (zeroTest e N0 b (b + 3)) ∧
      Seg P (b + 4 + 2 * e) (zeroTest e N0 (b + 2) (b + 4 + 2 * e)) ∧
      P (b + 5 + 4 * e) (Gate.mul (b + 3 + 2 * e) (b + 4 + 4 * e)) := by
  unfold gadget
  rw [seg_append, seg_append, seg_append]
  simp only [seg_cons, seg_nil, and_true, List.length_cons, List.length_nil, List.length_append,
    zt_length _ _ _ _ he, zero_add, Nat.reduceAdd, and_assoc]
  rw [show b + 1 + 1 = b + 2 from rfl,
    show b + (3 + (2 * e + 1)) = b + 4 + 2 * e by omega,
    show b + (3 + (2 * e + 1) + (2 * e + 1)) = b + 5 + 4 * e by omega]

lemma seg_circ (P : ℕ → Gate → Prop) (n B e β r N0 g L1 L2 : ℕ) (he : Nat.log 2 n = e)
    (he1 : 1 ≤ e) (hβ : β = 64 * e) (hn : 2 ≤ n) (hβn : β ≤ n) (hr : r = n / β)
    (hN0 : N0 = n + B) (hg : g = 4 * e + 6) (hL1 : L1 = N0 + 2 + n * g)
    (hL2 : L2 = L1 + 2 * n - 1) :
    (circ n B).outputs = [L2 + 2 * r] ∧
    (Seg P N0 (circ n B).gates ↔
      P N0 (Gate.const true) ∧ P (N0 + 1) (Gate.const false) ∧
      (∀ i < n, Seg P (N0 + 2 + i * g) (gadget e β N0 i (N0 + 2 + i * g))) ∧
      (∀ i < n, P (L1 + i) (Gate.add (N0 + 2 + i * g + (g - 1)) (N0 + 1))) ∧
      (∀ j < n - 1, P (L1 + n + j) (Gate.mul (L1 + 2 * j) (L1 + 2 * j + 1))) ∧
      (∀ j < r, P (L2 + j) (Gate.add (j * β) (B + j * β))) ∧
      (∀ j < r - 1, P (L2 + r + j) (Gate.mul (L2 + 2 * j) (L2 + 2 * j + 1))) ∧
      P (L2 + 2 * r - 1) (Gate.add (L2 + 2 * r - 2) N0) ∧
      P (L2 + 2 * r) (Gate.mul (L1 + 2 * n - 2) (L2 + 2 * r - 1))) := by
  have hr1 : 1 ≤ r := by
    rw [hr]; exact (Nat.one_le_div_iff (by omega)).2 hβn
  have hcirc : circ n B =
      { gates := [Gate.const true, Gate.const false]
          ++ (List.range n).flatMap (fun i => gadget e β N0 i (N0 + 2 + i * g))
          ++ (List.range n).map (fun i => Gate.add (N0 + 2 + i * g + (g - 1)) (N0 + 1))
          ++ (List.range (n - 1)).map (fun j => Gate.mul (L1 + 2 * j) (L1 + 2 * j + 1))
          ++ (List.range r).map (fun j => Gate.add (j * β) (B + j * β))
          ++ (List.range (r - 1)).map (fun j => Gate.mul (L2 + 2 * j) (L2 + 2 * j + 1))
          ++ [Gate.add (L2 + 2 * r - 2) N0, Gate.mul (L1 + 2 * n - 2) (L2 + 2 * r - 1)]
        outputs := [L2 + 2 * r] } := by
    subst hL2 hL1 hg hN0 hr hβ he
    unfold circ
    exact if_neg (by omega)
  have hlen : ∀ i, (gadget e β N0 i (N0 + 2 + i * g)).length = g := fun i => by
    rw [gadget_length _ _ _ _ _ he1, hg]
  rw [hcirc]
  refine ⟨rfl, ?_⟩
  simp only [seg_append, seg_cons, seg_nil, and_true, List.length_cons, List.length_nil,
    List.length_append, List.length_map, List.length_range, seg_map,
    seg_flatMap (fun i => gadget e β N0 i (N0 + 2 + i * g)) g hlen,
    flatMap_range_length (fun i => gadget e β N0 i (N0 + 2 + i * g)) g hlen, zero_add,
    Nat.reduceAdd, and_assoc]
  rw [show N0 + (2 + n * g) = L1 by omega,
    show N0 + (2 + n * g + n) = L1 + n by omega,
    show N0 + (2 + n * g + n + (n - 1)) = L2 by omega,
    show N0 + (2 + n * g + n + (n - 1) + r) = L2 + r by omega,
    show N0 + (2 + n * g + n + (n - 1) + r + (r - 1)) = L2 + 2 * r - 1 by omega,
    show L2 + 2 * r - 1 + 1 = L2 + 2 * r by omega,
    show N0 + 1 + 1 = N0 + 2 from rfl]

/-! ### Wire equations -/
def Bd (s : ℕ) : Gate → Prop
  | .add i j => i < s ∧ j < s
  | .mul i j => i < s ∧ j < s
  | _ => True

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {α : Type*} (A M : α → α → α) (C : Bool → α) (G z : α)
def opF (vs : List α) : Gate → α
  | .add i j => A (vs.getD i z) (vs.getD j z)
  | .mul i j => M (vs.getD i z) (vs.getD j z)
  | .const b => C b
  | .gen => G

def Holds (W : ℕ → α) (s : ℕ) : Gate → Prop
  | .add i j => W s = A (W i) (W j)
  | .mul i j => W s = M (W i) (W j)
  | .const b => W s = C b
  | .gen => True

lemma sat_of_bd (gs : List Gate) (inp : List α) (N : ℕ) (hN : inp.length = N)
    (h : Seg Bd N gs) :
    Seg (Holds A M C (fun i => (app (opF A M C G z) gs inp).getD i z)) N gs := by
  subst hN
  intro t g hg
  obtain ⟨ht, he⟩ := List.getElem?_eq_some_iff.1 hg
  have hb := h t g hg
  have h1 := app_getD_gate (opF A M C G z) z gs inp t ht
  rw [he] at h1
  have h2 : ∀ i < inp.length + t, (app (opF A M C G z) (gs.take t) inp).getD i z
      = (app (opF A M C G z) gs inp).getD i z :=
    fun i hi => app_take_getD _ _ _ _ _ _ ht.le hi
  cases g with
  | add i j =>
    simp only [Holds, opF] at h1 ⊢
    rw [h1, h2 i hb.1, h2 j hb.2]
  | mul i j =>
    simp only [Holds, opF] at h1 ⊢
    rw [h1, h2 i hb.1, h2 j hb.2]
  | const b => exact h1
  | gen => trivial

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
lemma circ_bd (n B e : ℕ) (he : Nat.log 2 n = e) (he1 : 1 ≤ e) (hn : 2 ≤ n)
    (hβn : 64 * e ≤ n) : Seg Bd (n + B) (circ n B).gates := by
  rw [(seg_circ Bd n B e _ _ _ _ _ _ he he1 rfl hn hβn rfl rfl rfl rfl rfl).2]
  set β := 64 * e with hβ
  set r := n / β with hr
  have hr1 : 1 ≤ r := (Nat.one_le_div_iff (by omega)).2 hβn
  have hrβ : r * β ≤ n := Nat.div_mul_le_self _ _
  have hjβ : ∀ j < r, j * β < n := by
    intro j hj
    have h1 : (j + 1) * β ≤ r * β := Nat.mul_le_mul_right _ hj
    rw [add_mul] at h1
    omega
  have hrn : r ≤ n := Nat.div_le_self _ _
  have hzt : ∀ N0 z s0, z < s0 → N0 + 1 < s0 → Seg Bd s0 (zeroTest e N0 z s0) := by
    intro N0 z s0 hz hN
    rw [seg_zt _ _ _ _ _ he1]
    simp only [Bd]
    exact ⟨by omega, by omega, fun u _ => by omega, by omega⟩
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [seg_gadget _ _ _ _ _ _ he1]
    have hh : β * (i / β) ≤ i := Nat.mul_div_le _ _
    refine ⟨?_, ?_, ?_, hzt _ _ _ (by omega) (by omega), hzt _ _ _ (by omega) (by omega), ?_⟩ <;>
      simp only [Bd] <;> omega
  · intro i hi
    have : (i + 1) * (4 * e + 6) ≤ n * (4 * e + 6) := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this
    simp only [Bd]; omega
  · intro j hj
    simp only [Bd]; omega
  · intro j hj
    have := hjβ j hj
    simp only [Bd]; omega
  · intro j hj
    simp only [Bd]; omega
  · simp only [Bd]; omega
  · simp only [Bd]; omega

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {R : Type*} [CommRing R]
/-! ### Values -/
lemma zt_val (W : ℕ → R) (e N0 z s0 : ℕ) (he : 1 ≤ e) (h1 : W N0 = 1) (h0 : W (N0 + 1) = 0)
    (h : Seg (Holds (· + ·) (· * ·) (fun b => if b then 1 else 0) W) s0 (zeroTest e N0 z s0)) :
    W (s0 + 2 * e) = W z ^ (2 ^ e - 1) + 1 := by
  rw [seg_zt _ _ _ _ _ he] at h
  obtain ⟨ha, hb, hm, hl⟩ := h
  simp only [Holds] at ha hb hm hl
  rw [h0, add_zero] at ha hb
  have hind : ∀ u ≤ e - 1, W (s0 + 2 * u) = W z ^ (2 ^ u) ∧
      W (s0 + 2 * u + 1) = W z ^ (2 ^ (u + 1) - 1) := by
    intro u
    induction u with
    | zero => intro _; simpa using ⟨ha, hb⟩
    | succ u ih =>
      intro hu
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨m1, m2⟩ := hm u (by omega)
      have x : W (s0 + 2 * (u + 1)) = W z ^ (2 ^ (u + 1)) := by
        rw [show s0 + 2 * (u + 1) = s0 + 2 + u * 2 by omega, m1, i1, ← pow_add,
          pow_succ, mul_two]
      refine ⟨x, ?_⟩
      rw [show s0 + 2 * (u + 1) + 1 = s0 + 2 + u * 2 + 1 by omega, m2, i2,
        show s0 + 2 * u + 2 = s0 + 2 * (u + 1) by omega, x, ← pow_add]
      congr 1
      have := Nat.one_le_two_pow (n := u + 1)
      rw [pow_succ 2 (u + 1)]
      omega
  obtain ⟨-, i2⟩ := hind (e - 1) le_rfl
  rw [show s0 + 2 * (e - 1) + 1 = s0 + 2 * e - 1 by omega, show e - 1 + 1 = e by omega] at i2
  rw [hl, i2, h1]

lemma tree_val (W : ℕ → R) (L k : ℕ) (hk : 1 ≤ k)
    (h : ∀ j < k - 1, W (L + k + j) = W (L + 2 * j) * W (L + 2 * j + 1)) :
    W (L + (2 * k - 2)) = ∏ i ∈ Finset.range k, W (L + i) := by
  refine prod_tree k (fun i => W (L + i)) (fun j hj => ?_) hk
  simp only [← add_assoc]
  exact h j hj

lemma circ_eval (α : R) (n B e : ℕ) (he : Nat.log 2 n = e) (he1 : 1 ≤ e) (hn : 2 ≤ n)
    (hβn : 64 * e ≤ n) (inp : List R) (hinp : inp.length = n + B) :
    evalCircuit α (circ n B) inp =
      [(∏ i ∈ Finset.range n,
          (((inp.getD i 0 + inp.getD (64 * e * (i / (64 * e))) 0) ^ (2 ^ e - 1) + 1)
            * ((inp.getD i 0 * inp.getD i 0 + inp.getD i 0) ^ (2 ^ e - 1) + 1)))
        * ((∏ j ∈ Finset.range (n / (64 * e)),
            (inp.getD (j * (64 * e)) 0 + inp.getD (B + j * (64 * e)) 0)) + 1)] := by
  have hop : gateVal α = opF (· + ·) (· * ·) (fun b => if b then (1 : R) else 0) α 0 := by
    funext vs g; cases g <;> rfl
  have hbd := circ_bd n B e he he1 hn hβn
  have hsat := sat_of_bd (· + ·) (· * ·) (fun b => if b then (1 : R) else 0) α 0
    (circ n B).gates inp (n + B) hinp hbd
  rw [← hop] at hsat
  set W : ℕ → R := fun i => (app (gateVal α) (circ n B).gates inp).getD i 0 with hW
  have hinpW : ∀ i < n + B, W i = inp.getD i 0 :=
    fun i hi => app_getD_lt _ _ _ _ _ (by omega)
  have hsc := seg_circ (Holds (· + ·) (· * ·) (fun b => if b then (1 : R) else 0) W)
    n B e _ _ _ _ _ _ he he1 rfl hn hβn rfl rfl rfl rfl rfl
  rw [evalCircuit_eq, hsc.1, List.map_singleton]
  change [W _] = _
  rw [hsc.2] at hsat
  obtain ⟨c1, c0, hga, hcp, hm1, hl2, hm2, hadd, hfin⟩ := hsat
  set β := 64 * e with hβ
  set r := n / β with hr
  set N0 := n + B with hN0
  set g := 4 * e + 6 with hg
  set L1 := N0 + 2 + n * g with hL1
  set L2 := L1 + 2 * n - 1 with hL2
  have hr1 : 1 ≤ r := (Nat.one_le_div_iff (by omega)).2 hβn
  have hrβ : r * β ≤ n := Nat.div_mul_le_self _ _
  have hjβ : ∀ j < r, j * β < n := by
    intro j hj
    have h1 : (j + 1) * β ≤ r * β := Nat.mul_le_mul_right _ hj
    rw [add_mul] at h1
    omega
  simp only [Holds, if_true, Bool.false_eq_true, if_false] at c1 c0 hcp hm1 hl2 hm2 hadd hfin
  have hgad : ∀ i < n, W (N0 + 2 + i * g + (g - 1)) =
      ((inp.getD i 0 + inp.getD (β * (i / β)) 0) ^ (2 ^ e - 1) + 1)
        * ((inp.getD i 0 * inp.getD i 0 + inp.getD i 0) ^ (2 ^ e - 1) + 1) := by
    intro i hi
    have h := hga i hi
    rw [seg_gadget _ _ _ _ _ _ he1] at h
    set b := N0 + 2 + i * g with hb
    obtain ⟨g0, g1, g2, z1, z2, gf⟩ := h
    simp only [Holds] at g0 g1 g2 gf
    have hh : β * (i / β) ≤ i := Nat.mul_div_le _ _
    rw [hinpW i (by omega), hinpW (β * (i / β)) (by omega)] at g0
    rw [hinpW i (by omega)] at g1 g2
    rw [g1] at g2
    have v1 := zt_val W e N0 b (b + 3) he1 c1 c0 z1
    have v2 := zt_val W e N0 (b + 2) (b + 4 + 2 * e) he1 c1 c0 z2
    rw [g0] at v1
    rw [g2] at v2
    rw [show b + (g - 1) = b + 5 + 4 * e by omega, gf,
      show b + 3 + 2 * e = b + 3 + 2 * e from rfl, v1,
      show b + 4 + 4 * e = b + 4 + 2 * e + 2 * e by omega, v2]
  have t1 := tree_val W L1 n (by omega) hm1
  have t2 := tree_val W L2 r hr1 hm2
  have e1 : ∀ i ∈ Finset.range n, W (L1 + i) =
      ((inp.getD i 0 + inp.getD (β * (i / β)) 0) ^ (2 ^ e - 1) + 1)
        * ((inp.getD i 0 * inp.getD i 0 + inp.getD i 0) ^ (2 ^ e - 1) + 1) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hcp i hi', c0, add_zero, hgad i hi']
  have e2 : ∀ j ∈ Finset.range r, W (L2 + j) =
      inp.getD (j * β) 0 + inp.getD (B + j * β) 0 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have := hjβ j hj'
    rw [hl2 j hj', hinpW _ (by omega), hinpW _ (by omega)]
  rw [Finset.prod_congr rfl e1] at t1
  rw [Finset.prod_congr rfl e2] at t2
  rw [hfin, show L1 + 2 * n - 2 = L1 + (2 * n - 2) by omega, t1, hadd,
    show L2 + 2 * r - 2 = L2 + (2 * r - 2) by omega, t2, c1]

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
/-! ### Depth -/
lemma zt_dep (W : ℕ → ℕ) (e N0 z s0 δ : ℕ) (he : 1 ≤ e) (h1 : W N0 = 0) (h0 : W (N0 + 1) = 0)
    (hz : W z ≤ δ)
    (h : Seg (Holds (fun a b => max a b + 1) (fun a b => max a b + 1) (fun _ => 0) W) s0
      (zeroTest e N0 z s0)) :
    W (s0 + 2 * e) ≤ δ + e + 2 := by
  rw [seg_zt _ _ _ _ _ he] at h
  obtain ⟨ha, hb, hm, hl⟩ := h
  simp only [Holds] at ha hb hm hl
  have hind : ∀ u ≤ e - 1, W (s0 + 2 * u) ≤ δ + u + 1 ∧ W (s0 + 2 * u + 1) ≤ δ + u + 2 := by
    intro u
    induction u with
    | zero =>
      intro _
      simp only [mul_zero, add_zero]
      omega
    | succ u ih =>
      intro hu
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨m1, m2⟩ := hm u (by omega)
      have x : W (s0 + 2 * (u + 1)) ≤ δ + u + 2 := by
        rw [show s0 + 2 * (u + 1) = s0 + 2 + u * 2 by omega, m1]; omega
      refine ⟨x, ?_⟩
      rw [show s0 + 2 * (u + 1) + 1 = s0 + 2 + u * 2 + 1 by omega, m2,
        show s0 + 2 * u + 2 = s0 + 2 * (u + 1) by omega]
      omega
  obtain ⟨-, i2⟩ := hind (e - 1) le_rfl
  rw [show s0 + 2 * (e - 1) + 1 = s0 + 2 * e - 1 by omega] at i2
  rw [hl, h1]; omega

lemma tree_dep (W : ℕ → ℕ) (L k m δ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ 2 ^ m)
    (hleaf : ∀ i < k, W (L + i) ≤ δ)
    (h : ∀ j < k - 1, W (L + k + j) = max (W (L + 2 * j)) (W (L + 2 * j + 1)) + 1) :
    W (L + (2 * k - 2)) ≤ δ + m := by
  have hlev : ∀ i h, h ≤ m → i + 2 ^ (m - h) < 2 * k → W (L + i) ≤ δ + h := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro l hl hi
      by_cases hik : i < k
      · exact (hleaf i hik).trans (by omega)
      · obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
        have hpos : 1 ≤ 2 ^ (m - l) := Nat.one_le_two_pow
        cases l with
        | zero => simp only [Nat.sub_zero] at hi; omega
        | succ l =>
          have e : 2 ^ (m - l) = 2 * 2 ^ (m - (l + 1)) := by
            rw [← pow_succ']; congr 1; omega
          have hj : j < k - 1 := by omega
          rw [← add_assoc, h j hj]
          have h1 := ih (2 * j) (by omega) l (by omega) (by omega)
          have h2 := ih (2 * j + 1) (by omega) l (by omega) (by omega)
          rw [← add_assoc] at h2
          omega
  rcases eq_or_lt_of_le hk with h1 | h1
  · exact (hleaf _ (by omega)).trans (by omega)
  · exact hlev _ m le_rfl (by simp; omega)

lemma circ_depth (n B m : ℕ) (hnm : n = 2 ^ m) (hm : 1 ≤ m) (hβn : 64 * m ≤ n) :
    circuitDepth (n + B) (circ n B) ≤ 2 * m + 8 := by
  have he : Nat.log 2 n = m := by rw [hnm]; exact Nat.log_pow (by norm_num) _
  have hn : 2 ≤ n := by omega
  have hop : depVal = opF (fun a b => max a b + 1) (fun a b => max a b + 1) (fun _ => 0) 0 0 := by
    funext vs g; cases g <;> rfl
  have hbd := circ_bd n B m he hm hn hβn
  set inp := List.replicate (n + B) (0 : ℕ) with hinp'
  have hinp : inp.length = n + B := by simp [hinp']
  have hsat := sat_of_bd (fun a b => max a b + 1) (fun a b => max a b + 1) (fun _ => 0) 0 0
    (circ n B).gates inp (n + B) hinp hbd
  rw [← hop] at hsat
  set W : ℕ → ℕ := fun i => (app depVal (circ n B).gates inp).getD i 0 with hW
  have hinpW : ∀ i < n + B, W i = 0 := by
    intro i hi
    have : W i = inp.getD i 0 := app_getD_lt _ _ _ _ _ (by omega)
    rw [this, List.getD_eq_getElem _ _ (by omega)]
    simp [hinp']
  have hsc := seg_circ (Holds (fun a b => max a b + 1) (fun a b => max a b + 1) (fun _ => 0) W)
    n B m _ _ _ _ _ _ he hm rfl hn hβn rfl rfl rfl rfl rfl
  rw [circuitDepth_eq, hsc.1]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max]
  change W _ ≤ _
  rw [hsc.2] at hsat
  obtain ⟨c1, c0, hga, hcp, hm1, hl2, hm2, hadd, hfin⟩ := hsat
  set β := 64 * m with hβ
  set r := n / β with hr
  set N0 := n + B with hN0
  set g := 4 * m + 6 with hg
  set L1 := N0 + 2 + n * g with hL1
  set L2 := L1 + 2 * n - 1 with hL2
  have hr1 : 1 ≤ r := (Nat.one_le_div_iff (by omega)).2 hβn
  have hrn : r ≤ n := Nat.div_le_self _ _
  have hrβ : r * β ≤ n := Nat.div_mul_le_self _ _
  have hjβ : ∀ j < r, j * β < n := by
    intro j hj
    have h1 : (j + 1) * β ≤ r * β := Nat.mul_le_mul_right _ hj
    rw [add_mul] at h1
    omega
  simp only [Holds] at c1 c0 hcp hm1 hl2 hm2 hadd hfin
  have hgad : ∀ i < n, W (N0 + 2 + i * g + (g - 1)) ≤ m + 6 := by
    intro i hi
    have h := hga i hi
    rw [seg_gadget _ _ _ _ _ _ hm] at h
    set b := N0 + 2 + i * g with hb
    obtain ⟨g0, g1, g2, z1, z2, gf⟩ := h
    simp only [Holds] at g0 g1 g2 gf
    have hh : β * (i / β) ≤ i := Nat.mul_div_le _ _
    rw [hinpW i (by omega), hinpW (β * (i / β)) (by omega)] at g0
    rw [hinpW i (by omega)] at g1 g2
    rw [g1] at g2
    have v1 := zt_dep W m N0 b (b + 3) 1 hm c1 c0 (by omega) z1
    have v2 := zt_dep W m N0 (b + 2) (b + 4 + 2 * m) 2 hm c1 c0
      (by rw [g2]; decide) z2
    rw [show b + (g - 1) = b + 5 + 4 * m by omega, gf,
      show b + 4 + 4 * m = b + 4 + 2 * m + 2 * m by omega]
    omega
  have t1 := tree_dep W L1 n m (m + 7) (by omega) hnm.le (fun i hi => by
    rw [hcp i hi, c0]
    have := hgad i hi
    omega) hm1
  have t2 := tree_dep W L2 r m 1 hr1 (hrn.trans hnm.le) (fun j hj => by
    have := hjβ j hj
    rw [hl2 j hj, hinpW _ (by omega), hinpW _ (by omega)]
    decide) hm2
  rw [show L2 + (2 * r - 2) = L2 + 2 * r - 2 by omega] at t2
  rw [show L1 + (2 * n - 2) = L1 + 2 * n - 2 by omega] at t1
  rw [hfin, hadd, c1]
  omega

lemma circ_size (n B m : ℕ) (hnm : n = 2 ^ m) (hm : 1 ≤ m) (hβn : 64 * m ≤ n) :
    (circ n B).gates.length ≤ n * (4 * m + 20) ∧ 1 ≤ (circ n B).gates.length := by
  have he : Nat.log 2 n = m := by rw [hnm]; exact Nat.log_pow (by norm_num) _
  have hn : 2 ≤ n := by omega
  have hrn : n / (64 * m) ≤ n := Nat.div_le_self _ _
  have h : (circ n B).gates.length
      = 2 + n * (4 * m + 6) + n + (n - 1) + n / (64 * m) + (n / (64 * m) - 1) + 2 := by
    unfold circ
    dsimp only
    rw [he, if_neg (by omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range,
      flatMap_range_length (fun i => gadget m (64 * m) (n + B) i (n + B + 2 + i * (4 * m + 6)))
        (4 * m + 6) (fun i => gadget_length _ _ _ _ _ hm)]
  have : n * (4 * m + 20) = n * (4 * m + 6) + 14 * n := by ring
  rw [h]
  generalize n / (64 * m) = r at hrn ⊢
  omega

/-! ### The field -/
lemma exists_pres (m : ℕ) (hm : m ≠ 0) : ∃ P : AvgCaseTI.FieldPres,
    P.q = 2 ^ m ∧ (2 : P.F) = 0 ∧ ∀ z : P.F, z ≠ 0 → z ^ (2 ^ m - 1) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 m) with hpb
  have hdeg : (minpoly (ZMod 2) pb.gen).natDegree = m := by
    rw [pb.natDegree_minpoly, ← pb.finrank, GaloisField.finrank 2 hm]
  let P : AvgCaseTI.FieldPres :=
    ⟨2, Nat.prime_two, minpoly (ZMod 2) pb.gen, minpoly.monic pb.isIntegral_gen,
      minpoly.irreducible pb.isIntegral_gen⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · change 2 ^ (minpoly (ZMod 2) pb.gen).natDegree = 2 ^ m
    rw [hdeg]
  · change (2 : AdjoinRoot (minpoly (ZMod 2) pb.gen)) = 0
    have h : (algebraMap (ZMod 2) (AdjoinRoot (minpoly (ZMod 2) pb.gen))) 2 = 2 :=
      map_ofNat _ 2
    have h2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
    rw [← h, h2, map_zero]
  · change ∀ z : AdjoinRoot (minpoly (ZMod 2) pb.gen), z ≠ 0 → z ^ (2 ^ m - 1) = 1
    haveI : Fact (Irreducible (minpoly (ZMod 2) pb.gen)) :=
      ⟨minpoly.irreducible pb.isIntegral_gen⟩
    intro z hz
    have hne : minpoly (ZMod 2) pb.gen ≠ 0 := (minpoly.monic pb.isIntegral_gen).ne_zero
    set b := AdjoinRoot.powerBasis hne with hb
    haveI : Module.Finite (ZMod 2) (AdjoinRoot (minpoly (ZMod 2) pb.gen)) := b.finite
    haveI : Finite (AdjoinRoot (minpoly (ZMod 2) pb.gen)) :=
      Module.finite_of_finite (ZMod 2)
    haveI := Fintype.ofFinite (AdjoinRoot (minpoly (ZMod 2) pb.gen))
    have hcard : Fintype.card (AdjoinRoot (minpoly (ZMod 2) pb.gen)) = 2 ^ m := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, b.finrank]
      rw [hb, AdjoinRoot.powerBasis_dim, hdeg]
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one z hz

/-! ### The strings -/
def bitF {R : Type*} [CommRing R] (b : Bool) : R := if b then 1 else 0

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable (k β r Z : ℕ)
def xm (w : Fin r → Bool) : Fin k → Fin 1 → Bool :=
  fun i _ => if h : i.val / β < r then w ⟨i.val / β, h⟩ else false

def tailD (w : Fin r → Bool) : List Bool :=
  List.ofFn fun i : Fin k =>
    if h : i.val % β = 0 ∧ i.val / β < r then !(w ⟨i.val / β, h.2⟩) else false

def desc (w : Fin r → Bool) : List Bool := List.replicate Z false ++ tailD k β r w

lemma desc_length (w : Fin r → Bool) : (desc k β r Z w).length = Z + k := by
  simp [desc, tailD]

lemma desc_get (w : Fin r → Bool) (hβ : 0 < β) (j : Fin r) (hj : j.val * β < k) :
    (desc k β r Z w)[Z + j.val * β]? = some (!(w j)) := by
  have h1 : j.val * β / β = j.val := Nat.mul_div_cancel _ hβ
  unfold desc
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_replicate, Nat.add_sub_cancel_left, tailD, List.getElem?_ofFn, dif_pos hj]
  rw [dif_pos (show j.val * β % β = 0 ∧ j.val * β / β < r from
    ⟨Nat.mul_mod_left _ _, h1.symm ▸ j.isLt⟩)]
  congr 3
  exact Fin.ext h1

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
lemma flatMat_one {α : Type*} {k : ℕ} (A : Fin k → Fin 1 → α) :
    flatMat A = List.ofFn fun i => A i 0 := by
  have h : (fun i : Fin k => List.ofFn fun j : Fin 1 => A i j)
      = (fun x => [x]) ∘ fun i => A i 0 := by
    funext i
    simp [List.ofFn_succ]
  unfold flatMat
  rw [h, ← List.map_ofFn]
  induction (List.ofFn fun i => A i 0) with
  | nil => rfl
  | cons x l ih => simp [ih]

lemma bitsIn_ofFn {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → Bool) :
    bitsIn R (List.ofFn v) = List.ofFn fun i => bitF (v i) := by
  unfold bitsIn
  rw [List.map_ofFn]
  rfl

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {R : Type*} [Field R]
/-! ### The predicate -/
def Good {k : ℕ} (β : ℕ) (Mv : Fin k → R) : Prop :=
  ∀ i : Fin k, Mv i = Mv ⟨β * (i.val / β), lt_of_le_of_lt (Nat.mul_div_le _ _) i.isLt⟩ ∧
    (Mv i = 0 ∨ Mv i = 1)

open Classical in
lemma eval_pred (α : R) (m k β r Z : ℕ) (hm : 1 ≤ m) (hk : k = 2 ^ m) (hβ : β = 64 * m)
    (hβk : β ≤ k) (hr : r = k / β) (h2 : (2 : R) = 0)
    (hpow : ∀ z : R, z ≠ 0 → z ^ (2 ^ m - 1) = 1) (Mv : Fin k → R) (w : Fin r → Bool)
    (pos : Fin r → Fin k) (hpos : ∀ j, (pos j).val = j.val * β) :
    evalCircuit α (circ k (Z + k)) (List.ofFn Mv ++ bitsIn R (desc k β r Z w))
      = [if Good β Mv then (∏ j : Fin r, (Mv (pos j) + bitF (!(w j)))) + 1 else 0] := by
  have he : Nat.log 2 k = m := by rw [hk]; exact Nat.log_pow (by norm_num) _
  have hk2 : 2 ≤ k := by omega
  have hlen : (List.ofFn Mv ++ bitsIn R (desc k β r Z w)).length = k + (Z + k) := by
    simp [bitsIn, desc_length]
  rw [circ_eval α k (Z + k) m he hm hk2 (by omega) _ hlen, ← hβ, ← hr]
  set inp := List.ofFn Mv ++ bitsIn R (desc k β r Z w) with hinp
  have hM : ∀ (i : ℕ) (hi : i < k), inp.getD i 0 = Mv ⟨i, hi⟩ := by
    intro i hi
    rw [hinp, List.getD_append _ _ _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  have hD : ∀ j : Fin r, inp.getD (Z + k + j.val * β) 0 = bitF (!(w j)) := by
    intro j
    have hj : j.val * β < k := (hpos j) ▸ (pos j).isLt
    rw [hinp, List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
      show Z + k + j.val * β - k = Z + j.val * β by omega, List.getD_eq_getElem?_getD]
    unfold bitsIn
    rw [List.getElem?_map, desc_get k β r Z w (by omega) j hj]
    rfl
  have hZ : ∀ v : R, v ^ (2 ^ m - 1) + 1 = if v = 0 then 1 else 0 := by
    intro v
    split
    · next h =>
      have : 2 ^ m - 1 ≠ 0 := by
        have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
        omega
      rw [h, zero_pow this, zero_add]
    · next h => rw [hpow v h, one_add_one_eq_two, h2]
  have hadd : ∀ a b : R, a + b = 0 ↔ a = b := by
    intro a b
    constructor
    · intro h; linear_combination h - b * h2
    · intro h; linear_combination h + b * h2
  have hbit : ∀ a : R, a * a + a = 0 ↔ (a = 0 ∨ a = 1) := by
    intro a
    rw [show a * a + a = a * (a + 1) by ring, mul_eq_zero, hadd]
  have hprod1 : (∏ i ∈ Finset.range k,
        (((inp.getD i 0 + inp.getD (β * (i / β)) 0) ^ (2 ^ m - 1) + 1)
          * ((inp.getD i 0 * inp.getD i 0 + inp.getD i 0) ^ (2 ^ m - 1) + 1)))
      = if Good β Mv then 1 else 0 := by
    rw [← Fin.prod_univ_eq_prod_range (fun i =>
      ((inp.getD i 0 + inp.getD (β * (i / β)) 0) ^ (2 ^ m - 1) + 1)
          * ((inp.getD i 0 * inp.getD i 0 + inp.getD i 0) ^ (2 ^ m - 1) + 1))]
    have : ∀ i : Fin k,
        ((inp.getD i.val 0 + inp.getD (β * (i.val / β)) 0) ^ (2 ^ m - 1) + 1)
          * ((inp.getD i.val 0 * inp.getD i.val 0 + inp.getD i.val 0) ^ (2 ^ m - 1) + 1)
        = if (Mv i = Mv ⟨β * (i.val / β), lt_of_le_of_lt (Nat.mul_div_le _ _) i.isLt⟩ ∧
            (Mv i = 0 ∨ Mv i = 1)) then 1 else 0 := by
      intro i
      rw [hM i.val i.isLt, hM _ (lt_of_le_of_lt (Nat.mul_div_le _ _) i.isLt), hZ, hZ,
        ite_zero_mul_ite_zero, mul_one]
      simp only [hbit, Fin.eta]
      simp only [hadd]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    exact if_congr Iff.rfl rfl rfl
  have hprod2 : (∏ j ∈ Finset.range r, (inp.getD (j * β) 0 + inp.getD (Z + k + j * β) 0))
      = ∏ j : Fin r, (Mv (pos j) + bitF (!(w j))) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => inp.getD (j * β) 0 + inp.getD (Z + k + j * β) 0)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hD j, ← hpos j, hM _ (pos j).isLt]
  rw [hprod1, hprod2]
  split <;> simp

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D4.PartM
open DoublyEffIP DoublyEffIP.Supplement DoublyEffIP.D4
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
/-! ### Acceptance and the facts used -/
def accepted (TQ TΨ : Transducer) (P : AvgCaseTI.FieldPres) (k : ℕ) (M : Fin k → Fin 1 → Bool)
    (y : List Bool) : Prop :=
  ∃ (m : ℕ) (descQ descΨ : List Bool) (s : Fin m → ℕ),
    y = encBin m ++ Encoding.frame descQ ++ Encoding.frame descΨ ∧
    DescribesRows TQ k m descQ s ∧
    PredHolds (AdjoinRoot.root P.f) TΨ (bitsIn P.F (subMatBits M s)) descΨ

def Facts (prot : OProtocol) (TQ TΨ TΦ : Transducer) (P : AvgCaseTI.FieldPres)
    (pp descΦ : List Bool) (d k ℓ a PBn Y : ℕ) : Prop :=
  (∀ (qs as : Fin ℓ → List.Vector Bool a) (y : List Bool),
    Outputs prot.verifierM prot.verifierOut (verifierWord pp (msgs qs) (msgs as)) y →
    y.length ≤ Y) ∧
  ∀ M : Fin k → Fin 1 → Bool,
    (∀ qs : Fin ℓ → List.Vector Bool a, ∃ (as : Fin ℓ → List.Vector Bool a) (t : Fin ℓ → ℕ),
      (∑ j, (t j : ℝ)) ≤ (PBn : ℝ) ∧
      ∀ j : Fin ℓ, ComputesIn prot.proverM prot.proverOut
        (proverWord pp (flatMat M) j.val ((msgs qs).take (j.val + 1))) (as j).toList (t j)) ∧
    (PredHolds (AdjoinRoot.root P.f) TΦ (bitsIn P.F (flatMat M)) descΦ →
      ∀ qs as : Fin ℓ → List.Vector Bool a,
      (∀ j : Fin ℓ, ∃ t : ℕ, ComputesIn prot.proverM prot.proverOut
        (proverWord pp (flatMat M) j.val ((msgs qs).take (j.val + 1))) (as j).toList t) →
      ∃ y, Outputs prot.verifierM prot.verifierOut (verifierWord pp (msgs qs) (msgs as)) y ∧
        accepted TQ TΨ P k M y) ∧
    ((∀ M' : Fin k → Fin 1 → P.F,
        DeltaCClose d (fun i j => if M i j then (1 : P.F) else 0) M' →
        ¬ PredHolds (AdjoinRoot.root P.f) TΦ (flatMat M') descΦ) →
      ∀ Pstar : List (List Bool) → List.Vector Bool a,
        Nat.card {qs : Fin ℓ → List.Vector Bool a // ∃ y,
            Outputs prot.verifierM prot.verifierOut
              (verifierWord pp (msgs qs)
                (msgs fun j : Fin ℓ => Pstar ((msgs qs).take (j.val + 1)))) y ∧
            accepted TQ TΨ P k M y} * 2 ^ 1 ≤ 2 ^ (ℓ * a))

lemma countWord_length (n m : ℕ) (hn : n < 2 ^ m) : (countWord n).length ≤ m + 1 := by
  unfold countWord
  split
  · simp
  · rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.2 hn).trans (by omega)

lemma frame_length (a : List Bool) : (Encoding.frame a).length = 2 * a.length + 1 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change (true :: x :: Encoding.frame a).length = _
    simp only [List.length_cons, ih]
    omega

lemma extract {prot : OProtocol} {TQ TΨ TΦ : Transducer} {P : AvgCaseTI.FieldPres}
    {descΦ : List Bool} {d k qB : ℕ}
    {ℓB aB PB VB descQB descΨB sizeGB depthGB : ℝ} {sizeCB : ℕ → ℝ} {depthCB : ℝ}
    (H : IsSoundIPPRR prot TQ TΨ 1 P TΦ descΦ d k 1 qB ℓB aB PB VB descQB descΨB sizeGB depthGB
      sizeCB depthCB)
    (mm Lm Am PBn Qm Pm : ℕ) (hk : k = 2 ^ mm) (h1 : ℓB ≤ (Lm : ℝ)) (h2 : aB ≤ (Am : ℝ))
    (h3 : PB ≤ (PBn : ℝ)) (h4 : descQB ≤ (Qm : ℝ)) (h5 : descΨB ≤ (Pm : ℝ))
    (ℓ a : ℕ) (hℓ : prot.rounds (ppIPP 1 P descΦ d k 1) = ℓ)
    (ha : prot.msgLen (ppIPP 1 P descΦ d k 1) = a) :
    ℓ ≤ Lm ∧ a ≤ Am ∧ Facts prot TQ TΨ TΦ P (ppIPP 1 P descΦ d k 1) descΦ d k ℓ a PBn
      ((2 * mm + 3) + (2 * Qm + 1) + (2 * Pm + 1)) := by
  subst hℓ ha
  obtain ⟨_, hl, ha, _, hout, hM⟩ := H
  refine ⟨by exact_mod_cast hl.trans h1, by exact_mod_cast ha.trans h2, ?_, ?_⟩
  · intro qs as y hy
    obtain ⟨m, dQ, dP, s, rfl, -, -, -, hmk, -, hQ, hP, -⟩ := hout qs as y hy
    have e1 : dQ.length ≤ Qm := by exact_mod_cast hQ.trans h4
    have e2 : dP.length ≤ Pm := by exact_mod_cast hP.trans h5
    have e3 := countWord_length m mm (hk ▸ hmk)
    simp only [encBin, List.length_append, frame_length]
    omega
  · intro M
    obtain ⟨hp, hc, hs⟩ := hM M
    refine ⟨fun qs => ?_, hc, hs⟩
    obtain ⟨as, t, ht, h⟩ := hp qs
    exact ⟨as, t, ht.trans h3, h⟩

/-! ### The counting argument for one class -/
/-- The prover cannot read the part of `desc` that depends on `w`. -/
lemma prover_blind (M : PrimitiveMachine) (out : Fin M.tapeCount) (k β r Z : ℕ)
    (w w' : Fin r → Bool) (hdr x y : List Bool) (j : ℕ) (qs : List (List Bool)) (t : ℕ)
    (ht : t + y.length + 2 < Z)
    (h : ComputesIn M out
      (proverWord (hdr ++ Encoding.frame (desc k β r Z w)) x j qs) y t) :
    ComputesIn M out (proverWord (hdr ++ Encoding.frame (desc k β r Z w')) x j qs) y t := by
  set pre := Encoding.frame x ++ encBin j ++ Encoding.encodeList id qs ++ hdr
    ++ (List.replicate Z false).foldr (fun b rest => true :: b :: rest) [] with hpre
  have e : ∀ w : Fin r → Bool, proverWord (hdr ++ Encoding.frame (desc k β r Z w)) x j qs
      = pre ++ Encoding.frame (tailD k β r w) := by
    intro w
    unfold proverWord desc
    rw [frame_append, foldr_frame]
    simp only [hpre, List.append_assoc]
  have hlen : t + y.length + 2 < pre.length := by
    have : 2 * Z ≤ pre.length := by
      rw [hpre, List.length_append, foldr_frame_length, List.length_replicate]
      omega
    omega
  rw [e] at h ⊢
  exact blind M out pre _ _ y t hlen h

lemma class_bound (prot : OProtocol) (TQ TΨ TΦ : Transducer) (P : AvgCaseTI.FieldPres)
    (k β r Z d ℓ a PBn Y : ℕ) (hdr : List Bool)
    (G : Finset (Fin r → Bool))
    (H : ∀ w ∈ G, Facts prot TQ TΨ TΦ P (hdr ++ Encoding.frame (desc k β r Z w))
      (desc k β r Z w) d k ℓ a PBn Y)
    (hyes : ∀ v w : Fin r → Bool, v ≠ w →
      PredHolds (AdjoinRoot.root P.f) TΦ (bitsIn P.F (flatMat (xm k β r v))) (desc k β r Z w))
    (hfar : ∀ w : Fin r → Bool, ∀ M' : Fin k → Fin 1 → P.F,
        DeltaCClose d (fun i j => if xm k β r w i j then (1 : P.F) else 0) M' →
        ¬ PredHolds (AdjoinRoot.root P.f) TΦ (flatMat M') (desc k β r Z w))
    (hZ : PBn + a + 2 < Z) :
    G.card ≤ 2 * (2 ^ (a * ℓ) * (2 ^ (Y + 1) + 1)) := by
  classical
  rcases G.eq_empty_or_nonempty with hGe | ⟨ws, hws⟩
  · simp [hGe]
  set pp : (Fin r → Bool) → List Bool := fun w => hdr ++ Encoding.frame (desc k β r Z w) with hpp
  have hans : ∀ (v : Fin r → Bool) (qs : Fin ℓ → List.Vector Bool a),
      ∃ as : Fin ℓ → List.Vector Bool a, ∀ w ∈ G, ∀ j : Fin ℓ, ∃ t,
        ComputesIn prot.proverM prot.proverOut
          (proverWord (pp w) (flatMat (xm k β r v)) j.val ((msgs qs).take (j.val + 1)))
          (as j).toList t := by
    intro v qs
    obtain ⟨as, t, hsum, hc⟩ := ((H ws hws).2 (xm k β r v)).1 qs
    refine ⟨as, fun w _ j => ⟨t j, ?_⟩⟩
    have htj : t j ≤ PBn := by
      have h1 : (t j : ℝ) ≤ ∑ j, (t j : ℝ) :=
        Finset.single_le_sum (f := fun j => (t j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ j)
      exact_mod_cast h1.trans hsum
    refine prover_blind _ _ k β r Z ws w hdr _ _ _ _ _ ?_ (hc j)
    rw [List.Vector.toList_length]
    omega
  choose ans hans using hans
  set vin : (Fin r → Bool) → (Fin ℓ → List.Vector Bool a) → (Fin ℓ → List.Vector Bool a)
      → List Bool := fun w qs as => verifierWord (pp w) (msgs qs) (msgs as) with hvin
  set Acc : (Fin r → Bool) → (Fin r → Bool) → (Fin ℓ → List.Vector Bool a) → Prop :=
    fun v w qs => ∃ y, Outputs prot.verifierM prot.verifierOut (vin w qs (ans v qs)) y ∧
      accepted TQ TΨ P k (xm k β r v) y with hAcc
  have hcomp : ∀ v w, w ∈ G → v ≠ w → ∀ qs, Acc v w qs := by
    intro v w hw hvw qs
    exact ((H w hw).2 (xm k β r v)).2.1 (hyes v w hvw) qs (ans v qs)
      (fun j => hans v qs w hw j)
  have hsound : ∀ w ∈ G,
      (Finset.univ.filter fun qs => Acc w w qs).card * 2 ≤ 2 ^ (ℓ * a) := by
    intro w hw
    let Pstar : List (List Bool) → List.Vector Bool a := fun l =>
      if h : ∃ r' : List.Vector Bool a, ∃ t, ComputesIn prot.proverM prot.proverOut
          (proverWord (pp w) (flatMat (xm k β r w)) (l.length - 1) l) r'.toList t
      then h.choose else List.Vector.replicate a false
    have hP : ∀ qs : Fin ℓ → List.Vector Bool a,
        (fun j : Fin ℓ => Pstar ((msgs qs).take (j.val + 1))) = ans w qs := by
      intro qs
      funext j
      have hl : ((msgs qs).take (j.val + 1)).length - 1 = j.val := by
        have : (msgs qs).length = ℓ := by simp [msgs]
        rw [List.length_take, this]
        have := j.isLt
        omega
      have h0 := hans w qs w hw j
      have hex : ∃ r' : List.Vector Bool a, ∃ t, ComputesIn prot.proverM prot.proverOut
          (proverWord (pp w) (flatMat (xm k β r w)) (((msgs qs).take (j.val + 1)).length - 1)
            ((msgs qs).take (j.val + 1))) r'.toList t := by
        rw [hl]; exact ⟨ans w qs j, h0⟩
      simp only [Pstar, dif_pos hex]
      have hs := hex.choose_spec
      generalize hex.choose = r' at hs ⊢
      obtain ⟨t, ht⟩ := hs
      rw [hl] at ht
      obtain ⟨t', ht'⟩ := h0
      exact Subtype.ext (computesIn_det _ _ _ _ _ _ _ ht ht')
    have := ((H w hw).2 (xm k β r w)).2.2 (hfar w) Pstar
    simp only [hP, pow_one] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  have htot : Fintype.card (Fin ℓ → List.Vector Bool a) = 2 ^ (ℓ * a) := by
    simp [← pow_mul, Nat.mul_comm]
  obtain ⟨qs, hqs⟩ : ∃ qs : Fin ℓ → List.Vector Bool a,
      G.card ≤ 2 * (G.filter fun w => ¬ Acc w w qs).card := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ qs : Fin ℓ → List.Vector Bool a, (G.filter fun w => ¬ Acc w w qs).card
        = ∑ w ∈ G, (Finset.univ.filter fun qs => ¬ Acc w w qs).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlow : G.card * 2 ^ (ℓ * a)
        ≤ 2 * ∑ w ∈ G, (Finset.univ.filter fun qs => ¬ Acc w w qs).card := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun w hw => ?_
      have h1 := hsound w hw
      have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun qs : Fin ℓ → List.Vector Bool a => Acc w w qs)
      rw [Finset.card_univ, htot] at h2
      omega
    have hne : (Finset.univ : Finset (Fin ℓ → List.Vector Bool a)).Nonempty :=
      ⟨fun _ => List.Vector.replicate a false, Finset.mem_univ _⟩
    have hup : ∑ qs : Fin ℓ → List.Vector Bool a, 2 * (G.filter fun w => ¬ Acc w w qs).card
        < ∑ _qs : Fin ℓ → List.Vector Bool a, G.card :=
      Finset.sum_lt_sum_of_nonempty hne fun qs _ => hcon qs
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, htot, smul_eq_mul] at hup
    rw [Nat.mul_comm (2 ^ (ℓ * a))] at hup
    omega
  set R := G.filter fun w => ¬ Acc w w qs with hR
  refine hqs.trans (Nat.mul_le_mul_left 2 ?_)
  let out : (Fin r → Bool) → (Fin ℓ → List.Vector Bool a) → Option (List Bool) := fun w as =>
    if h : ∃ y, Outputs prot.verifierM prot.verifierOut (vin w qs as) y
    then some h.choose else none
  have hout : ∀ w as y, Outputs prot.verifierM prot.verifierOut (vin w qs as) y →
      out w as = some y := by
    intro w as y hy
    have hex : ∃ y, Outputs prot.verifierM prot.verifierOut (vin w qs as) y := ⟨y, hy⟩
    simp only [out, dif_pos hex, Option.some.injEq]
    exact outputs_det _ _ _ _ _ hex.choose_spec hy
  have hout' : ∀ w as y, out w as = some y →
      Outputs prot.verifierM prot.verifierOut (vin w qs as) y := by
    intro w as y hy
    simp only [out] at hy
    split at hy
    · next h =>
      simp only [Option.some.injEq] at hy
      rw [← hy]; exact h.choose_spec
    · cases hy
  let key : (Fin r → Bool) → (Fin ℓ → List.Vector Bool a) × Option (List Bool) :=
    fun w => (ans w qs, out w (ans w qs))
  let keys : Finset ((Fin ℓ → List.Vector Bool a) × Option (List Bool)) :=
    Finset.univ ×ˢ insert none ((shortWords Y).image some)
  have hkeys : keys.card ≤ 2 ^ (a * ℓ) * (2 ^ (Y + 1) + 1) := by
    rw [Finset.card_product, Finset.card_univ, htot, Nat.mul_comm ℓ a]
    refine Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.add_le_add_right (Finset.card_image_le.trans (card_shortWords Y)) 1
  refine le_trans (Finset.card_le_card_of_injOn key ?_ ?_) hkeys
  · intro w hw
    have hwG : w ∈ G := (Finset.mem_filter.1 hw).1
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
    change out w (ans w qs) ∈ _
    cases h : out w (ans w qs) with
    | none => exact Finset.mem_insert_self _ _
    | some y =>
      refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_shortWords _ _ ?_))
      exact (H w hwG).1 qs (ans w qs) y (hout' _ _ _ h)
  · intro w1 h1 w2 h2 heq
    by_contra hne
    obtain ⟨-, hrej⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h1)
    have hG2 := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).1
    obtain ⟨y, hy, hacc⟩ := hcomp w1 w2 hG2 hne qs
    simp only [key, Prod.mk.injEq] at heq
    obtain ⟨hans12, ho⟩ := heq
    have e2 : out w2 (ans w2 qs) = some y := by
      rw [← hans12]; exact hout _ _ _ hy
    exact hrej ⟨y, hout' _ _ _ (ho.trans e2), hacc⟩

/-! ### Polynomially bounded functions -/
def IsP (f : ℕ → ℕ) : Prop := ∃ C E : ℕ, ∀ m, 1 ≤ m → f m ≤ C * m ^ E

lemma isP_const (c : ℕ) : IsP fun _ => c := ⟨c, 0, fun m _ => by simp⟩

lemma isP_id : IsP fun m => m := ⟨1, 1, fun m _ => by simp⟩

lemma isP_add {f g : ℕ → ℕ} (hf : IsP f) (hg : IsP g) : IsP fun m => f m + g m := by
  obtain ⟨C, E, h⟩ := hf
  obtain ⟨C', E', h'⟩ := hg
  refine ⟨C + C', E + E', fun m hm => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((h m hm).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega))))
    ((h' m hm).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega))))

lemma isP_mul {f g : ℕ → ℕ} (hf : IsP f) (hg : IsP g) : IsP fun m => f m * g m := by
  obtain ⟨C, E, h⟩ := hf
  obtain ⟨C', E', h'⟩ := hg
  refine ⟨C * C', E + E', fun m hm => ?_⟩
  refine (Nat.mul_le_mul (h m hm) (h' m hm)).trans_eq ?_
  rw [pow_add]; ring

lemma isP_pow {f : ℕ → ℕ} (hf : IsP f) (n : ℕ) : IsP fun m => f m ^ n := by
  induction n with
  | zero => simpa using isP_const 1
  | succ n ih => simpa only [pow_succ] using isP_mul ih hf

lemma isP_lt {f : ℕ → ℕ} (hf : IsP f) : ∀ᶠ m in Filter.atTop, f m < 2 ^ m := by
  obtain ⟨C, E, h⟩ := hf
  obtain ⟨m0, hm0⟩ := poly_lt_exp C E
  rw [Filter.eventually_atTop]
  exact ⟨max m0 1, fun m hm => lt_of_le_of_lt (h m (le_trans (le_max_right _ _) hm))
    (hm0 m (le_trans (le_max_left _ _) hm))⟩

lemma logb_le_nat (x : ℝ) (n : ℕ) (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.logb 2 x ≤ (n : ℝ) := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]
  exact h

/-! ### The theorem -/
/-- The negation of `DoublyEffIP.Supplement.theorem_4`. -/
theorem not_theorem4 : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∀ (TΦ : Transducer) (cΦ : ℕ), IsLogSpaceUniform TΦ cΦ →
    ∃ (prot : OProtocol) (TQ TΨ : Transducer) (cQ cΨ : ℕ) (CGKR : ℝ) (K : ℕ),
      0 < CGKR ∧ IsSetSpaceUniform TQ cQ ∧ IsLogSpaceUniform TΨ cΨ ∧
      ∀ (σ d k L : ℕ) (P : AvgCaseTI.FieldPres) (descΦ : List Bool) (C : Circuit),
        1 ≤ k → 1 ≤ d → 1 ≤ L →
        IsImpl TΦ (implShape (k * L) descΦ.length) C →
        (∀ M' : Fin k → Fin L → P.F,
          evalCircuit (AdjoinRoot.root P.f) C (flatMat M' ++ bitsIn P.F descΦ) = [0] ∨
          evalCircuit (AdjoinRoot.root P.f) C (flatMat M' ++ bitsIn P.F descΦ) = [1]) →
        (d : ℝ) ≥ 48 * (σ : ℝ) * Real.logb 2 (k : ℝ) →
        (P.q : ℝ) ≥ CGKR * (2 : ℝ) ^ ((σ : ℝ) + 4 * c + 7) *
          (((σ : ℝ) * (d : ℝ) * (L : ℝ) * Real.logb 2 ((P.q : ℝ) * ((k : ℝ) + 1))) ^ c +
            (circuitDepth (k * L + descΦ.length) C : ℝ) * Real.logb 2 (C.gates.length : ℝ) + 1) →
        let D : ℝ := circuitDepth (k * L + descΦ.length) C
        let Sz : ℝ := C.gates.length
        let lg : ℝ := Real.logb 2 ((P.q : ℝ) + (k : ℝ) + (L : ℝ) + 2) ^ K
        let pd : ℝ := (K : ℝ) * ((d : ℝ) + 1) ^ K
        IsSoundIPPRR prot TQ TΨ σ P TΦ descΦ d k L
          ⌈((24 * σ * k : ℕ) : ℝ) / (d : ℝ)⌉₊
          ((K : ℝ) * (D * Real.logb 2 Sz) * lg)
          ((K : ℝ) * ((d : ℝ) * (L : ℝ) + pd) * lg)
          ((K : ℝ) * ((k : ℝ) + (L : ℝ) + (d : ℝ) + Sz + Real.logb 2 (P.q : ℝ) + 1) ^ K)
          ((K : ℝ) * ((d : ℝ) * (L : ℝ) * (D * Real.logb 2 Sz + (descΦ.length : ℝ)) + pd) * lg)
          ((K : ℝ) * pd * lg)
          ((K : ℝ) * ((L : ℝ) + pd) * lg)
          ((K : ℝ) * pd * lg)
          ((K : ℝ) * lg)
          (fun m => (K : ℝ) * ((m : ℝ) * (L : ℝ)) * lg)
          ((K : ℝ) * lg)) := by
  classical
  rintro ⟨c, hc, hyp⟩
  obtain ⟨TΦ, c0, hT⟩ := DoublyEffIP.D4.uniform_circ
  have himpl : ∀ n B : ℕ, IsImpl TΦ (implShape n B) (circ n B) := fun n B => ⟨_, hT n B⟩
  obtain ⟨prot, TQ, TΨ, cQ, cΨ, CGKR, K, hCG, -, -, main⟩ :=
    hyp TΦ c0 (fun n B => ⟨_, hT n B⟩)
  -- polynomial bounds
  set N := ⌈c⌉₊ with hN
  set M0 := ⌈CGKR * (2 : ℝ) ^ ((1 : ℝ) + 4 * c + 7)⌉₊ with hM0
  set DS : ℕ → ℕ := fun m => (2 * m + 8) * (5 * m + 20) with hDS
  set lgn : ℕ → ℕ := fun m => (m + 3) ^ K with hlgn
  set pdn : ℕ → ℕ := fun m => K * (64 * m) ^ K with hpdn
  set Lm : ℕ → ℕ := fun m => K * DS m * lgn m with hLm
  set Am : ℕ → ℕ := fun m => K * (64 * m + pdn m) * lgn m with hAm
  set Qm : ℕ → ℕ := fun m => K * pdn m * lgn m with hQm
  set Pm : ℕ → ℕ := fun m => K * (1 + pdn m) * lgn m with hPm
  set Y : ℕ → ℕ := fun m => (2 * m + 3) + (2 * Qm m + 1) + (2 * Pm m + 1) with hY
  have p64 : IsP fun m => 64 * m := isP_mul (isP_const _) isP_id
  have plin : ∀ a b : ℕ, IsP fun m => a * m + b := fun a b =>
    isP_add (isP_mul (isP_const _) isP_id) (isP_const _)
  have pDS : IsP DS := isP_mul (plin _ _) (plin _ _)
  have plg : IsP lgn := isP_pow (isP_add isP_id (isP_const _)) _
  have ppd : IsP pdn := isP_mul (isP_const _) (isP_pow p64 _)
  have pL : IsP Lm := isP_mul (isP_mul (isP_const _) pDS) plg
  have pA : IsP Am := isP_mul (isP_mul (isP_const _) (isP_add p64 ppd)) plg
  have pQ : IsP Qm := isP_mul (isP_mul (isP_const _) ppd) plg
  have pP : IsP Pm := isP_mul (isP_mul (isP_const _) (isP_add (isP_const _) ppd)) plg
  have pY : IsP Y := isP_add (isP_add (plin _ _) (isP_add (isP_mul (isP_const _) pQ)
    (isP_const _))) (isP_add (isP_mul (isP_const _) pP) (isP_const _))
  have c1 := isP_lt (f := fun m => M0 * ((64 * m * (2 * m + 1)) ^ N + DS m + 1))
    (isP_mul (isP_const _) (isP_add (isP_add (isP_pow (isP_mul p64 (plin _ _)) _) pDS)
      (isP_const _)))
  have c2 := isP_lt (f := fun m => (Am m * Lm m + Lm m + Am m + Y m + 6) * (64 * m))
    (isP_mul (isP_add (isP_add (isP_add (isP_add (isP_mul pA pL) pL) pA) pY) (isP_const _)) p64)
  obtain ⟨m, ⟨hq1, hq2⟩, hm⟩ := ((c1.and c2).and (Filter.eventually_ge_atTop 1)).exists
  -- the instance
  set k := 2 ^ m with hk
  set β := 64 * m with hβ
  set r := k / β with hr
  set d := β - 1 with hd
  have hβ0 : 0 < β := by omega
  have hrbig : Am m * Lm m + Lm m + Am m + Y m + 6 ≤ r := by
    rw [hr, Nat.le_div_iff_mul_le hβ0]
    exact hq2.le
  have hr1 : 1 ≤ r := by omega
  have hβk : β ≤ k := (Nat.one_le_div_iff hβ0).1 hr1
  have hk1 : 1 ≤ k := Nat.one_le_two_pow
  have hd1 : 1 ≤ d := by omega
  obtain ⟨P, hPq, h2, hpow⟩ := exists_pres m (by omega)
  set PBn := K * (k + 1 + d + k * (4 * m + 20) + m + 1) ^ K with hPBn
  set Z := PBn + Am m + 10 with hZ
  set C := circ k (Z + k) with hC
  have hpos : ∀ j : Fin r, j.val * β < k := by
    intro j
    have h1 : (j.val + 1) * β ≤ r * β := Nat.mul_le_mul_right _ j.isLt
    have h3 : r * β ≤ k := Nat.div_mul_le_self _ _
    rw [add_mul] at h1
    omega
  set pos : Fin r → Fin k := fun j => ⟨j.val * β, hpos j⟩ with hpos'
  have heval : ∀ (Mv : Fin k → P.F) (w : Fin r → Bool),
      evalCircuit (AdjoinRoot.root P.f) C (List.ofFn Mv ++ bitsIn P.F (desc k β r Z w))
        = [if Good β Mv then (∏ j : Fin r, (Mv (pos j) + bitF (!(w j)))) + 1 else 0] :=
    fun Mv w => eval_pred _ m k β r Z hm hk hβ hβk hr h2 hpow Mv w pos (fun _ => rfl)
  have hpred : ∀ (Mv : Fin k → P.F) (w : Fin r → Bool),
      PredHolds (AdjoinRoot.root P.f) TΦ (List.ofFn Mv) (desc k β r Z w) ↔
        [if Good β Mv then (∏ j : Fin r, (Mv (pos j) + bitF (!(w j)))) + 1 else 0]
          = ([1] : List P.F) := by
    intro Mv w
    unfold PredHolds
    rw [List.length_ofFn, desc_length, ← heval]
    constructor
    · rintro ⟨C', hC', he⟩
      rwa [isImpl_det _ _ _ _ hC' (himpl _ _)] at he
    · intro he
      exact ⟨C, himpl _ _, he⟩
  have h11 : (1 : P.F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  have hbit01 : ∀ x y : P.F, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (x + y = 0 ∨ x + y = 1) := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [h11]
  have hbitF : ∀ b : Bool, (bitF b : P.F) = 0 ∨ (bitF b : P.F) = 1 := by
    intro b; cases b <;> simp [bitF]
  have hbit2 : ∀ a b : Bool, (bitF a : P.F) + bitF (!b) = if a = b then 1 else 0 := by
    intro a b; cases a <;> cases b <;> simp [bitF, h11]
  have hyes : ∀ v w : Fin r → Bool, v ≠ w →
      PredHolds (AdjoinRoot.root P.f) TΦ (bitsIn P.F (flatMat (xm k β r v)))
        (desc k β r Z w) := by
    intro v w hvw
    rw [flatMat_one, bitsIn_ofFn, hpred]
    have hgood : Good β (fun i => (bitF (xm k β r v i 0) : P.F)) := by
      intro i
      refine ⟨?_, hbitF _⟩
      have : β * (i.val / β) / β = i.val / β := Nat.mul_div_cancel_left _ hβ0
      simp only [xm, this]
    have hprod : (∏ j : Fin r, ((bitF (xm k β r v (pos j) 0) : P.F) + bitF (!(w j)))) = 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hvw
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have e : (pos j).val / β = j.val := Nat.mul_div_cancel _ hβ0
      have e' : xm k β r v (pos j) 0 = v j := by
        simp only [xm, e, j.isLt, dif_pos]
      rw [e', hbit2, if_neg hj]
    rw [if_pos hgood, hprod, zero_add]
  have hfar : ∀ w : Fin r → Bool, ∀ M' : Fin k → Fin 1 → P.F,
      DeltaCClose d (fun i j => if xm k β r w i j then (1 : P.F) else 0) M' →
      ¬ PredHolds (AdjoinRoot.root P.f) TΦ (flatMat M') (desc k β r Z w) := by
    intro w M' hclose hP
    rw [flatMat_one, hpred] at hP
    simp only [List.cons.injEq, and_true] at hP
    split at hP
    swap
    · exact zero_ne_one hP
    next hgood =>
    have hfac : ∀ j : Fin r, M' (pos j) 0 + bitF (!(w j)) = 1 := by
      intro j
      have hM : M' (pos j) 0 = bitF (w j) := by
        by_contra hne
        have hlt : ∀ t : Fin β, j.val * β + t.val < k := by
          intro t
          have h1 : (j.val + 1) * β ≤ r * β := Nat.mul_le_mul_right _ j.isLt
          have h3 : r * β ≤ k := Nat.div_mul_le_self _ _
          rw [add_mul] at h1
          have := t.isLt
          omega
        have hdiv : ∀ t : Fin β, (j.val * β + t.val) / β = j.val := by
          intro t
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hβ0, Nat.div_eq_of_lt t.isLt, zero_add]
        have hrow : ∀ t : Fin β,
            (if xm k β r w ⟨j.val * β + t.val, hlt t⟩ 0 then (1 : P.F) else 0)
              ≠ M' ⟨j.val * β + t.val, hlt t⟩ 0 := by
          intro t h
          have e1 : xm k β r w ⟨j.val * β + t.val, hlt t⟩ 0 = w j := by
            simp only [xm, hdiv t, j.isLt, dif_pos]
          have e2 : M' ⟨j.val * β + t.val, hlt t⟩ 0 = M' (pos j) 0 := by
            refine (hgood ⟨j.val * β + t.val, hlt t⟩).1.trans ?_
            have : (⟨β * ((j.val * β + t.val) / β),
                lt_of_le_of_lt (Nat.mul_div_le _ _) (hlt t)⟩ : Fin k) = pos j := by
              apply Fin.ext
              change β * ((j.val * β + t.val) / β) = j.val * β
              rw [hdiv t, Nat.mul_comm]
            exact congrArg (fun i => M' i 0) this
          rw [e1, e2] at h
          exact hne h.symm
        have hcard : β ≤ d := by
          refine le_trans ?_ (hclose 0)
          have : Function.Injective (fun t : Fin β =>
              (⟨⟨j.val * β + t.val, hlt t⟩, hrow t⟩ :
                {i : Fin k // (if xm k β r w i 0 then (1 : P.F) else 0) ≠ M' i 0})) := by
            intro s t h
            simp only [Subtype.mk.injEq, Fin.mk.injEq] at h
            exact Fin.ext (by omega)
          simpa using Nat.card_le_card_of_injective _ this
        omega
      rw [hM, hbit2, if_pos rfl]
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_const_one, h11] at hP
    exact zero_ne_one hP
  have h01 : ∀ (w : Fin r → Bool) (M' : Fin k → Fin 1 → P.F),
      evalCircuit (AdjoinRoot.root P.f) C (flatMat M' ++ bitsIn P.F (desc k β r Z w)) = [0] ∨
      evalCircuit (AdjoinRoot.root P.f) C (flatMat M' ++ bitsIn P.F (desc k β r Z w)) = [1] := by
    intro w M'
    rw [flatMat_one, heval]
    simp only [List.cons.injEq, and_true]
    split
    · next hgood =>
      refine hbit01 _ _ ?_ (Or.inr rfl)
      refine Finset.prod_induction _ (fun x : P.F => x = 0 ∨ x = 1) ?_ (Or.inr rfl)
        (fun j _ => hbit01 _ _ (hgood (pos j)).2 (hbitF _))
      rintro x y (rfl | rfl) hy
      · exact Or.inl (zero_mul _)
      · rwa [one_mul]
    · exact Or.inl rfl
  -- numeric facts
  have hqR : (P.q : ℝ) = (2 : ℝ) ^ m := by rw [hPq]; push_cast; rfl
  have hkR : (k : ℝ) = (2 : ℝ) ^ m := by rw [hk]; push_cast; rfl
  have hdep : circuitDepth (k + (Z + k)) C ≤ 2 * m + 8 :=
    circ_depth k (Z + k) m hk hm hβk
  obtain ⟨hS, hS1⟩ := circ_size k (Z + k) m hk hm hβk
  rw [← hC] at hS hS1
  have hSR1 : (1 : ℝ) ≤ (C.gates.length : ℝ) := by exact_mod_cast hS1
  have hlogS0 : 0 ≤ Real.logb 2 (C.gates.length : ℝ) := Real.logb_nonneg (by norm_num) hSR1
  have hlogS : Real.logb 2 (C.gates.length : ℝ) ≤ ((5 * m + 20 : ℕ) : ℝ) := by
    refine logb_le_nat _ _ (by linarith) ?_
    have : C.gates.length ≤ 2 ^ (5 * m + 20) := by
      refine hS.trans ?_
      rw [show 5 * m + 20 = m + (4 * m + 20) by omega, pow_add, ← hk]
      exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    exact_mod_cast this
  have hDS : (circuitDepth (k + (Z + k)) C : ℝ) * Real.logb 2 (C.gates.length : ℝ)
      ≤ (DS m : ℝ) := by
    have h1 : (circuitDepth (k + (Z + k)) C : ℝ) ≤ ((2 * m + 8 : ℕ) : ℝ) := by
      exact_mod_cast hdep
    refine (mul_le_mul h1 hlogS hlogS0 (Nat.cast_nonneg _)).trans_eq ?_
    simp only [hDS, Nat.cast_mul]
  have hlogq : Real.logb 2 (P.q : ℝ) = (m : ℝ) := by
    rw [hqR, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlg0 : 0 ≤ Real.logb 2 ((P.q : ℝ) + (k : ℝ) + ((1 : ℕ) : ℝ) + 2) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have h1 : (0 : ℝ) ≤ (P.q : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    push_cast; linarith
  have hlg : Real.logb 2 ((P.q : ℝ) + (k : ℝ) + ((1 : ℕ) : ℝ) + 2) ^ K ≤ (lgn m : ℝ) := by
    have h : Real.logb 2 ((P.q : ℝ) + (k : ℝ) + ((1 : ℕ) : ℝ) + 2) ≤ ((m + 3 : ℕ) : ℝ) := by
      refine logb_le_nat _ _ (by positivity) ?_
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [hqR, hkR, pow_add]; push_cast; linarith
    refine (pow_le_pow_left₀ hlg0 h K).trans_eq ?_
    simp only [hlgn, Nat.cast_pow]
  have hdR : (d : ℝ) + 1 = ((64 * m : ℕ) : ℝ) := by
    have : d + 1 = 64 * m := by omega
    exact_mod_cast this
  have hdle : (d : ℝ) ≤ ((64 * m : ℕ) : ℝ) := by rw [← hdR]; linarith
  have hpd : (K : ℝ) * ((d : ℝ) + 1) ^ K = (pdn m : ℝ) := by
    rw [hdR]; simp only [hpdn, Nat.cast_mul, Nat.cast_pow]
  have hdcond : (d : ℝ) ≥ 48 * ((1 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) := by
    rw [hkR, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have : 48 * m ≤ d := by omega
    have : ((48 * m : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hqcond : (P.q : ℝ) ≥ CGKR * (2 : ℝ) ^ (((1 : ℕ) : ℝ) + 4 * c + 7) *
      ((((1 : ℕ) : ℝ) * (d : ℝ) * ((1 : ℕ) : ℝ) *
          Real.logb 2 ((P.q : ℝ) * ((k : ℝ) + 1))) ^ c +
        (circuitDepth (k + (Z + k)) C : ℝ) * Real.logb 2 (C.gates.length : ℝ) + 1) := by
    have h1m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hx2 : (2 : ℝ) ≤ (P.q : ℝ) * ((k : ℝ) + 1) := by
      rw [hqR, hkR]; nlinarith
    have hl1 : 1 ≤ Real.logb 2 ((P.q : ℝ) * ((k : ℝ) + 1)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
      exact hx2
    have hl2 : Real.logb 2 ((P.q : ℝ) * ((k : ℝ) + 1)) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      refine logb_le_nat _ _ (by linarith) ?_
      rw [hqR, hkR, show 2 * m + 1 = m + (m + 1) by omega, pow_add 2 m (m + 1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [pow_succ]; linarith
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    set x := ((1 : ℕ) : ℝ) * (d : ℝ) * ((1 : ℕ) : ℝ) *
      Real.logb 2 ((P.q : ℝ) * ((k : ℝ) + 1)) with hx
    have hx' : x = (d : ℝ) * Real.logb 2 ((P.q : ℝ) * ((k : ℝ) + 1)) := by
      rw [hx]; simp
    have hx1 : 1 ≤ x := by
      rw [hx']; exact one_le_mul_of_one_le_of_one_le hd1R hl1
    have hxle : x ≤ ((64 * m * (2 * m + 1) : ℕ) : ℝ) := by
      rw [hx', Nat.cast_mul (64 * m)]
      exact mul_le_mul hdle hl2 (by linarith) (Nat.cast_nonneg _)
    have hxc : x ^ c ≤ ((64 * m * (2 * m + 1) : ℕ) : ℝ) ^ N := by
      have h1 : x ^ c ≤ x ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil c)
      rw [Real.rpow_natCast] at h1
      exact h1.trans (pow_le_pow_left₀ (by linarith) hxle N)
    have hM : CGKR * (2 : ℝ) ^ (((1 : ℕ) : ℝ) + 4 * c + 7) ≤ (M0 : ℝ) := by
      rw [Nat.cast_one]; exact Nat.le_ceil _
    have hsum0 : 0 ≤ x ^ c +
        (circuitDepth (k + (Z + k)) C : ℝ) * Real.logb 2 (C.gates.length : ℝ) + 1 := by
      have h1 : 0 ≤ x ^ c := Real.rpow_nonneg (by linarith) _
      have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (circuitDepth (k + (Z + k)) C)) hlogS0
      linarith
    have htot : (M0 : ℝ) * (((64 * m * (2 * m + 1) : ℕ) : ℝ) ^ N + (DS m : ℝ) + 1)
        ≤ (P.q : ℝ) := by
      have : M0 * ((64 * m * (2 * m + 1)) ^ N + DS m + 1) ≤ P.q := by
        rw [hPq]; exact hq1.le
      exact_mod_cast this
    refine le_trans (mul_le_mul hM ?_ hsum0 (Nat.cast_nonneg _)) htot
    linarith
  -- the facts for each `w`
  set hdr := encBin 1 ++ encFieldPres P ++ encBin d ++ encBin k ++ encBin 1 with hhdr
  have hpp : ∀ w : Fin r → Bool, ppIPP 1 P (desc k β r Z w) d k 1
      = hdr ++ Encoding.frame (desc k β r Z w) := fun w => rfl
  have hF : ∀ (w : Fin r → Bool) (ℓ a : ℕ),
      prot.rounds (hdr ++ Encoding.frame (desc k β r Z w)) = ℓ →
      prot.msgLen (hdr ++ Encoding.frame (desc k β r Z w)) = a →
      ℓ ≤ Lm m ∧ a ≤ Am m ∧ Facts prot TQ TΨ TΦ P (hdr ++ Encoding.frame (desc k β r Z w))
        (desc k β r Z w) d k ℓ a PBn (Y m) := by
    intro w ℓ a hℓ ha
    have hlen : (desc k β r Z w).length = Z + k := desc_length _ _ _ _ _
    have H := main 1 d k 1 P (desc k β r Z w) C hk1 hd1 le_rfl
      (by rw [mul_one, hlen]; exact himpl _ _) (h01 w) hdcond
      (by rw [mul_one, hlen]; exact hqcond)
    rw [← hpp] at hℓ ha ⊢
    refine extract H m (Lm m) (Am m) PBn (Qm m) (Pm m) hk ?_ ?_ ?_ ?_ ?_ ℓ a hℓ ha
    · rw [mul_one, hlen]
      have e : (Lm m : ℝ) = (K : ℝ) * (DS m : ℝ) * (lgn m : ℝ) := by
        simp only [hLm, Nat.cast_mul]
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hDS (Nat.cast_nonneg _)) hlg
        (pow_nonneg hlg0 _) (by positivity)
    · rw [hpd]
      have e : (Am m : ℝ) = (K : ℝ) * (((64 * m : ℕ) : ℝ) + (pdn m : ℝ)) * (lgn m : ℝ) := by
        simp only [hAm, Nat.cast_mul, Nat.cast_add]
      rw [e]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
        hlg (pow_nonneg hlg0 _) (by positivity)
      rw [Nat.cast_one, mul_one]
      exact hdle
    · have e : (PBn : ℝ) = (K : ℝ) * ((k : ℝ) + ((1 : ℕ) : ℝ) + (d : ℝ)
          + ((k * (4 * m + 20) : ℕ) : ℝ) + (m : ℝ) + 1) ^ K := by
        rw [hPBn]; push_cast; rfl
      rw [e, hlogq]
      have hSR : (C.gates.length : ℝ) ≤ ((k * (4 * m + 20) : ℕ) : ℝ) := by exact_mod_cast hS
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ K)
        (Nat.cast_nonneg _)
      linarith
    · rw [hpd]
      have e : (Qm m : ℝ) = (K : ℝ) * (pdn m : ℝ) * (lgn m : ℝ) := by
        simp only [hQm, Nat.cast_mul]
      rw [e]
      exact mul_le_mul_of_nonneg_left hlg (by positivity)
    · rw [hpd]
      have e : (Pm m : ℝ) = (K : ℝ) * (((1 : ℕ) : ℝ) + (pdn m : ℝ)) * (lgn m : ℝ) := by
        simp only [hPm, Nat.cast_mul, Nat.cast_add]
      rw [e]
      exact mul_le_mul_of_nonneg_left hlg (by positivity)
  -- classes of `w` with the same round count and message length
  let f : (Fin r → Bool) → ℕ × ℕ := fun w =>
    (prot.rounds (hdr ++ Encoding.frame (desc k β r Z w)),
      prot.msgLen (hdr ++ Encoding.frame (desc k β r Z w)))
  let tgt : Finset (ℕ × ℕ) := Finset.range (Lm m + 1) ×ˢ Finset.range (Am m + 1)
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin r → Bool)), f w ∈ tgt := by
    intro w _
    have h := hF w _ _ rfl rfl
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h.1),
      Finset.mem_range.2 (Nat.lt_succ_of_le h.2.1)⟩
  set bound := 2 * (2 ^ (Am m * Lm m) * (2 ^ (Y m + 1) + 1)) with hbound
  have hfib : ∀ p ∈ tgt, (Finset.univ.filter fun w => f w = p).card ≤ bound := by
    rintro ⟨ℓ, a⟩ hp
    obtain ⟨hℓ, ha⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_range] at hℓ ha
    have h := class_bound prot TQ TΨ TΦ P k β r Z d ℓ a PBn (Y m) hdr
      (Finset.univ.filter fun w => f w = (ℓ, a))
      (fun w hw => by
        have := (Finset.mem_filter.1 hw).2
        simp only [f, Prod.mk.injEq] at this
        exact (hF w ℓ a this.1 this.2).2.2)
      hyes hfar (by omega)
    refine h.trans ?_
    rw [hbound]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have htotal := Finset.card_le_mul_card_image_of_maps_to hmaps bound hfib
  have hcard : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
  have htgt : tgt.card = (Lm m + 1) * (Am m + 1) := by simp [tgt]
  rw [hcard, htgt] at htotal
  have hup : bound * ((Lm m + 1) * (Am m + 1))
      ≤ 2 ^ (Am m * Lm m + Lm m + Am m + Y m + 5) := by
    have h2' : 2 ^ (Y m + 1) + 1 ≤ 2 ^ (Y m + 2) := by
      rw [pow_succ 2 (Y m + 1)]; have := Nat.one_le_two_pow (n := Y m + 1); omega
    have h3 : Lm m + 1 ≤ 2 ^ (Lm m + 1) := (Nat.lt_two_pow_self).le
    have h4 : Am m + 1 ≤ 2 ^ (Am m + 1) := (Nat.lt_two_pow_self).le
    calc bound * ((Lm m + 1) * (Am m + 1))
        ≤ 2 * (2 ^ (Am m * Lm m) * 2 ^ (Y m + 2)) * (2 ^ (Lm m + 1) * 2 ^ (Am m + 1)) := by
          rw [hbound]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2'))
            (Nat.mul_le_mul h3 h4)
      _ = 2 ^ (1 + Am m * Lm m + (Y m + 2) + (Lm m + 1) + (Am m + 1)) := by
          simp only [pow_add, pow_one]; ring
      _ ≤ 2 ^ (Am m * Lm m + Lm m + Am m + Y m + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : Am m * Lm m + Lm m + Am m + Y m + 5 < r := by omega
  exact absurd (htotal.trans hup) (not_le.2 (Nat.pow_lt_pow_right (by omega) hlt))

end DoublyEffIP.D4.PartM
end

section
set_option autoImplicit false
open TreeEdgeRankPC
namespace DoublyEffIP.D4
open DoublyEffIP DoublyEffIP.Supplement
alias not_theorem4 := DoublyEffIP.D4.PartM.not_theorem4

end DoublyEffIP.D4
end

theorem solution : type_of% @DoublyEffIP.D4.not_theorem4 := @DoublyEffIP.D4.not_theorem4
