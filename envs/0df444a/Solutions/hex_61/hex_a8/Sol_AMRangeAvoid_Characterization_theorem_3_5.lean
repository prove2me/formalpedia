-- Prove2me | solution 1 for AMRangeAvoid.Characterization.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:33:12.55189+00:00
-- url     : https://prove2.me/submissions/cd458080-c725-45a3-acf1-2b99e5449c57

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Mathlib.Computability.TuringMachine.Computable
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

structure GP where
  n : ℕ
  c : ℕ
  d : ℕ
  N : ℕ
  k : ℕ
  R : ℕ
  ell : ℕ
  t : ℕ
  h : ℕ
  G : ℕ

namespace GP
variable (p : GP)

def W : ℕ := p.h + p.d * p.c + p.k * p.N

def U : ℕ := p.ell * p.R + p.t * p.W

def Q : ℕ := p.t * p.R

def m : ℕ := p.Q - 1
def offNeg : ℕ := p.d * p.G
def offEq : ℕ := p.offNeg + p.h
def offX : ℕ := p.offEq + p.ell * (p.h + 1)
def offS : ℕ := p.offX + p.k * (1 + 5 * p.N)

def BS : ℕ := p.offS + p.R * (2 * p.ell + 5)
def Bb (i : ℕ) : ℕ := p.m + i * p.BS

def inShift (j q : ℕ) : ℕ := j * p.R + q
def inBlk (i : ℕ) : ℕ := p.ell * p.R + i * p.W
def inIdx (i b : ℕ) : ℕ := p.inBlk i + b
def inU (i a : ℕ) : ℕ := p.inBlk i + p.h + a * p.c
def inA (i q : ℕ) : ℕ := p.inBlk i + p.h + p.d * p.c + q

def wNeg (i b : ℕ) : ℕ := p.Bb i + p.offNeg + b
def eqG (i j b : ℕ) : ℕ := p.Bb i + p.offEq + j * (p.h + 1) + b
def eqWire (i j : ℕ) : ℕ := p.eqG i j p.h
def xG (i r e : ℕ) : ℕ := p.Bb i + p.offX + r * (1 + 5 * p.N) + e
def sG (i q e : ℕ) : ℕ := p.Bb i + p.offS + q * (2 * p.ell + 5) + e
def outWire (i q : ℕ) : ℕ := p.sG i q (2 * p.ell + 4)
end GP

def shiftGate (off ib : ℕ) : Gate → Gate
  | .const b => .const b
  | .input j => .input (ib + j)
  | .neg j => .neg (j + off)
  | .conj j j' => .conj (j + off) (j' + off)
  | .disj j j' => .disj (j + off) (j' + off)

def sWire (p : GP) (co : List ℕ) (i col : ℕ) : ℕ :=
  p.Bb i + (col / p.n) * p.G + co.getD (col % p.n) 0

def valWire (p : GP) (i q : ℕ) : ℕ :=
  if q < p.k * p.N then p.inA i q else p.xG i (q - p.k * p.N) (5 * p.N)

def copyGates (p : GP) (cg : List Gate) (i : ℕ) : List Gate :=
  (List.range p.d).flatMap (fun a => cg.map (shiftGate (p.Bb i + a * p.G) (p.inU i a)))

def negGates (p : GP) (i : ℕ) : List Gate :=
  (List.range p.h).map (fun b => .neg (p.inIdx i b))

def eqGates (p : GP) (i : ℕ) : List Gate :=
  (List.range p.ell).flatMap (fun j => .const true :: (List.range p.h).map (fun b =>
    .conj (p.eqG i j b) (if j.testBit b then p.inIdx i b else p.wNeg i b)))

def xorRow (p : GP) (co : List ℕ) (i r : ℕ) : List Gate :=
  .const false :: (List.range p.N).flatMap (fun col =>
    [.conj (p.inA i (r * p.N + col)) (sWire p co i col),
     .disj (p.xG i r (5 * col)) (p.xG i r (5 * col + 1)),
     .conj (p.xG i r (5 * col)) (p.xG i r (5 * col + 1)),
     .neg (p.xG i r (5 * col + 3)),
     .conj (p.xG i r (5 * col + 2)) (p.xG i r (5 * col + 4))])

def xorGates (p : GP) (co : List ℕ) (i : ℕ) : List Gate :=
  (List.range p.k).flatMap (xorRow p co i)

def selRow (p : GP) (i q : ℕ) : List Gate :=
  .const false :: ((List.range p.ell).flatMap (fun j =>
    [.conj (p.eqWire i j) (p.inShift j q),
     .disj (p.sG i q (2 * j)) (p.sG i q (2 * j + 1))]) ++
    [.disj (valWire p i q) (p.sG i q (2 * p.ell)),
     .conj (valWire p i q) (p.sG i q (2 * p.ell)),
     .neg (p.sG i q (2 * p.ell + 2)),
     .conj (p.sG i q (2 * p.ell + 1)) (p.sG i q (2 * p.ell + 3))])

def selGates (p : GP) (i : ℕ) : List Gate :=
  (List.range p.R).flatMap (selRow p i)

def blockGates (p : GP) (cg : List Gate) (co : List ℕ) (i : ℕ) : List Gate :=
  copyGates p cg i ++ negGates p i ++ eqGates p i ++ xorGates p co i ++ selGates p i

def buildGates (p : GP) (cg : List Gate) (co : List ℕ) : List Gate :=
  (List.range p.m).map Gate.input ++ (List.range p.t).flatMap (blockGates p cg co)

def buildOutputs (p : GP) : List ℕ :=
  (List.range p.t).flatMap (fun i => (List.range p.R).map (p.outWire i))

def buildCircuit (p : GP) (cg : List Gate) (co : List ℕ) : Circuit :=
  ⟨p.m, buildGates p cg co, buildOutputs p⟩

def gpOf (I : SSLBInstance) : GP :=
  let a := parameters I
  ⟨I.n, ceilLog2 I.threshold, a.d, a.N, a.k, a.R, a.ell, a.t, a.h, I.cover.gates.length⟩

def trivialCircuit : Circuit := ⟨0, [.const false], [0]⟩

def circOf (I : SSLBInstance) : Circuit :=
  if (gpOf I).U + 1 ≤ (gpOf I).Q then buildCircuit (gpOf I) I.cover.gates I.cover.outputs
  else trivialCircuit

def fCirc (x : Bits) : Circuit :=
  match decodeSSLB x with
  | some I => circOf I
  | none => trivialCircuit

def f35 (x : Bits) : Bits := (fCirc x).code

def g35 (x y : Bits) : Bits :=
  y.take (protocolBound x.length) ++ List.replicate (protocolBound x.length - y.length) false

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM

def gateTriple : Gate → ℕ × ℕ × ℕ
  | .const b => (0, b.toNat, 0)
  | .input i => (1, i, 0)
  | .neg i => (2, i, 0)
  | .conj i j => (3, i, j)
  | .disj i j => (4, i, j)

def gateOfTriple : ℕ × ℕ × ℕ → Gate
  | (0, b, _) => .const (b == 1)
  | (1, i, _) => .input i
  | (2, i, _) => .neg i
  | (3, i, j) => .conj i j
  | (4, i, j) => .disj i j
  | _ => .const false

theorem gateOfTriple_gateTriple (g : Gate) : gateOfTriple (gateTriple g) = g := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem gateTriple_injective : Function.Injective gateTriple :=
  fun a b h => by rw [← gateOfTriple_gateTriple a, h, gateOfTriple_gateTriple]

def encGate : Gate ↪ List Bool :=
  ⟨fun g => encPair encNat (encPair encNat encNat) (gateTriple g),
    fun _ _ h => gateTriple_injective ((encPair encNat (encPair encNat encNat)).injective h)⟩

def circTriple (C : Circuit) : ℕ × List Gate × List ℕ := (C.inputs, C.gates, C.outputs)

theorem circTriple_injective : Function.Injective circTriple := by
  intro a b h
  cases a; cases b
  simp only [circTriple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2; subst h3; rfl

abbrev encCircTriple : ℕ × List Gate × List ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList encGate) (encList encNat))

def encCircuit : Circuit ↪ List Bool :=
  ⟨fun C => encCircTriple (circTriple C),
    fun _ _ h => circTriple_injective (encCircTriple.injective h)⟩

def sslbTuple (I : SSLBInstance) : ℕ × ℕ × ℕ × Circuit × Circuit :=
  (I.n, I.witness, I.threshold, I.membership, I.cover)

theorem sslbTuple_injective : Function.Injective sslbTuple := by
  intro a b h
  cases a; cases b
  simp only [sslbTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl

abbrev encSSLBTuple : ℕ × ℕ × ℕ × Circuit × Circuit ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encCircuit encCircuit)))

def encSSLB : SSLBInstance ↪ List Bool :=
  ⟨fun I => encSSLBTuple (sslbTuple I),
    fun _ _ h => sslbTuple_injective (encSSLBTuple.injective h)⟩

end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some

theorem polyTime_tee {f : Bits → Bits} (hf : PolyTime f) : PolyTime (fun x => x ++ f x) := by
  obtain ⟨h⟩ := Turing.TM2ComputableInPolyTime.tee hf.some
  exact ⟨{ h with outputsFun := fun a => h.outputsFun a }⟩

def TOOLS_readUnaryImpl (b : Bits) : Option (ℕ × Bits) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none

theorem TOOLS_readUnary_eq (b : Bits) : readUnary b = TOOLS_readUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, TOOLS_readUnaryImpl]
    · simp only [readUnary, ih, TOOLS_readUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]

theorem readUnary_ptime :
    ComputableTidilyInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have : readUnary = TOOLS_readUnaryImpl := funext TOOLS_readUnary_eq
  rw [this]
  unfold TOOLS_readUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : Bits => b) encBits (encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : Bits => b.idxOf false) encBits encUnary :=
    idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi

theorem frame_ptime : ComputableTidilyInPolyTime frame encBits encBits := by
  unfold frame
  refine bitsAppend (bitsAppend ((bitsReplicate true).comp length_bits) (const [false])) id'

def TOOLS_readFrameImpl (b : Bits) : Option (Bits × Bits) :=
  (readUnary b).elim none (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)

theorem TOOLS_readFrame_eq (b : Bits) : readFrame b = TOOLS_readFrameImpl b := by
  unfold readFrame TOOLS_readFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]

theorem readFrame_ptime :
    ComputableTidilyInPolyTime readFrame encBits (encOption (encPair encBits encBits)) := by
  have : readFrame = TOOLS_readFrameImpl := funext TOOLS_readFrame_eq
  rw [this]
  unfold TOOLS_readFrameImpl
  refine optionElimWithInput readUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))

def TOOLS_readFramesStep (k : ℕ) (p : Bits × (Bits × Bits)) : Option (List Bits × Bits) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))

theorem TOOLS_readFrames_succ_eq (k : ℕ) (b : Bits) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) := by
  simp only [readFrames, TOOLS_readFramesStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]

theorem readFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) encBits
      (encOption (encPair (encList encBits) encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) :=
      funext (TOOLS_readFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput readFrame_ptime (const none) ?_
    unfold TOOLS_readFramesStep
    have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.1.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        (encList encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.2)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)

theorem tupleCode_ptime : ComputableTidilyInPolyTime tupleCode (encList encBits) encBits := by
  unfold tupleCode
  exact bitsFlatten (map frame_ptime)

theorem natCode_ptime : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  exact frame_ptime.comp natBits

theorem TOOLS_bitsNat_eq_ofBits (b : Bits) : bitsNat b = ofBits b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [bitsNat, ofBits, List.foldr_cons] at *
    rw [ih]; cases a <;> simp [Nat.bit] <;> omega

theorem bitsNat_ptime : ComputableTidilyInPolyTime bitsNat encBits encNat := by
  have : bitsNat = ofBits := funext TOOLS_bitsNat_eq_ofBits
  rw [this]; exact bitsToNat

def TOOLS_readNatImpl (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if decide ((bitsNat p.1).bits = p.1) then some (bitsNat p.1, p.2) else none)

theorem TOOLS_readNat_eq (b : Bits) : readNat b = TOOLS_readNatImpl b := by
  unfold readNat TOOLS_readNatImpl
  rcases readFrame b with _ | ⟨pl, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : (bitsNat pl).bits = pl <;> simp [h]

theorem readNat_ptime :
    ComputableTidilyInPolyTime readNat encBits (encOption (encPair encNat encBits)) := by
  have : readNat = TOOLS_readNatImpl := funext TOOLS_readNat_eq
  rw [this]
  unfold TOOLS_readNatImpl
  refine optionElimWithInput readFrame_ptime (const none) ?_
  have hp : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
  have hn := bitsNat_ptime.comp hp
  refine ite' (decide_eq' (natBits.comp hn) hp) ?_ (const none)
  exact (optionSome _).comp (hn.prod hr)

end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem A_gateTriple_ptime : ComputableTidilyInPolyTime gateTriple encGate encNat3 :=
  of_eq fun _ => rfl

def gateNorm (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.1 = 0 then (0, if t.2.1 = 1 then 1 else 0, 0)
  else if t.1 = 1 then (1, t.2.1, 0)
  else if t.1 = 2 then (2, t.2.1, 0)
  else if t.1 = 3 then (3, t.2.1, t.2.2)
  else if t.1 = 4 then (4, t.2.1, t.2.2)
  else (0, 0, 0)

theorem gateTriple_gateOfTriple (t : ℕ × ℕ × ℕ) : gateTriple (gateOfTriple t) = gateNorm t := by
  obtain ⟨a, b, c⟩ := t
  rcases a with _ | _ | _ | _ | _ | a
  · by_cases hb : b = 1
    · subst hb; rfl
    · simp [gateOfTriple, gateTriple, gateNorm, hb]
  all_goals rfl

theorem gateNorm_ptime : ComputableTidilyInPolyTime gateNorm encNat3 encNat3 := by
  unfold gateNorm
  fun_prop

theorem A_gateOfTriple_ptime : ComputableTidilyInPolyTime gateOfTriple encNat3 encGate :=
  gateNorm_ptime.of_enc_eq fun t => by
    show encNat3 (gateTriple (gateOfTriple t)) = encNat3 (gateNorm t)
    rw [gateTriple_gateOfTriple]

theorem A_circTriple_ptime : ComputableTidilyInPolyTime circTriple encCircuit encCircTriple :=
  of_eq fun _ => rfl
theorem A_circMk_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2)
      encCircTriple encCircuit := of_eq fun _ => rfl
theorem A_sslbTuple_ptime : ComputableTidilyInPolyTime sslbTuple encSSLB encSSLBTuple :=
  of_eq fun _ => rfl
theorem A_sslbMk_ptime :
    ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ × ℕ × Circuit × Circuit => SSLBInstance.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encSSLBTuple encSSLB := of_eq fun _ => rfl

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem B_inputs {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).inputs) encIn encUnary :=
  ((fst _ _).comp A_circTriple_ptime).comp hf
theorem B_gates {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).gates) encIn (encList encGate) :=
  (((fst _ _).comp (snd _ _)).comp A_circTriple_ptime).comp hf
theorem B_outputs {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).outputs) encIn (encList encNat) :=
  (((snd _ _).comp (snd _ _)).comp A_circTriple_ptime).comp hf
theorem B_triple {f : γ → Gate} (hf : ComputableTidilyInPolyTime f encIn encGate) :
    ComputableTidilyInPolyTime (fun x => gateTriple (f x)) encIn encNat3 :=
  A_gateTriple_ptime.comp hf

theorem B_ifTag {β : Type} {encB : β ↪ List Bool} (k : ℕ) {t : γ → ℕ} {yes no : γ → β}
    (ht : ComputableTidilyInPolyTime t encIn encNat)
    (hy : ComputableTidilyInPolyTime yes encIn encB) (hn : ComputableTidilyInPolyTime no encIn encB) :
    ComputableTidilyInPolyTime (fun x => if t x = k then yes x else no x) encIn encB :=
  ite_decide (decide_eq' (encB := encNat) ht (const k)) hy hn

theorem B_lt_bu {left right : γ → ℕ} (hl : ComputableTidilyInPolyTime left encIn encNat)
    (hr : ComputableTidilyInPolyTime right encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => decide (left x < right x)) encIn encBool :=
  binary_lt' hl (unary_to_binary.comp hr)

def gateValidT (inputs earlier : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  if t.1 = 0 then true
  else if t.1 = 1 then decide (t.2.1 < inputs)
  else if t.1 = 2 then decide (t.2.1 < earlier)
  else (decide (t.2.1 < earlier) && decide (t.2.2 < earlier))

theorem gateValidT_eq (inputs earlier : ℕ) (g : Gate) :
    gateValidT inputs earlier (gateTriple g) = g.valid inputs earlier := by
  cases g <;> simp only [gateValidT, gateTriple, Gate.valid] <;> (try simp) <;> rfl

theorem gateValidT_ptime :
    ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => gateValidT p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat3) encBool := by
  have ht : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (fst _ _).comp (snd _ _)
  have ha : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hi : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.1)
      (encPair (encPair encUnary encUnary) encNat3) encUnary := (fst _ _).comp (fst _ _)
  have he : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.2)
      (encPair (encPair encUnary encUnary) encNat3) encUnary := (snd _ _).comp (fst _ _)
  have h1 := B_lt_bu ha hi
  have h2 := B_lt_bu ha he
  have h3 := B_lt_bu hb he
  exact B_ifTag 0 ht (const true) (B_ifTag 1 ht h1 (B_ifTag 2 ht h2 (bool_and' h2 h3)))

theorem B_circuitValid_ptime : ComputableTidilyInPolyTime Circuit.valid encCircuit encBool := by
  have hv : Circuit.valid = fun C =>
      (C.gates.zipIdx.all (fun gi => gateValidT C.inputs gi.2 (gateTriple gi.1))) &&
        C.outputs.all (fun j => decide (j < C.gates.length)) := by
    funext C; simp only [Circuit.valid, gateValidT_eq]
  rw [hv]
  have hz : ComputableTidilyInPolyTime (fun C : Circuit => C.gates.zipIdx) encCircuit
      (encList (encPair encGate encUnary)) := (zipIdx encGate).comp (B_gates id')
  have ht : ComputableTidilyInPolyTime
      (fun p : Circuit × (Gate × ℕ) => gateValidT p.1.inputs p.2.2 (gateTriple p.2.1))
      (encPair encCircuit (encPair encGate encUnary)) encBool :=
    gateValidT_ptime.comp (((B_inputs (fst _ _)).prod ((snd _ _).comp (snd _ _))).prod
      (B_triple ((fst _ _).comp (snd _ _))))
  have ho : ComputableTidilyInPolyTime
      (fun p : Circuit × ℕ => decide (p.2 < p.1.gates.length))
      (encPair encCircuit encNat) encBool :=
    B_lt_bu (snd _ _) ((length_list encGate).comp (B_gates (fst _ _)))
  have := bool_and' (allWithInput (test := fun C gi => gateValidT C.inputs gi.2 (gateTriple gi.1)) hz ht)
    (allWithInput (test := fun C j => decide (j < C.gates.length)) (B_outputs id') ho)
  exact this

def gateEvalT (x vs : Bits) (t : ℕ × ℕ × ℕ) : Bool :=
  if t.1 = 0 then decide (t.2.1 = 1)
  else if t.1 = 1 then x.getD t.2.1 false
  else if t.1 = 2 then !(vs.getD t.2.1 false)
  else if t.1 = 3 then (vs.getD t.2.1 false && vs.getD t.2.2 false)
  else (vs.getD t.2.1 false || vs.getD t.2.2 false)

theorem gateEvalT_eq (x vs : Bits) (g : Gate) : gateEvalT x vs (gateTriple g) = g.eval x vs := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem B_getD {l : γ → Bits} {i : γ → ℕ} (hl : ComputableTidilyInPolyTime l encIn encBits)
    (hi : ComputableTidilyInPolyTime i encIn encNat) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (i x) false) encIn encBool :=
  listGetD_binary (encA := encBool) (encL := encBits) false hl hi

theorem gateEvalT_ptime :
    ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => gateEvalT p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encNat3) encBool := by
  have ht : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encPair encBits encBits) encNat3) encNat := (fst _ _).comp (snd _ _)
  have ha : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encPair encBits encBits) encNat3) encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encPair encBits encBits) encNat3) encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hx : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.1.1)
      (encPair (encPair encBits encBits) encNat3) encBits := (fst _ _).comp (fst _ _)
  have hv : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.1.2)
      (encPair (encPair encBits encBits) encNat3) encBits := (snd _ _).comp (fst _ _)
  have h0 : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => decide (p.2.2.1 = 1))
      (encPair (encPair encBits encBits) encNat3) encBool := decide_eq' (encB := encNat) ha (const 1)
  have a1 := B_getD hx ha
  have a2 := B_getD hv ha
  have a3 := B_getD hv hb
  exact B_ifTag 0 ht h0 (B_ifTag 1 ht a1 (B_ifTag 2 ht (bool_not.comp a2)
    (B_ifTag 3 ht (bool_and' a2 a3) (bool_or.comp (a2.prod a3)))))

theorem foldl_values_length (x : Bits) (gs : List Gate) (acc : Bits) :
    (gs.foldl (fun vs g => vs ++ [g.eval x vs]) acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih => simp [ih]; omega

theorem B_values_ptime : ComputableTidilyInPolyTime
    (fun p : Circuit × Bits => p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) [])
    (encPair encCircuit encBits) encBits := by
  have hstep : ComputableTidilyInPolyTime
      (fun q : (Bits × Bits) × Gate => q.1.2 ++ [gateEvalT q.1.1 q.1.2 (gateTriple q.2)])
      (encPair (encPair encBits encBits) encGate) encBits := by
    have := gateEvalT_ptime.comp ((fst (encPair encBits encBits) encGate).prod
      (B_triple (snd (encPair encBits encBits) encGate)))
    fun_prop
  have h := foldlWith (encA := encGate) (encL := encList encGate) (encB := encBits)
    (par := fun p : Circuit × Bits => p.2) (list := fun p => p.1.gates) (init := fun _ => [])
    (step := fun x vs g => vs ++ [gateEvalT x vs (gateTriple g)])
    (snd _ _) (B_gates (fst _ _)) (const []) hstep (B := fun p => (encPair encCircuit encBits p).length)
    PolyBounded.self ?_
  · simpa only [gateEvalT_eq] using h
  · intro p i hi
    simp only [gateEvalT_eq, encBits_apply]
    rw [foldl_values_length]
    simp only [List.length_nil, List.length_take, zero_add]
    have : p.1.gates.length ≤ (encCircuit p.1).length := by
      have := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) p.1.gates
      simp only [encCircuit, circTriple, Function.Embedding.coeFn_mk, encPair_apply,
        List.length_append, length_frame] at this ⊢
      omega
    simp only [encPair_apply, List.length_append, length_frame]
    omega

theorem B_circuitEval_ptime :
    ComputableTidilyInPolyTime (fun p : Circuit × Bits => p.1.eval p.2)
      (encPair encCircuit encBits) encBits := by
  have hv := B_values_ptime
  have : (fun p : Circuit × Bits => p.1.eval p.2) = fun p =>
      p.1.outputs.map (fun j => (p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) []).getD j false) := by
    funext p; rfl
  rw [this]
  have hb : ComputableTidilyInPolyTime
      (fun q : (Circuit × Bits) × ℕ =>
        (q.1.1.gates.foldl (fun vs g => vs ++ [g.eval q.1.2 vs]) []).getD q.2 false)
      (encPair (encPair encCircuit encBits) encNat) encBool :=
    B_getD (hv.comp (fst _ _)) (snd _ _)
  have := mapWithInput (f := fun (p : Circuit × Bits) j =>
      (p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) []).getD j false)
    (B_outputs (fst encCircuit encBits)) hb
  exact listToBits.comp this

def gateCodeT (t : ℕ × ℕ × ℕ) : Bits :=
  if t.1 = 0 then natCode 0 ++ [decide (t.2.1 = 1)]
  else if t.1 = 1 then natCode 1 ++ natCode t.2.1
  else if t.1 = 2 then natCode 2 ++ natCode t.2.1
  else natCode t.1 ++ natCode t.2.1 ++ natCode t.2.2

theorem gateCodeT_eq (g : Gate) : gateCodeT (gateTriple g) = g.code := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem gateCodeT_ptime : ComputableTidilyInPolyTime gateCodeT encNat3 encBits := by
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encNat3 encNat := fst _ _
  have ha : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encNat3 encNat :=
    (fst _ _).comp (snd _ _)
  have hb : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encNat3 encNat :=
    (snd _ _).comp (snd _ _)
  have na := natCode_ptime.comp ha
  have nb := natCode_ptime.comp hb
  have nt := natCode_ptime.comp ht
  have h0 : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => natCode 0 ++ [decide (p.2.1 = 1)])
      encNat3 encBits :=
    bitsAppend (const _) (bitsCons (decide_eq' (encB := encNat) ha (const 1)) (const []))
  exact B_ifTag 0 ht h0 (B_ifTag 1 ht (bitsAppend (const _) na)
    (B_ifTag 2 ht (bitsAppend (const _) na) (bitsAppend (bitsAppend nt na) nb)))

theorem B_gateCode_ptime : ComputableTidilyInPolyTime Gate.code encGate encBits := by
  have e : (fun g => gateCodeT (gateTriple g)) = Gate.code := funext gateCodeT_eq
  rw [← e]
  exact gateCodeT_ptime.comp A_gateTriple_ptime

theorem B_circuitCode_ptime : ComputableTidilyInPolyTime Circuit.code encCircuit encBits := by
  have h1 : ComputableTidilyInPolyTime (fun C : Circuit => frame (List.replicate C.inputs false))
      encCircuit encBits := frame_ptime.comp ((bitsReplicate false).comp (B_inputs id'))
  have h2 : ComputableTidilyInPolyTime (fun C : Circuit => natCode C.gates.length)
      encCircuit encBits :=
    natCode_ptime.comp (unary_to_binary.comp ((length_list encGate).comp (B_gates id')))
  have h3 : ComputableTidilyInPolyTime (fun C : Circuit => (C.gates.map Gate.code).flatten)
      encCircuit encBits := bitsFlatten ((map B_gateCode_ptime).comp (B_gates id'))
  have h4 : ComputableTidilyInPolyTime (fun C : Circuit => natCode C.outputs.length)
      encCircuit encBits :=
    natCode_ptime.comp (unary_to_binary.comp ((length_list encNat).comp (B_outputs id')))
  have h5 : ComputableTidilyInPolyTime (fun C : Circuit => (C.outputs.map natCode).flatten)
      encCircuit encBits := bitsFlatten ((map natCode_ptime).comp (B_outputs id'))
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend h1 h2) h3) h4) h5

theorem B_encCircuit_length_ge_inputs (C : Circuit) : C.inputs ≤ (encCircuit C).length := by
  simp only [encCircuit, circTriple, Function.Embedding.coeFn_mk, encPair_apply,
    List.length_append, length_frame, encUnary_apply, List.length_replicate]
  omega

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def readManyG {α : Type} (rd : Bits → Option (α × Bits)) : ℕ → Bits → Option (List α × Bits)
  | 0, b => some ([], b)
  | n + 1, b => do
    let (a, rest) ← rd b
    let (as, tail) ← readManyG rd n rest
    pure (a :: as, tail)

def stepRM {α : Type} (rd : Bits → Option (α × Bits)) (o : Option (List α × Bits × ℕ)) :
    Option (List α × Bits × ℕ) :=
  o.elim none (fun s => if s.2.2 = 0 then some s else
    (rd s.2.1).elim none (fun p => some (s.1 ++ [p.1], p.2, s.2.2 - 1)))

theorem stepRM_none {α : Type} (rd : Bits → Option (α × Bits)) (f : ℕ) :
    (stepRM rd)^[f] none = none := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply]; exact ih

theorem stepRM_iter {α : Type} (rd : Bits → Option (α × Bits)) :
    ∀ (m f : ℕ) (acc : List α) (r : Bits), m ≤ f →
      (stepRM rd)^[f] (some (acc, r, m)) =
        (readManyG rd m r).map (fun q => (acc ++ q.1, q.2, 0)) := by
  intro m
  induction m with
  | zero =>
    intro f acc r _
    have : ∀ g : ℕ, (stepRM rd)^[g] (some (acc, r, 0)) = some (acc, r, 0) := by
      intro g
      induction g with
      | zero => rfl
      | succ g ih => rw [Function.iterate_succ_apply]; simpa [stepRM] using ih
    rw [this]; simp [readManyG]
  | succ m ih =>
    intro f acc r hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [stepRM, Option.elim, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rcases h : rd r with _ | ⟨a, r'⟩
    · simp [stepRM_none, readManyG, h]
    · simp only
      rw [ih f _ _ (by omega)]
      simp only [readManyG, h, Option.bind_eq_bind, Option.bind_some]
      rcases readManyG rd m r' with _ | ⟨as, t⟩ <;> simp

theorem readManyG_consume {α : Type} (rd : Bits → Option (α × Bits))
    (hrd : ∀ b a r, rd b = some (a, r) → r.length < b.length) :
    ∀ n b as t, readManyG rd n b = some (as, t) → n + t.length ≤ b.length := by
  intro n
  induction n with
  | zero => intro b as t h; simp [readManyG] at h; obtain ⟨-, rfl⟩ := h; simp
  | succ n ih =>
    intro b as t h
    simp only [readManyG, Option.bind_eq_bind] at h
    rcases h1 : rd b with _ | ⟨a, r⟩
    · simp [h1] at h
    · simp only [h1, Option.bind_some] at h
      rcases h2 : readManyG rd n r with _ | ⟨as', t'⟩
      · simp [h2] at h
      · simp only [h2, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have := ih r as' t' h2
        have := hrd b a r h1
        omega

def readManyImpl {α : Type} (rd : Bits → Option (α × Bits)) (p : ℕ × Bits) :
    Option (List α × Bits) :=
  if p.1 ≤ p.2.length then
    ((stepRM rd)^[p.2.length] (some ([], p.2, p.1))).map (fun s => (s.1, s.2.1))
  else none

theorem readManyImpl_eq {α : Type} (rd : Bits → Option (α × Bits))
    (hrd : ∀ b a r, rd b = some (a, r) → r.length < b.length) (p : ℕ × Bits) :
    readManyImpl rd p = readManyG rd p.1 p.2 := by
  unfold readManyImpl
  split_ifs with h
  · rw [stepRM_iter rd _ _ _ _ h]
    rcases readManyG rd p.1 p.2 with _ | ⟨as, t⟩ <;> simp
  · rcases h' : readManyG rd p.1 p.2 with _ | ⟨as, t⟩
    · rfl
    · have := readManyG_consume rd hrd _ _ _ _ h'; omega

theorem readManyG_ptime {α : Type} {encA : α ↪ List Bool} (rd : Bits → Option (α × Bits))
    (hrd : ComputableTidilyInPolyTime rd encBits (encOption (encPair encA encBits)))
    (c : ℕ)
    (hsz : ∀ b a r, rd b = some (a, r) → r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encA a)).length + c * r.length ≤ c * b.length) :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readManyG rd p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encA) encBits)) := by
  have hcons : ∀ b a r, rd b = some (a, r) → r.length < b.length := fun b a r h => (hsz b a r h).1
  have heq : (fun p : ℕ × Bits => readManyG rd p.1 p.2) = readManyImpl rd := by
    funext p; rw [readManyImpl_eq rd hcons]
  rw [heq]

  have hstep : ComputableTidilyInPolyTime (stepRM rd)
      (encOption (encPair (encList encA) (encPair encBits encNat)))
      (encOption (encPair (encList encA) (encPair encBits encNat))) := by
    unfold stepRM
    apply optionElimWithInput id' (const none)
    have hrd' : ComputableTidilyInPolyTime
        (fun q : Option (List α × Bits × ℕ) × (List α × Bits × ℕ) => rd q.2.2.1)
        (encPair (encOption (encPair (encList encA) (encPair encBits encNat)))
          (encPair (encList encA) (encPair encBits encNat)))
        (encOption (encPair encA encBits)) := hrd.comp (by fun_prop)
    refine ite_decide (decide_eq' (encB := encNat) (by fun_prop) (const 0)) (by fun_prop) ?_
    apply optionElimWithInput hrd' (const none)
    fun_prop
  unfold readManyImpl
  have hlenB : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2.length)
      (encPair encNat encBits) encUnary := by fun_prop
  have hlenN : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2.length)
      (encPair encNat encBits) encNat := unary_to_binary.comp hlenB
  have hinit : ComputableTidilyInPolyTime (fun p : ℕ × Bits => some (([] : List α), p.2, p.1))
      (encPair encNat encBits) (encOption (encPair (encList encA) (encPair encBits encNat))) := by
    fun_prop
  have hit := (iterate_spec (encIn := encPair encNat encBits) hlenB hinit hstep
    (fun x _ s => s = none ∨ ∃ acc r m, s = some (acc, r, m) ∧ m ≤ x.1 ∧
      (encList encA acc).length + c * r.length ≤ c * x.2.length ∧ r.length ≤ x.2.length)
    (fun x => Or.inr ⟨[], x.2, x.1, rfl, le_rfl, by simp, le_rfl⟩) ?_
    (size := fun x => (2 * c + 4) * ((encPair encNat encBits x).length + 1))
    (PolyBounded.of_forall_le (2 * c + 4) 1 (fun x => by simp)) ?_).1
  · have hmap : ComputableTidilyInPolyTime
        (fun x : ℕ × Bits => ((stepRM rd)^[x.2.length] (some ([], x.2, x.1))).elim none
          (fun s => some (s.1, s.2.1)))
        (encPair encNat encBits) (encOption (encPair (encList encA) encBits)) := by
      apply optionElimWithInput hit (const none)
      fun_prop
    have hcond : ComputableTidilyInPolyTime (fun x : ℕ × Bits => decide (x.1 ≤ x.2.length))
        (encPair encNat encBits) encBool := binary_le' (by fun_prop) hlenN
    have := ite_decide hcond hmap (const none)
    convert this using 2 with x
    split_ifs
    · rcases (stepRM rd)^[x.2.length] (some ([], x.2, x.1)) <;> rfl
    · rfl
  · intro x i s _ hs
    rcases hs with rfl | ⟨acc, r, m, rfl, hm, hlen, hr⟩
    · left; rfl
    · simp only [stepRM, Option.elim]
      split_ifs with h0
      · exact Or.inr ⟨acc, r, m, rfl, hm, hlen, hr⟩
      · rcases h : rd r with _ | ⟨a, r'⟩
        · left; rfl
        · right
          obtain ⟨h1, h2⟩ := hsz r a r' h
          refine ⟨acc ++ [a], r', m - 1, rfl, by omega, ?_, by omega⟩
          rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]
          have : c * r'.length ≤ c * r.length := Nat.mul_le_mul_left c h1.le
          omega
  · intro x i s _ hs
    rcases hs with rfl | ⟨acc, r, m, rfl, hm, hlen, hr⟩
    · simp
    · have hsz' : m.bits.length ≤ x.1.bits.length := by
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size hm
      simp only [encOption_some, encPair_apply, List.length_cons, List.length_append,
        length_frame, encNat_apply, encBits_apply]
      nlinarith

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem readUnary_inv : ∀ (b : Bits) (n : ℕ) (r : Bits), readUnary b = some (n, r) →
    b = List.replicate n true ++ false :: r
  | [], n, r, h => by simp [readUnary] at h
  | false :: bs, n, r, h => by
    simp only [readUnary, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | true :: bs, n, r, h => by
    rcases h1 : readUnary bs with _ | ⟨m, rest⟩
    · simp [readUnary, h1] at h
    · simp only [readUnary, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readUnary_inv bs m rest h1, List.replicate_succ, List.cons_append]

theorem readFrame_inv (b p r : Bits) (h : readFrame b = some (p, r)) :
    b = AMRangeAvoid.Characterization.frame p ++ r := by
  rcases h1 : readUnary b with _ | ⟨n, rest⟩
  · simp [readFrame, h1] at h
  · simp only [readFrame, h1, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hn
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [readUnary_inv b n rest h1]
    simp only [AMRangeAvoid.Characterization.frame, List.length_take, Nat.min_eq_left hn,
      List.append_assoc, List.singleton_append, List.cons_append, List.take_append_drop,
      List.nil_append]

theorem readNat_inv (b : Bits) (n : ℕ) (r : Bits) (h : readNat b = some (n, r)) :
    b = natCode n ++ r := by
  rcases h1 : readFrame b with _ | ⟨p, rest⟩
  · simp [readNat, h1] at h
  · simp only [readNat, h1, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hp
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [readFrame_inv b p rest h1, natCode, hp]

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * n.bits.length + 1 := by
  simp only [natCode, AMRangeAvoid.Characterization.frame, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

theorem readNat_size (b : Bits) (n : ℕ) (r : Bits) (h : readNat b = some (n, r)) :
    r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encNat n)).length + 1 * r.length ≤ 1 * b.length := by
  rw [readNat_inv b n r h, List.length_append, natCode_length, length_frame, encNat_apply]
  omega

def rg0 (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  if rest = [] then none else some ((0, (if rest.getD 0 false then 1 else 0), 0), rest.tail)

def rg1 (k : ℕ) (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat rest).elim none (fun q => some ((k, q.1, 0), q.2))

def rg2 (k : ℕ) (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat rest).elim none (fun q => (readNat q.2).elim none (fun s => some ((k, q.1, s.1), s.2)))

def rgBody (p : ℕ × Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  if p.1 = 0 then rg0 p.2 else if p.1 = 1 then rg1 1 p.2 else if p.1 = 2 then rg1 2 p.2
  else if p.1 = 3 then rg2 3 p.2 else if p.1 = 4 then rg2 4 p.2 else none

def readGateT (b : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) := (readNat b).elim none rgBody

def readGateImpl (b : Bits) : Option (Gate × Bits) :=
  (readGateT b).elim none (fun q => some (gateOfTriple q.1, q.2))

theorem readGate_eq (b : Bits) : readGate b = readGateImpl b := by
  unfold readGate readGateImpl readGateT
  rcases h : readNat b with _ | ⟨tag, rest⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
    rcases tag with _ | _ | _ | _ | _ | tag
    · rcases rest with _ | ⟨v, tail⟩
      · rfl
      · cases v <;> rfl
    · simp only [rgBody, rg1]
      rcases readNat rest with _ | ⟨i, t⟩ <;> rfl
    · simp only [rgBody, rg1]
      rcases readNat rest with _ | ⟨i, t⟩ <;> rfl
    · simp only [rgBody, rg2]
      rcases h2 : readNat rest with _ | ⟨i, t⟩
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
        rcases readNat t with _ | ⟨j, t'⟩ <;> rfl
    · simp only [rgBody, rg2]
      rcases h2 : readNat rest with _ | ⟨i, t⟩
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
        rcases readNat t with _ | ⟨j, t'⟩ <;> rfl
    · simp [rgBody]

theorem readGate_inv (b : Bits) (g : Gate) (r : Bits) (h : readGate b = some (g, r)) :
    b = g.code ++ r := by
  rw [readGate_eq] at h
  unfold readGateImpl readGateT at h
  rcases h1 : readNat b with _ | ⟨tag, rest⟩
  · simp [h1] at h
  rw [readNat_inv b tag rest h1]
  simp only [h1, Option.elim_some] at h
  rcases tag with _ | _ | _ | _ | _ | tag
  · rcases rest with _ | ⟨v, tail⟩
    · simp [rgBody, rg0] at h
    · cases v <;> simp [rgBody, rg0, gateOfTriple] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg1, h2] at h
    · simp [rgBody, rg1, h2, gateOfTriple] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readNat_inv rest i t h2]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg1, h2] at h
    · simp [rgBody, rg1, h2, gateOfTriple] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readNat_inv rest i t h2]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg2, h2] at h
    · rcases h3 : readNat t with _ | ⟨j, t'⟩
      · simp [rgBody, rg2, h2, h3] at h
      · simp [rgBody, rg2, h2, h3, gateOfTriple] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [readNat_inv rest i t h2, readNat_inv t j t' h3]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg2, h2] at h
    · rcases h3 : readNat t with _ | ⟨j, t'⟩
      · simp [rgBody, rg2, h2, h3] at h
      · simp [rgBody, rg2, h2, h3, gateOfTriple] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [readNat_inv rest i t h2, readNat_inv t j t' h3]; simp [Gate.code]
  · simp [rgBody] at h

theorem bits_len_1 : (Nat.bits 1).length = 1 := by rw [Nat.one_bits]; rfl
theorem bits_len_2 : (Nat.bits 2).length = 2 := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, Nat.bit0_bits 1 (by decide), Nat.one_bits]; rfl
theorem bits_len_3 : (Nat.bits 3).length = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, Nat.bit1_bits, Nat.one_bits]; rfl
theorem bits_len_4 : (Nat.bits 4).length = 3 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.bit0_bits 2 (by decide), List.length_cons, bits_len_2]

theorem gate_size (g : Gate) : 2 * (encGate g).length + 1 ≤ 5 * g.code.length := by
  cases g with
  | const v =>
    cases v <;> simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_1]
  | input i =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_1] <;> omega
  | neg i =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_2] <;> omega
  | conj i j =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_3] <;> omega
  | disj i j =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_4] <;> omega

theorem gate_code_pos (g : Gate) : 0 < g.code.length := by
  cases g <;> simp [Gate.code, natCode_length]

theorem readGate_size (b : Bits) (g : Gate) (r : Bits) (h : readGate b = some (g, r)) :
    r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encGate g)).length + 5 * r.length ≤ 5 * b.length := by
  rw [readGate_inv b g r h, List.length_append, length_frame]
  have := gate_size g
  have := gate_code_pos g
  constructor <;> omega

theorem rg0_ptime : ComputableTidilyInPolyTime rg0 encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg0
  have hv : ComputableTidilyInPolyTime (fun rest : Bits => if rest.getD 0 false then 1 else 0)
      encBits encNat :=
    ComputableTidilyInPolyTime.cond (bitsGetDWithInput id' (const 0) false) (const 1) (const 0)
  have ht : ComputableTidilyInPolyTime
      (fun rest : Bits => ((0, (if rest.getD 0 false then 1 else 0), 0), rest.tail))
      encBits (encPair encNat3 encBits) :=
    ((const 0).prod (hv.prod (const 0))).prod bitsTail
  exact ite_decide (decide_eq' (encB := encBits) id' (const [])) (const none)
    ((optionSome _).comp ht)

theorem rg1_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (rg1 k) encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg1
  have hb : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => some ((k, p.2.1, 0), p.2.2))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((const k).prod (((fst _ _).comp (snd _ _)).prod (const 0))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readNat_ptime (const none) hb

theorem rg2_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (rg2 k) encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg2
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (Bits × (ℕ × Bits)) × (ℕ × Bits) => some ((k, p.1.2.1, p.2.1), p.2.2))
      (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
      (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((const k).prod
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))).prod
      ((snd _ _).comp (snd _ _)))
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun s => some ((k, p.2.1, s.1), s.2)))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb2
  exact optionElimWithInput readNat_ptime (const none) hb

theorem rgBody_ptime :
    ComputableTidilyInPolyTime rgBody (encPair encNat encBits) (encOption (encPair encNat3 encBits)) := by
  unfold rgBody
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.1) (encPair encNat encBits) encNat :=
    fst _ _
  have hr : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2) (encPair encNat encBits) encBits :=
    snd _ _
  exact B_ifTag 0 ht (rg0_ptime.comp hr) (B_ifTag 1 ht ((rg1_ptime 1).comp hr)
    (B_ifTag 2 ht ((rg1_ptime 2).comp hr) (B_ifTag 3 ht ((rg2_ptime 3).comp hr)
      (B_ifTag 4 ht ((rg2_ptime 4).comp hr) (const none)))))

theorem readGateT_ptime :
    ComputableTidilyInPolyTime readGateT encBits (encOption (encPair encNat3 encBits)) := by
  unfold readGateT
  exact optionElimWithInput (body := fun _ p => rgBody p) readNat_ptime (const none)
    (rgBody_ptime.comp (snd _ _))

theorem readGate_ptime :
    ComputableTidilyInPolyTime readGate encBits (encOption (encPair encGate encBits)) := by
  have e : readGate = readGateImpl := funext readGate_eq
  rw [e]; unfold readGateImpl
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × ((ℕ × ℕ × ℕ) × Bits) => some (gateOfTriple p.2.1, p.2.2))
      (encPair encBits (encPair encNat3 encBits)) (encOption (encPair encGate encBits)) :=
    (optionSome _).comp ((A_gateOfTriple_ptime.comp ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readGateT_ptime (const none) hb

theorem readGates_eq (n : ℕ) (b : Bits) : readGates n b = readManyG readGate n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [readGates, readManyG, ih]

theorem readNats_eq (n : ℕ) (b : Bits) : readNats n b = readManyG readNat n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [readNats, readManyG, ih]

theorem readGates_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readGates p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encGate) encBits)) := by
  simp only [readGates_eq]
  exact readManyG_ptime readGate readGate_ptime 5 readGate_size

theorem readNats_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readNats p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encNat) encBits)) := by
  simp only [readNats_eq]
  exact readManyG_ptime readNat readNat_ptime 1 readNat_size

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def cs1 (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if p.1.any id then none else some (p.1.length, p.2))

def cs2 (x : ℕ × Bits) : Option ((ℕ × List Gate) × Bits) :=
  (readNat x.2).elim none (fun q => (readGates q.1 q.2).elim none (fun r => some ((x.1, r.1), r.2)))

def cs3 (y : (ℕ × List Gate) × Bits) : Option (Circuit × Bits) :=
  (readNat y.2).elim none (fun q => (readNats q.1 q.2).elim none (fun r =>
    if (Circuit.mk y.1.1 y.1.2 r.1).valid then some (Circuit.mk y.1.1 y.1.2 r.1, r.2) else none))

def readCircuitImpl (b : Bits) : Option (Circuit × Bits) :=
  ((cs1 b).elim none cs2).elim none cs3

theorem readCircuit_eq (b : Bits) : readCircuit b = readCircuitImpl b := by
  unfold readCircuit readCircuitImpl cs1 cs2 cs3
  rcases h1 : readFrame b with _ | ⟨slots, rest⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
  by_cases ha : slots.any id = true
  · simp [ha]
  simp only [ha, Bool.false_eq_true, if_false, Option.elim_some, Option.bind_eq_bind]
  rcases h2 : readNat rest with _ | ⟨ng, rest2⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h3 : readGates ng rest2 with _ | ⟨gs, rest3⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h4 : readNat rest3 with _ | ⟨no, rest4⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h5 : readNats no rest4 with _ | ⟨os, rest5⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  split <;> rfl

theorem cs1_ptime : ComputableTidilyInPolyTime cs1 encBits (encOption (encPair encUnary encBits)) := by
  unfold cs1
  have hany : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1.any id)
      (encPair encBits (encPair encBits encBits)) encBool :=
    bitsAnyWithInput (test := fun _ v => v) ((fst _ _).comp (snd _ _)) (snd _ _)
  have hs : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => some (p.2.1.length, p.2.2))
      (encPair encBits (encPair encBits encBits)) (encOption (encPair encUnary encBits)) :=
    (optionSome _).comp ((length_bits.comp ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readFrame_ptime (const none)
    (ComputableTidilyInPolyTime.cond hany (const none) hs)

theorem cs2_ptime : ComputableTidilyInPolyTime cs2 (encPair encUnary encBits)
    (encOption (encPair (encPair encUnary (encList encGate)) encBits)) := by
  unfold cs2
  have hb2 : ComputableTidilyInPolyTime
      (fun p : ((ℕ × Bits) × (ℕ × Bits)) × (List Gate × Bits) => some ((p.1.1.1, p.2.1), p.2.2))
      (encPair (encPair (encPair encUnary encBits) (encPair encNat encBits))
        (encPair (encList encGate) encBits))
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    (optionSome _).comp ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod
      ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _)))
  have hb : ComputableTidilyInPolyTime
      (fun p : (ℕ × Bits) × (ℕ × Bits) =>
        (readGates p.2.1 p.2.2).elim none (fun r => some ((p.1.1, r.1), r.2)))
      (encPair (encPair encUnary encBits) (encPair encNat encBits))
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    optionElimWithInput (readGates_ptime.comp (snd _ _)) (const none) hb2
  exact optionElimWithInput (readNat_ptime.comp (snd _ _)) (const none) hb

theorem cs3_ptime : ComputableTidilyInPolyTime cs3 (encPair (encPair encUnary (encList encGate)) encBits)
    (encOption (encPair encCircuit encBits)) := by
  unfold cs3
  have hC : ComputableTidilyInPolyTime
      (fun p : (((ℕ × List Gate) × Bits) × (ℕ × Bits)) × (List ℕ × Bits) =>
        Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1)
      (encPair (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
        (encPair (encList encNat) encBits)) encCircuit :=
    A_circMk_ptime.comp ((((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))).prod
      (((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod ((fst _ _).comp (snd _ _))))
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (((ℕ × List Gate) × Bits) × (ℕ × Bits)) × (List ℕ × Bits) =>
        if (Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1).valid then
          some (Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1, p.2.2) else none)
      (encPair (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
        (encPair (encList encNat) encBits)) (encOption (encPair encCircuit encBits)) :=
    ComputableTidilyInPolyTime.cond (B_circuitValid_ptime.comp hC)
      ((optionSome _).comp (hC.prod ((snd _ _).comp (snd _ _)))) (const none)
  have hb : ComputableTidilyInPolyTime
      (fun p : ((ℕ × List Gate) × Bits) × (ℕ × Bits) =>
        (readNats p.2.1 p.2.2).elim none (fun r =>
          if (Circuit.mk p.1.1.1 p.1.1.2 r.1).valid then
            some (Circuit.mk p.1.1.1 p.1.1.2 r.1, r.2) else none))
      (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
      (encOption (encPair encCircuit encBits)) :=
    optionElimWithInput (readNats_ptime.comp (snd _ _)) (const none) hb2
  exact optionElimWithInput (readNat_ptime.comp (snd _ _)) (const none) hb

theorem B_readCircuit_ptime :
    ComputableTidilyInPolyTime readCircuit encBits (encOption (encPair encCircuit encBits)) := by
  have e : readCircuit = readCircuitImpl := funext readCircuit_eq
  rw [e]; unfold readCircuitImpl
  have h12 : ComputableTidilyInPolyTime (fun b => (cs1 b).elim none cs2) encBits
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    optionElimWithInput (body := fun _ x => cs2 x) cs1_ptime (const none) (cs2_ptime.comp (snd _ _))
  exact optionElimWithInput (body := fun _ y => cs3 y) h12 (const none) (cs3_ptime.comp (snd _ _))

theorem decodeCircuit_eq (b : Bits) :
    decodeCircuit b = (readCircuit b).elim none (fun p => if p.2 = [] then some p.1 else none) := by
  unfold decodeCircuit
  rcases readCircuit b with _ | ⟨C, rest⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]; rfl

theorem B_decodeCircuit_ptime :
    ComputableTidilyInPolyTime decodeCircuit encBits (encOption encCircuit) := by
  have e : decodeCircuit = fun b =>
      (readCircuit b).elim none (fun p => if p.2 = [] then some p.1 else none) :=
    funext decodeCircuit_eq
  rw [e]
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × (Circuit × Bits) => if p.2.2 = [] then some p.2.1 else none)
      (encPair encBits (encPair encCircuit encBits)) (encOption encCircuit) :=
    ite_decide (decide_eq' (encB := encBits) ((snd _ _).comp (snd _ _)) (const []))
      ((optionSome _).comp ((fst _ _).comp (snd _ _))) (const none)
  exact optionElimWithInput (body := fun _ p => if p.2 = [] then some p.1 else none)
    B_readCircuit_ptime (const none) hb

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem S_n {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).n) encIn encNat :=
  ((fst _ _).comp A_sslbTuple_ptime).comp hf
theorem S_w {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).witness) encIn encNat :=
  (((fst _ _).comp (snd _ _)).comp A_sslbTuple_ptime).comp hf
theorem S_t {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).threshold) encIn encNat :=
  (((fst _ _).comp ((snd _ _).comp (snd _ _))).comp A_sslbTuple_ptime).comp hf
theorem S_P {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).membership) encIn encCircuit :=
  (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp A_sslbTuple_ptime).comp hf
theorem S_C {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).cover) encIn encCircuit :=
  (((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp A_sslbTuple_ptime).comp hf

theorem B_sslbCode_ptime : ComputableTidilyInPolyTime SSLBInstance.code encSSLB encBits := by
  have h := bitsAppend (bitsAppend (bitsAppend (bitsAppend (natCode_ptime.comp (S_n id'))
    (natCode_ptime.comp (S_w id'))) (natCode_ptime.comp (S_t id')))
    (B_circuitCode_ptime.comp (S_P id'))) (B_circuitCode_ptime.comp (S_C id'))
  exact h

theorem ceilLog2_eq (τ : ℕ) : ceilLog2 τ = if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1 := by
  unfold ceilLog2
  split_ifs with h
  · exact Nat.clog_of_right_le_one h 2
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (τ - 1)
    have h2 := Nat.pow_log_le_self 2 (x := τ - 1) (by omega)
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      rw [Nat.succ_eq_add_one] at h1
      omega
    · by_contra hc
      have : Nat.clog 2 τ ≤ Nat.log 2 (τ - 1) := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at this
      omega

theorem ceilLog2_ptime : ComputableTidilyInPolyTime ceilLog2 encNat encNat := by
  have e : ceilLog2 = fun τ => if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1 := funext ceilLog2_eq
  rw [e]
  exact ite_decide (binary_le' id' (const 1)) (const 0)
    (binary_add' (unary_to_binary.comp (binary_log_two.comp (binary_sub' id' (const 1)))) (const 1))

theorem sslbValid_eq (I : SSLBInstance) : I.valid =
    (decide (0 < I.threshold) && decide (I.membership.inputs = I.n + I.witness) &&
      decide (I.membership.outputs.length = 1) && decide (I.cover.inputs = ceilLog2 I.threshold) &&
      decide (I.cover.outputs.length = I.n) && I.membership.valid && I.cover.valid) := by
  unfold SSLBInstance.valid
  simp only [Bool.decide_and, Bool.and_assoc]

theorem B_sslbValid_ptime : ComputableTidilyInPolyTime SSLBInstance.valid encSSLB encBool := by
  have e : SSLBInstance.valid = fun I =>
      (decide (0 < I.threshold) && decide (I.membership.inputs = I.n + I.witness) &&
      decide (I.membership.outputs.length = 1) && decide (I.cover.inputs = ceilLog2 I.threshold) &&
      decide (I.cover.outputs.length = I.n) && I.membership.valid && I.cover.valid) :=
    funext sslbValid_eq
  rw [e]
  have hn := S_n (id' (encIn := encSSLB))
  have hw := S_w (id' (encIn := encSSLB))
  have ht := S_t (id' (encIn := encSSLB))
  have hP := S_P (id' (encIn := encSSLB))
  have hC := S_C (id' (encIn := encSSLB))
  have c1 := binary_lt' (const 0) ht
  have c2 := decide_eq' (encB := encNat) (unary_to_binary.comp (B_inputs hP)) (binary_add' hn hw)
  have c3 := decide_eq' (encB := encNat)
    (unary_to_binary.comp ((length_list encNat).comp (B_outputs hP))) (const 1)
  have c4 := decide_eq' (encB := encNat) (unary_to_binary.comp (B_inputs hC)) (ceilLog2_ptime.comp ht)
  have c5 := decide_eq' (encB := encNat)
    (unary_to_binary.comp ((length_list encNat).comp (B_outputs hC))) hn
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' c1 c2) c3) c4) c5)
    (B_circuitValid_ptime.comp hP)) (B_circuitValid_ptime.comp hC)

def ds1 (b : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat b).elim none (fun p => (readNat p.2).elim none (fun q =>
    (readNat q.2).elim none (fun r => some ((p.1, q.1, r.1), r.2))))

def ds2 (x : (ℕ × ℕ × ℕ) × Bits) : Option (((ℕ × ℕ × ℕ) × Circuit) × Bits) :=
  (readCircuit x.2).elim none (fun p => some ((x.1, p.1), p.2))

def ds3 (y : ((ℕ × ℕ × ℕ) × Circuit) × Bits) : Option SSLBInstance :=
  (readCircuit y.2).elim none (fun p =>
    if (p.2.isEmpty && (SSLBInstance.mk y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2 p.1).valid) then
      some (SSLBInstance.mk y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2 p.1) else none)

def decodeSSLBImpl (b : Bits) : Option SSLBInstance := ((ds1 b).elim none ds2).elim none ds3

theorem decodeSSLB_eq (b : Bits) : decodeSSLB b = decodeSSLBImpl b := by
  unfold decodeSSLB decodeSSLBImpl ds1 ds2 ds3
  rcases h1 : readNat b with _ | ⟨n, r1⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
  rcases h2 : readNat r1 with _ | ⟨w, r2⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h3 : readNat r2 with _ | ⟨τ, r3⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h4 : readCircuit r3 with _ | ⟨P, r4⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h5 : readCircuit r4 with _ | ⟨C, r5⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  by_cases hr : r5 = []
  · subst hr; simp
  · have : r5.isEmpty = false := by simpa using hr
    simp [hr, this]

theorem ds1_ptime : ComputableTidilyInPolyTime ds1 encBits (encOption (encPair encNat3 encBits)) := by
  unfold ds1
  have hb3 : ComputableTidilyInPolyTime
      (fun p : ((Bits × (ℕ × Bits)) × (ℕ × Bits)) × (ℕ × Bits) =>
        some ((p.1.1.2.1, p.1.2.1, p.2.1), p.2.2))
      (encPair (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
        (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))).prod
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))).prod
      ((snd _ _).comp (snd _ _)))
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (Bits × (ℕ × Bits)) × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun r => some ((p.1.2.1, p.2.1, r.1), r.2)))
      (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
      (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb3
  have hb1 : ComputableTidilyInPolyTime
      (fun p : Bits × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun q => (readNat q.2).elim none
          (fun r => some ((p.2.1, q.1, r.1), r.2))))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb2
  exact optionElimWithInput readNat_ptime (const none) hb1

theorem ds2_ptime : ComputableTidilyInPolyTime ds2 (encPair encNat3 encBits)
    (encOption (encPair (encPair encNat3 encCircuit) encBits)) := by
  unfold ds2
  have hb : ComputableTidilyInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × Bits) × (Circuit × Bits) => some ((p.1.1, p.2.1), p.2.2))
      (encPair (encPair encNat3 encBits) (encPair encCircuit encBits))
      (encOption (encPair (encPair encNat3 encCircuit) encBits)) :=
    (optionSome _).comp ((((fst _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput (B_readCircuit_ptime.comp (snd _ _)) (const none) hb

theorem ds3_ptime : ComputableTidilyInPolyTime ds3 (encPair (encPair encNat3 encCircuit) encBits)
    (encOption encSSLB) := by
  unfold ds3
  have hI : ComputableTidilyInPolyTime
      (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) =>
        SSLBInstance.mk p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.2.1)
      (encPair (encPair (encPair encNat3 encCircuit) encBits) (encPair encCircuit encBits)) encSSLB := by
    have hx : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits))
        (encPair encNat (encPair encNat encNat)) :=
      (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hn : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (fst encNat (encPair encNat encNat)).comp hx
    have hy : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) (encPair encNat encNat) :=
      (snd encNat (encPair encNat encNat)).comp hx
    have hw : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (fst encNat encNat).comp hy
    have ht : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (snd encNat encNat).comp hy
    have hP : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encCircuit :=
      (snd (encPair encNat (encPair encNat encNat)) encCircuit).comp ((fst _ _).comp (fst _ _))
    have hC : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.2.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encCircuit :=
      (fst encCircuit encBits).comp (snd _ _)
    have h5 := hn.prod (hw.prod (ht.prod (hP.prod hC)))
    exact h5.of_enc_eq (encD := encSSLB) (fun _ => rfl)
  have hc := bool_and' (bitsIsEmpty.comp ((snd _ _).comp (snd _ _))) (B_sslbValid_ptime.comp hI)
  have hb := ComputableTidilyInPolyTime.cond hc ((optionSome _).comp hI) (const none)
  exact optionElimWithInput (B_readCircuit_ptime.comp (snd _ _)) (const none) hb

theorem B_decodeSSLB_ptime : ComputableTidilyInPolyTime decodeSSLB encBits (encOption encSSLB) := by
  have e : decodeSSLB = decodeSSLBImpl := funext decodeSSLB_eq
  rw [e]; unfold decodeSSLBImpl
  have h12 : ComputableTidilyInPolyTime (fun b => (ds1 b).elim none ds2) encBits
      (encOption (encPair (encPair encNat3 encCircuit) encBits)) :=
    optionElimWithInput (body := fun _ x => ds2 x) ds1_ptime (const none) (ds2_ptime.comp (snd _ _))
  exact optionElimWithInput (body := fun _ y => ds3 y) h12 (const none) (ds3_ptime.comp (snd _ _))

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM

theorem gateTriple_ptime : ComputableTidilyInPolyTime gateTriple encGate encNat3 :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_gateTriple_ptime
theorem gateOfTriple_ptime : ComputableTidilyInPolyTime gateOfTriple encNat3 encGate :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_gateOfTriple_ptime
theorem circTriple_ptime : ComputableTidilyInPolyTime circTriple encCircuit encCircTriple :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_circTriple_ptime
theorem circMk_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2)
      encCircTriple encCircuit :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_circMk_ptime
theorem sslbTuple_ptime : ComputableTidilyInPolyTime sslbTuple encSSLB encSSLBTuple :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_sslbTuple_ptime
theorem sslbMk_ptime :
    ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ × ℕ × Circuit × Circuit => SSLBInstance.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encSSLBTuple encSSLB :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_sslbMk_ptime

theorem gateCode_ptime : ComputableTidilyInPolyTime Gate.code encGate encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_gateCode_ptime
theorem circuitCode_ptime : ComputableTidilyInPolyTime Circuit.code encCircuit encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitCode_ptime
theorem readCircuit_ptime :
    ComputableTidilyInPolyTime readCircuit encBits (encOption (encPair encCircuit encBits)) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_readCircuit_ptime
theorem decodeCircuit_ptime :
    ComputableTidilyInPolyTime decodeCircuit encBits (encOption encCircuit) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_decodeCircuit_ptime
theorem circuitValid_ptime : ComputableTidilyInPolyTime Circuit.valid encCircuit encBool :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitValid_ptime
theorem circuitEval_ptime :
    ComputableTidilyInPolyTime (fun p : Circuit × Bits => p.1.eval p.2)
      (encPair encCircuit encBits) encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitEval_ptime
theorem sslbCode_ptime : ComputableTidilyInPolyTime SSLBInstance.code encSSLB encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_sslbCode_ptime
theorem sslbValid_ptime : ComputableTidilyInPolyTime SSLBInstance.valid encSSLB encBool :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_sslbValid_ptime
theorem decodeSSLB_ptime : ComputableTidilyInPolyTime decodeSSLB encBits (encOption encSSLB) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_decodeSSLB_ptime

theorem encCircuit_length_ge_inputs (C : Circuit) : C.inputs ≤ (encCircuit C).length :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_encCircuit_length_ge_inputs C

end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

abbrev GPT := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def gpTuple (p : GP) : GPT := (p.n, p.c, p.d, p.N, p.k, p.R, p.ell, p.t, p.h, p.G)

theorem gpTuple_injective : Function.Injective gpTuple := by
  intro a b h
  cases a; cases b
  simp only [gpTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

abbrev encGPT : GPT ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))))))

def encGP : GP ↪ List Bool :=
  ⟨fun p => encGPT (gpTuple p), fun _ _ h => gpTuple_injective (encGPT.injective h)⟩

theorem gpTuple_ptime : ComputableTidilyInPolyTime gpTuple encGP encGPT := of_eq fun _ => rfl

theorem gpMk_ptime : ComputableTidilyInPolyTime
    (fun t : GPT => GP.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2) encGPT encGP := of_eq fun _ => rfl

section access
variable {γ : Type} {e : γ ↪ List Bool} {P : γ → GP}

theorem gpField {f : GPT → ℕ} (hf : ComputableTidilyInPolyTime f encGPT encUnary)
    (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => f (gpTuple (P x))) e encUnary := by
  have h := hf.comp (gpTuple_ptime.comp hP)
  have heq : (f ∘ (gpTuple ∘ P)) = fun x => f (gpTuple (P x)) := funext fun _ => rfl
  rw [heq] at h; exact h

@[fun_prop] theorem gp_n (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).n) e encUnary :=
  gpField (f := fun t => t.1) (by fun_prop) hP
@[fun_prop] theorem gp_c (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).c) e encUnary :=
  gpField (f := fun t => t.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_d (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).d) e encUnary :=
  gpField (f := fun t => t.2.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_N (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).N) e encUnary :=
  gpField (f := fun t => t.2.2.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_k (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).k) e encUnary :=
  gpField (f := fun t => t.2.2.2.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_R (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).R) e encUnary :=
  gpField (f := fun t => t.2.2.2.2.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_ell (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).ell) e encUnary :=
  gpField (f := fun t => t.2.2.2.2.2.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_t (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).t) e encUnary :=
  gpField (f := fun t => t.2.2.2.2.2.2.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_h (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).h) e encUnary :=
  gpField (f := fun t => t.2.2.2.2.2.2.2.2.1) (by fun_prop) hP
@[fun_prop] theorem gp_G (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).G) e encUnary :=
  gpField (f := fun t => t.2.2.2.2.2.2.2.2.2) (by fun_prop) hP

end access

section gates
variable {γ : Type} {e : γ ↪ List Bool}

theorem gconjN {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encNat) (hb : ComputableTidilyInPolyTime b e encNat) :
    ComputableTidilyInPolyTime (fun x => Gate.conj (a x) (b x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((3 : ℕ), a x, b x)) e encNat3 :=
    (const 3).prod (ha.prod hb)
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((3 : ℕ), a x, b x)) = fun x => Gate.conj (a x) (b x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

@[fun_prop] theorem gconj {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) (hb : ComputableTidilyInPolyTime b e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.conj (a x) (b x)) e encGate :=
  gconjN (unary_to_binary.comp ha) (unary_to_binary.comp hb)

@[fun_prop] theorem gdisj {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) (hb : ComputableTidilyInPolyTime b e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.disj (a x) (b x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((4 : ℕ), a x, b x)) e encNat3 :=
    (const 4).prod ((unary_to_binary.comp ha).prod (unary_to_binary.comp hb))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((4 : ℕ), a x, b x)) = fun x => Gate.disj (a x) (b x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

@[fun_prop] theorem ginput {a : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.input (a x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((1 : ℕ), a x, (0 : ℕ))) e encNat3 :=
    (const 1).prod ((unary_to_binary.comp ha).prod (const 0))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((1 : ℕ), a x, (0 : ℕ))) = fun x => Gate.input (a x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

@[fun_prop] theorem gneg {a : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.neg (a x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((2 : ℕ), a x, (0 : ℕ))) e encNat3 :=
    (const 2).prod ((unary_to_binary.comp ha).prod (const 0))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((2 : ℕ), a x, (0 : ℕ))) = fun x => Gate.neg (a x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

theorem gconst (b : Bool) : ComputableTidilyInPolyTime (fun _ : γ => Gate.const b) e encGate :=
  const _

def shiftT (off ib : ℕ) (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if q.1 < 1 then q else if q.1 < 2 then (q.1, ib + q.2.1, q.2.2)
  else (q.1, q.2.1 + off, q.2.2 + off)

theorem shiftGate_eq (off ib : ℕ) (g : Gate) :
    shiftGate off ib g = gateOfTriple (shiftT off ib (gateTriple g)) := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem shiftGate_ptime {off ib : γ → ℕ} {g : γ → Gate}
    (hoff : ComputableTidilyInPolyTime off e encUnary) (hib : ComputableTidilyInPolyTime ib e encUnary)
    (hg : ComputableTidilyInPolyTime g e encGate) :
    ComputableTidilyInPolyTime (fun x => shiftGate (off x) (ib x) (g x)) e encGate := by
  have hq : ComputableTidilyInPolyTime (fun x => gateTriple (g x)) e encNat3 := by
    have h := gateTriple_ptime.comp hg
    have heq : (gateTriple ∘ g) = fun x => gateTriple (g x) := funext fun _ => rfl
    rw [heq] at h; exact h
  have h1 : ComputableTidilyInPolyTime (fun x => (gateTriple (g x)).1) e encNat := hq.fst'
  have h2 : ComputableTidilyInPolyTime (fun x => (gateTriple (g x)).2.1) e encNat := hq.snd'.fst'
  have h3 : ComputableTidilyInPolyTime (fun x => (gateTriple (g x)).2.2) e encNat := hq.snd'.snd'
  have ho := unary_to_binary.comp hoff
  have hi := unary_to_binary.comp hib
  have hs : ComputableTidilyInPolyTime (fun x => shiftT (off x) (ib x) (gateTriple (g x))) e encNat3 := by
    unfold shiftT
    refine ite_decide (binary_lt' h1 (const 1)) hq ?_
    refine ite_decide (binary_lt' h1 (const 2)) ?_ ?_
    · exact h1.prod ((binary_add' hi h2).prod h3)
    · exact h1.prod ((binary_add' h2 ho).prod (binary_add' h3 ho))
  have h := gateOfTriple_ptime.comp hs
  have heq : (gateOfTriple ∘ fun x => shiftT (off x) (ib x) (gateTriple (g x))) =
      fun x => shiftGate (off x) (ib x) (g x) := by
    funext x; simp only [Function.comp_apply, shiftGate_eq]
  rw [heq] at h; exact h

end gates

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

abbrev Y35 := GP × List Gate × List ℕ
abbrev encY35 : Y35 ↪ List Bool := encPair encGP (encPair (encList encGate) (encList encNat))
abbrev Z35 := Y35 × ℕ
abbrev encZ35 : Z35 ↪ List Bool := encPair encY35 encUnary

section helpers
variable {γ : Type} {e : γ ↪ List Bool}

@[fun_prop] theorem iteTestBit {j b A B : γ → ℕ}
    (hj : ComputableTidilyInPolyTime j e encUnary) (hb : ComputableTidilyInPolyTime b e encUnary)
    (hA : ComputableTidilyInPolyTime A e encUnary) (hB : ComputableTidilyInPolyTime B e encUnary) :
    ComputableTidilyInPolyTime (fun x => if (j x).testBit (b x) = true then A x else B x) e encUnary := by
  have hc : ComputableTidilyInPolyTime (fun x => decide ((j x).testBit (b x) = true)) e encBool := by
    simp only [Bool.decide_eq_true]; exact binary_testBit (unary_to_binary.comp hj) hb
  exact ite_decide hc hA hB

@[fun_prop] theorem iteLt {a b A B : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) (hb : ComputableTidilyInPolyTime b e encUnary)
    (hA : ComputableTidilyInPolyTime A e encUnary) (hB : ComputableTidilyInPolyTime B e encUnary) :
    ComputableTidilyInPolyTime (fun x => if a x < b x then A x else B x) e encUnary :=
  ite_decide (unary_lt' ha hb) hA hB

theorem sWire_ptime {P : γ → GP} {co : γ → List ℕ} {i col : γ → ℕ}
    (hP : ComputableTidilyInPolyTime P e encGP) (hco : ComputableTidilyInPolyTime co e (encList encNat))
    (hi : ComputableTidilyInPolyTime i e encUnary) (hcol : ComputableTidilyInPolyTime col e encUnary) :
    ComputableTidilyInPolyTime (fun x => sWire (P x) (co x) (i x) (col x)) e encNat := by
  unfold sWire GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg
  have hg : ComputableTidilyInPolyTime (fun x => (co x).getD (col x % (P x).n) 0) e encNat :=
    (listGetD (encA := encNat) (encL := encList encNat) 0).comp (hco.prod (by fun_prop))
  have hu : ComputableTidilyInPolyTime (fun x => (P x).t * (P x).R - 1 + i x *
      ((P x).d * (P x).G + (P x).h + (P x).ell * ((P x).h + 1) + (P x).k * (1 + 5 * (P x).N) +
        (P x).R * (2 * (P x).ell + 5)) + col x / (P x).n * (P x).G) e encUnary := by fun_prop
  exact binary_add' (unary_to_binary.comp hu) hg

@[fun_prop] theorem gconj_sWire {a : γ → ℕ} {P : γ → GP} {co : γ → List ℕ} {i col : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary)
    (hP : ComputableTidilyInPolyTime P e encGP) (hco : ComputableTidilyInPolyTime co e (encList encNat))
    (hi : ComputableTidilyInPolyTime i e encUnary) (hcol : ComputableTidilyInPolyTime col e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.conj (a x) (sWire (P x) (co x) (i x) (col x))) e encGate :=
  gconjN (unary_to_binary.comp ha) (sWire_ptime hP hco hi hcol)

end helpers

section sections
variable {γ : Type} {e : γ ↪ List Bool} {P : γ → GP} {i : γ → ℕ}

theorem gpFields (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => (P x).n) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).c) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).d) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).N) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).k) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).R) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).ell) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).t) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).h) e encUnary ∧
    ComputableTidilyInPolyTime (fun x => (P x).G) e encUnary :=
  ⟨gp_n hP, gp_c hP, gp_d hP, gp_N hP, gp_k hP, gp_R hP, gp_ell hP, gp_t hP, gp_h hP, gp_G hP⟩

theorem negGates_ptime (hP : ComputableTidilyInPolyTime P e encGP)
    (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => negGates (P x) (i x)) e (encList encGate) := by
  unfold negGates GP.inIdx GP.inBlk GP.W
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := gpFields hP
  refine mapWithInput (range.comp h9) ?_
  have hP1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => P q.1) (encPair e encUnary) encGP :=
    hP.comp (fst _ _)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := gpFields hP1
  have hi1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => i q.1) (encPair e encUnary) encUnary :=
    hi.comp (fst _ _)
  have hb : ComputableTidilyInPolyTime (fun q : γ × ℕ => q.2) (encPair e encUnary) encUnary := snd _ _
  fun_prop

theorem eqGates_ptime (hP : ComputableTidilyInPolyTime P e encGP)
    (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => eqGates (P x) (i x)) e (encList encGate) := by
  unfold eqGates
  obtain ⟨-, -, -, -, -, -, h7, -, -, -⟩ := gpFields hP
  refine flatMapWithInput (range.comp h7) ?_
  have hP1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => P q.1) (encPair e encUnary) encGP :=
    hP.comp (fst _ _)
  obtain ⟨-, -, -, -, -, -, -, -, f9, -⟩ := gpFields hP1
  refine cons' (const _) (mapWithInput (range.comp f9) ?_)
  have hP2 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => P q.1.1)
      (encPair (encPair e encUnary) encUnary) encGP := hP1.comp (fst _ _)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := gpFields hP2
  have hi2 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => i q.1.1)
      (encPair (encPair e encUnary) encUnary) encUnary := hi.comp ((fst _ _).comp (fst _ _))
  have hj : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => q.1.2)
      (encPair (encPair e encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hb : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => q.2)
      (encPair (encPair e encUnary) encUnary) encUnary := snd _ _
  have hA : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => (P q.1.1).eqG (i q.1.1) q.1.2 q.2)
      (encPair (encPair e encUnary) encUnary) encUnary := by
    unfold GP.eqG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hB1 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => (P q.1.1).inIdx (i q.1.1) q.2)
      (encPair (encPair e encUnary) encUnary) encUnary := by
    unfold GP.inIdx GP.inBlk GP.W; fun_prop
  have hB2 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × ℕ => (P q.1.1).wNeg (i q.1.1) q.2)
      (encPair (encPair e encUnary) encUnary) encUnary := by
    unfold GP.wNeg GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  exact gconj hA (iteTestBit hj hb hB1 hB2)

theorem copyGates_ptime {cg : γ → List Gate} (hP : ComputableTidilyInPolyTime P e encGP)
    (hcg : ComputableTidilyInPolyTime cg e (encList encGate))
    (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => copyGates (P x) (cg x) (i x)) e (encList encGate) := by
  unfold copyGates
  obtain ⟨-, -, h3, -, -, -, -, -, -, -⟩ := gpFields hP
  refine flatMapWithInput (range.comp h3) ?_
  have hP1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => P q.1) (encPair e encUnary) encGP :=
    hP.comp (fst _ _)
  refine mapWithInput (hcg.comp (fst _ _)) ?_
  have hP2 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × Gate => P q.1.1)
      (encPair (encPair e encUnary) encGate) encGP := hP1.comp (fst _ _)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := gpFields hP2
  have hi2 : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × Gate => i q.1.1)
      (encPair (encPair e encUnary) encGate) encUnary := hi.comp ((fst _ _).comp (fst _ _))
  have ha : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × Gate => q.1.2)
      (encPair (encPair e encUnary) encGate) encUnary := (snd _ _).comp (fst _ _)
  have hoff : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × Gate => (P q.1.1).Bb (i q.1.1) + q.1.2 * (P q.1.1).G)
      (encPair (encPair e encUnary) encGate) encUnary := by
    unfold GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hib : ComputableTidilyInPolyTime (fun q : (γ × ℕ) × Gate => (P q.1.1).inU (i q.1.1) q.1.2)
      (encPair (encPair e encUnary) encGate) encUnary := by
    unfold GP.inU GP.inBlk GP.W; fun_prop
  exact shiftGate_ptime hoff hib (snd _ _)

theorem xorRow_ptime {co : γ → List ℕ} {r : γ → ℕ} (hP : ComputableTidilyInPolyTime P e encGP)
    (hco : ComputableTidilyInPolyTime co e (encList encNat))
    (hi : ComputableTidilyInPolyTime i e encUnary) (hr : ComputableTidilyInPolyTime r e encUnary) :
    ComputableTidilyInPolyTime (fun x => xorRow (P x) (co x) (i x) (r x)) e (encList encGate) := by
  unfold xorRow
  obtain ⟨-, -, -, h4, -, -, -, -, -, -⟩ := gpFields hP
  refine cons' (const _) (flatMapWithInput (range.comp h4) ?_)
  have hP1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => P q.1) (encPair e encUnary) encGP :=
    hP.comp (fst _ _)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := gpFields hP1
  have hi1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => i q.1) (encPair e encUnary) encUnary :=
    hi.comp (fst _ _)
  have hr1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => r q.1) (encPair e encUnary) encUnary :=
    hr.comp (fst _ _)
  have hco1 : ComputableTidilyInPolyTime (fun q : γ × ℕ => co q.1) (encPair e encUnary)
    (encList encNat) := hco.comp (fst _ _)
  have hc : ComputableTidilyInPolyTime (fun q : γ × ℕ => q.2) (encPair e encUnary) encUnary := snd _ _
  have hx : ∀ s : ℕ, ComputableTidilyInPolyTime (fun q : γ × ℕ => (P q.1).xG (i q.1) (r q.1) (5 * q.2 + s))
      (encPair e encUnary) encUnary := by
    intro s; unfold GP.xG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hx0 : ComputableTidilyInPolyTime (fun q : γ × ℕ => (P q.1).xG (i q.1) (r q.1) (5 * q.2))
      (encPair e encUnary) encUnary := by
    unfold GP.xG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hA : ComputableTidilyInPolyTime (fun q : γ × ℕ => (P q.1).inA (i q.1) (r q.1 * (P q.1).N + q.2))
      (encPair e encUnary) encUnary := by
    unfold GP.inA GP.inBlk GP.W; fun_prop
  exact cons' (gconj_sWire hA hP1 hco1 hi1 hc) (cons' (gdisj hx0 (hx 1)) (cons' (gconj hx0 (hx 1))
    (cons' (gneg (hx 3)) (cons' (gconj (hx 2) (hx 4)) (const [])))))

theorem xorGates_ptime {co : γ → List ℕ} (hP : ComputableTidilyInPolyTime P e encGP)
    (hco : ComputableTidilyInPolyTime co e (encList encNat))
    (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => xorGates (P x) (co x) (i x)) e (encList encGate) := by
  unfold xorGates
  obtain ⟨-, -, -, -, h5, -, -, -, -, -⟩ := gpFields hP
  exact flatMapWithInput (range.comp h5)
    (xorRow_ptime (hP.comp (fst _ _)) (hco.comp (fst _ _)) (hi.comp (fst _ _)) (snd _ _))

theorem selRow_ptime {q : γ → ℕ} (hP : ComputableTidilyInPolyTime P e encGP)
    (hi : ComputableTidilyInPolyTime i e encUnary) (hq : ComputableTidilyInPolyTime q e encUnary) :
    ComputableTidilyInPolyTime (fun x => selRow (P x) (i x) (q x)) e (encList encGate) := by
  unfold selRow
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := gpFields hP
  have hs : ∀ s : ℕ, ComputableTidilyInPolyTime (fun x => (P x).sG (i x) (q x) (2 * (P x).ell + s))
      e encUnary := by
    intro s; unfold GP.sG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hs0 : ComputableTidilyInPolyTime (fun x => (P x).sG (i x) (q x) (2 * (P x).ell))
      e encUnary := by
    unfold GP.sG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hv : ComputableTidilyInPolyTime (fun x => valWire (P x) (i x) (q x)) e encUnary := by
    unfold valWire
    refine iteLt (by fun_prop) (by fun_prop) ?_ ?_
    · unfold GP.inA GP.inBlk GP.W; fun_prop
    · unfold GP.xG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  refine cons' (const _) (listAppend' (flatMapWithInput (range.comp f7) ?_)
    (cons' (gdisj hv hs0) (cons' (gconj hv hs0) (cons' (gneg (hs 2)) (cons' (gconj (hs 1) (hs 3))
      (const []))))))
  have hP1 : ComputableTidilyInPolyTime (fun z : γ × ℕ => P z.1) (encPair e encUnary) encGP :=
    hP.comp (fst _ _)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := gpFields hP1
  have hi1 : ComputableTidilyInPolyTime (fun z : γ × ℕ => i z.1) (encPair e encUnary) encUnary :=
    hi.comp (fst _ _)
  have hq1 : ComputableTidilyInPolyTime (fun z : γ × ℕ => q z.1) (encPair e encUnary) encUnary :=
    hq.comp (fst _ _)
  have hj : ComputableTidilyInPolyTime (fun z : γ × ℕ => z.2) (encPair e encUnary) encUnary := snd _ _
  have he : ComputableTidilyInPolyTime (fun z : γ × ℕ => (P z.1).eqWire (i z.1) z.2)
      (encPair e encUnary) encUnary := by
    unfold GP.eqWire GP.eqG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hsh : ComputableTidilyInPolyTime (fun z : γ × ℕ => (P z.1).inShift z.2 (q z.1))
      (encPair e encUnary) encUnary := by
    unfold GP.inShift; fun_prop
  have hs2 : ComputableTidilyInPolyTime (fun z : γ × ℕ => (P z.1).sG (i z.1) (q z.1) (2 * z.2))
      (encPair e encUnary) encUnary := by
    unfold GP.sG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  have hs3 : ComputableTidilyInPolyTime (fun z : γ × ℕ => (P z.1).sG (i z.1) (q z.1) (2 * z.2 + 1))
      (encPair e encUnary) encUnary := by
    unfold GP.sG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  exact cons' (gconj he hsh) (cons' (gdisj hs2 hs3) (const []))

theorem selGates_ptime (hP : ComputableTidilyInPolyTime P e encGP)
    (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => selGates (P x) (i x)) e (encList encGate) := by
  unfold selGates
  obtain ⟨-, -, -, -, -, h6, -, -, -, -⟩ := gpFields hP
  exact flatMapWithInput (range.comp h6) (selRow_ptime (hP.comp (fst _ _)) (hi.comp (fst _ _)) (snd _ _))

theorem blockGates_ptime {cg : γ → List Gate} {co : γ → List ℕ}
    (hP : ComputableTidilyInPolyTime P e encGP)
    (hcg : ComputableTidilyInPolyTime cg e (encList encGate))
    (hco : ComputableTidilyInPolyTime co e (encList encNat))
    (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => blockGates (P x) (cg x) (co x) (i x)) e (encList encGate) := by
  unfold blockGates
  exact listAppend' (listAppend' (listAppend' (listAppend' (copyGates_ptime hP hcg hi)
    (negGates_ptime hP hi)) (eqGates_ptime hP hi)) (xorGates_ptime hP hco hi)) (selGates_ptime hP hi)

end sections

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

def refsLt (b : ℕ) : Gate → Prop
  | .const _ => True
  | .input _ => True
  | .neg i => i < b
  | .conj i j => i < b ∧ j < b
  | .disj i j => i < b ∧ j < b

theorem refsLt_of_valid {inp b : ℕ} {g : Gate} (h : g.valid inp b = true) : refsLt b g := by
  cases g <;> simp_all [Gate.valid, refsLt]

theorem eval_congr {b : ℕ} {g : Gate} (hg : refsLt b g) (x v1 v2 : Bits)
    (hv : ∀ i < b, v1.getD i false = v2.getD i false) : g.eval x v1 = g.eval x v2 := by
  cases g with
  | const _ => rfl
  | input _ => rfl
  | neg i => simp only [Gate.eval, hv i hg]
  | conj i j => simp only [Gate.eval, hv i hg.1, hv j hg.2]
  | disj i j => simp only [Gate.eval, hv i hg.1, hv j hg.2]

def vals (x : Bits) (gs : List Gate) : Bits := gs.foldl (fun vs g => vs ++ [g.eval x vs]) []

theorem vals_append_single (x : Bits) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem vals_length (x : Bits) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vals_append_single, ih]

theorem getD_append_left' {l l' : Bits} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem vals_char (x : Bits) (gs : List Gate)
    (hgs : ∀ j (hj : j < gs.length), refsLt j gs[j]) :
    ∀ j (hj : j < gs.length), (vals x gs).getD j false = gs[j].eval x (vals x gs) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    have hgs' : ∀ j (hj : j < gs.length), refsLt j gs[j] := by
      intro j hj
      have := hgs j (by simp; omega)
      simpa [List.getElem_append_left hj] using this
    have hlen := vals_length x gs
    intro j hj
    rw [vals_append_single]
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j gs.length with hj' | hj'
    · rw [getD_append_left' (by omega), ih hgs' j hj', List.getElem_append_left hj']
      apply eval_congr (hgs' j hj')
      intro i hi
      rw [getD_append_left' (by omega)]
    · have hje : j = gs.length := by omega
      subst hje
      have hg := hgs gs.length (by simp)
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hg ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      apply eval_congr hg
      intro i hi
      rw [getD_append_left' (by omega)]

theorem circuit_eval_eq (C : Circuit) (x : Bits) :
    C.eval x = C.outputs.map (fun j => (vals x C.gates).getD j false) := rfl

theorem getElem?_flatMap_range {α : Type} (T B : ℕ) (f : ℕ → List α)
    (hf : ∀ i < T, (f i).length = B) (i r : ℕ) (hi : i < T) (hr : r < B) :
    ((List.range T).flatMap f)[i * B + r]? = (f i)[r]? := by
  induction T with
  | zero => omega
  | succ T ih =>
    have hlen : ((List.range T).flatMap f).length = T * B := by
      rw [List.length_flatMap]
      have : ∀ a ∈ List.range T, (f a).length = B := fun a ha => hf a (by simp at ha; omega)
      rw [List.map_congr_left this]; simp
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge i T with h | h
    · rw [List.getElem?_append_left (by rw [hlen]; nlinarith)]
      exact ih (fun i hi => hf i (by omega)) h
    · have : i = T := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      congr 1; omega

theorem length_flatMap_range {α : Type} (T B : ℕ) (f : ℕ → List α)
    (hf : ∀ i < T, (f i).length = B) : ((List.range T).flatMap f).length = T * B := by
  rw [List.length_flatMap]
  have : ∀ a ∈ List.range T, (f a).length = B := fun a ha => hf a (by simp at ha; omega)
  rw [List.map_congr_left this]; simp

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

variable (p : GP) (cg : List Gate) (co : List ℕ)

theorem copyGates_length (hG : p.G = cg.length) (i : ℕ) :
    (copyGates p cg i).length = p.d * p.G := by
  unfold copyGates; rw [length_flatMap_range p.d cg.length _ (fun _ _ => by simp)]; rw [hG]

theorem negGates_length (i : ℕ) : (negGates p i).length = p.h := by simp [negGates]

theorem eqGates_length (i : ℕ) : (eqGates p i).length = p.ell * (p.h + 1) := by
  unfold eqGates; rw [length_flatMap_range p.ell (p.h + 1) _ (fun _ _ => by simp)]

theorem xorRow_length (i r : ℕ) : (xorRow p co i r).length = 1 + 5 * p.N := by
  unfold xorRow
  rw [List.length_cons, length_flatMap_range p.N 5 _ (fun _ _ => by simp)]; ring

theorem xorGates_length (i : ℕ) : (xorGates p co i).length = p.k * (1 + 5 * p.N) := by
  unfold xorGates; rw [length_flatMap_range p.k _ _ (fun r _ => xorRow_length p co i r)]

theorem selRow_length (i q : ℕ) : (selRow p i q).length = 2 * p.ell + 5 := by
  unfold selRow
  rw [List.length_cons, List.length_append, length_flatMap_range p.ell 2 _ (fun _ _ => by simp)]
  simp; ring

theorem selGates_length (i : ℕ) : (selGates p i).length = p.R * (2 * p.ell + 5) := by
  unfold selGates; rw [length_flatMap_range p.R _ _ (fun q _ => selRow_length p i q)]

theorem blockGates_length (hG : p.G = cg.length) (i : ℕ) :
    (blockGates p cg co i).length = p.BS := by
  simp only [blockGates, List.length_append, copyGates_length p cg hG, negGates_length,
    eqGates_length, xorGates_length, selGates_length, GP.BS, GP.offS, GP.offX, GP.offEq,
    GP.offNeg]

theorem buildGates_length (hG : p.G = cg.length) :
    (buildGates p cg co).length = p.m + p.t * p.BS := by
  unfold buildGates
  rw [List.length_append, length_flatMap_range p.t p.BS _
    (fun i _ => blockGates_length p cg co hG i)]
  simp

theorem gat_input (e : ℕ) (he : e < p.m) : (buildGates p cg co)[e]? = some (.input e) := by
  unfold buildGates
  rw [List.getElem?_append_left (by simpa using he)]
  simp [he]

theorem gat_block (hG : p.G = cg.length) (i r : ℕ) (hi : i < p.t) (hr : r < p.BS) :
    (buildGates p cg co)[p.Bb i + r]? = (blockGates p cg co i)[r]? := by
  unfold buildGates GP.Bb
  rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega),
    List.length_map, List.length_range,
    show p.m + i * p.BS + r - p.m = i * p.BS + r by omega]
  exact getElem?_flatMap_range p.t p.BS _ (fun i _ => blockGates_length p cg co hG i) i r hi hr

theorem blk_copy (hG : p.G = cg.length) (i a g : ℕ) (ha : a < p.d) (hg : g < p.G) :
    (blockGates p cg co i)[a * p.G + g]? =
      some (shiftGate (p.Bb i + a * p.G) (p.inU i a) (cg[g]'(by omega))) := by
  have hlt : a * p.G + g < p.d * p.G := by nlinarith
  unfold blockGates
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [copyGates_length p cg hG]; exact hlt)]
  unfold copyGates
  rw [getElem?_flatMap_range p.d p.G _ (fun _ _ => by simp [hG]) a g ha hg]
  simp [List.getElem?_map, List.getElem?_eq_getElem (show g < cg.length by omega)]

theorem blk_neg (hG : p.G = cg.length) (i b : ℕ) (hb : b < p.h) :
    (blockGates p cg co i)[p.offNeg + b]? = some (.neg (p.inIdx i b)) := by
  unfold blockGates
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [copyGates_length p cg hG]; simp [GP.offNeg]),
    copyGates_length p cg hG, show p.offNeg + b - p.d * p.G = b by simp [GP.offNeg],
    List.getElem?_append_left (by rw [negGates_length]; exact hb)]
  simp [negGates, hb]

theorem blk_eq_pre (hG : p.G = cg.length) (i r : ℕ) (hr : r < p.ell * (p.h + 1)) :
    (blockGates p cg co i)[p.offEq + r]? = (eqGates p i)[r]? := by
  unfold blockGates
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [copyGates_length p cg hG]; simp only [GP.offEq, GP.offNeg]; omega),
    copyGates_length p cg hG,
    List.getElem?_append_right (by rw [negGates_length]; simp only [GP.offEq, GP.offNeg]; omega),
    negGates_length,
    show p.offEq + r - p.d * p.G - p.h = r by simp [GP.offEq, GP.offNeg]; omega,
    List.getElem?_append_left (by rw [eqGates_length]; exact hr)]

theorem blk_eq0 (hG : p.G = cg.length) (i j : ℕ) (hj : j < p.ell) :
    (blockGates p cg co i)[p.offEq + j * (p.h + 1)]? = some (.const true) := by
  rw [← Nat.add_zero (j * (p.h + 1)), blk_eq_pre p cg co hG i _ (by nlinarith)]
  unfold eqGates
  rw [getElem?_flatMap_range p.ell (p.h + 1) _ (fun _ _ => by simp) j 0 hj (by omega)]
  simp

theorem blk_eqS (hG : p.G = cg.length) (i j b : ℕ) (hj : j < p.ell) (hb : b < p.h) :
    (blockGates p cg co i)[p.offEq + j * (p.h + 1) + (b + 1)]? =
      some (.conj (p.eqG i j b) (if j.testBit b then p.inIdx i b else p.wNeg i b)) := by
  rw [Nat.add_assoc, blk_eq_pre p cg co hG i _ (by nlinarith)]
  unfold eqGates
  rw [getElem?_flatMap_range p.ell (p.h + 1) _ (fun _ _ => by simp) j (b + 1) hj (by omega)]
  simp [hb]

theorem blk_x_pre (hG : p.G = cg.length) (i r : ℕ) (hr : r < p.k * (1 + 5 * p.N)) :
    (blockGates p cg co i)[p.offX + r]? = (xorGates p co i)[r]? := by
  have e1 : p.offX + r = p.d * p.G + (p.h + (p.ell * (p.h + 1) + r)) := by
    simp only [GP.offX, GP.offEq, GP.offNeg]; omega
  unfold blockGates
  simp only [List.append_assoc]
  rw [e1, List.getElem?_append_right (by rw [copyGates_length p cg hG]; omega),
    copyGates_length p cg hG, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [negGates_length]; omega), negGates_length,
    Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [eqGates_length]; omega), eqGates_length,
    Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [xorGates_length]; exact hr)]

theorem blk_xrow (hG : p.G = cg.length) (i r e : ℕ) (hr : r < p.k) (he : e < 1 + 5 * p.N) :
    (blockGates p cg co i)[p.offX + (r * (1 + 5 * p.N) + e)]? = (xorRow p co i r)[e]? := by
  rw [blk_x_pre p cg co hG i _ (by nlinarith)]
  unfold xorGates
  rw [getElem?_flatMap_range p.k _ _ (fun r _ => xorRow_length p co i r) r e hr he]

theorem xorRow_zero (i r : ℕ) : (xorRow p co i r)[0]? = some (.const false) := by
  simp [xorRow]

theorem xorRow_col (i r col s : ℕ) (hcol : col < p.N) (hs : s < 5) :
    (xorRow p co i r)[5 * col + s + 1]? =
      [Gate.conj (p.inA i (r * p.N + col)) (sWire p co i col),
       .disj (p.xG i r (5 * col)) (p.xG i r (5 * col + 1)),
       .conj (p.xG i r (5 * col)) (p.xG i r (5 * col + 1)),
       .neg (p.xG i r (5 * col + 3)),
       .conj (p.xG i r (5 * col + 2)) (p.xG i r (5 * col + 4))][s]? := by
  unfold xorRow
  rw [List.getElem?_cons_succ, show 5 * col + s = col * 5 + s by ring,
    getElem?_flatMap_range p.N 5 _ (fun _ _ => by simp) col s hcol hs]

theorem blk_s_pre (hG : p.G = cg.length) (i r : ℕ) (hr : r < p.R * (2 * p.ell + 5)) :
    (blockGates p cg co i)[p.offS + r]? = (selGates p i)[r]? := by
  unfold blockGates
  rw [List.getElem?_append_right (by
      simp only [List.length_append, copyGates_length p cg hG, negGates_length, eqGates_length,
        xorGates_length, GP.offS, GP.offX, GP.offEq, GP.offNeg]; omega)]
  simp only [List.length_append, copyGates_length p cg hG, negGates_length, eqGates_length,
    xorGates_length]
  congr 1
  simp only [GP.offS, GP.offX, GP.offEq, GP.offNeg]; omega

theorem blk_srow (hG : p.G = cg.length) (i q e : ℕ) (hq : q < p.R) (he : e < 2 * p.ell + 5) :
    (blockGates p cg co i)[p.offS + (q * (2 * p.ell + 5) + e)]? = (selRow p i q)[e]? := by
  rw [blk_s_pre p cg co hG i _ (by nlinarith)]
  unfold selGates
  rw [getElem?_flatMap_range p.R _ _ (fun q _ => selRow_length p i q) q e hq he]

theorem selRow_zero (i q : ℕ) : (selRow p i q)[0]? = some (.const false) := by
  simp [selRow]

theorem selRow_j (i q j s : ℕ) (hj : j < p.ell) (hs : s < 2) :
    (selRow p i q)[2 * j + s + 1]? =
      [Gate.conj (p.eqWire i j) (p.inShift j q),
       .disj (p.sG i q (2 * j)) (p.sG i q (2 * j + 1))][s]? := by
  unfold selRow
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by
      rw [length_flatMap_range p.ell 2 _ (fun _ _ => by simp)]; omega),
    show 2 * j + s = j * 2 + s by ring,
    getElem?_flatMap_range p.ell 2 _ (fun _ _ => by simp) j s hj hs]

theorem selRow_tail (i q s : ℕ) (hs : s < 4) :
    (selRow p i q)[2 * p.ell + s + 1]? =
      [Gate.disj (valWire p i q) (p.sG i q (2 * p.ell)),
       .conj (valWire p i q) (p.sG i q (2 * p.ell)),
       .neg (p.sG i q (2 * p.ell + 2)),
       .conj (p.sG i q (2 * p.ell + 1)) (p.sG i q (2 * p.ell + 3))][s]? := by
  unfold selRow
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by
      rw [length_flatMap_range p.ell 2 _ (fun _ _ => by simp)]; omega),
    length_flatMap_range p.ell 2 _ (fun _ _ => by simp),
    show 2 * p.ell + s - p.ell * 2 = s by omega]

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

def ValidFrom (inp base : ℕ) (l : List Gate) : Prop :=
  ∀ j (hj : j < l.length), l[j].valid inp (base + j) = true

theorem validFrom_nil (inp base : ℕ) : ValidFrom inp base [] := fun j hj => by simp at hj

theorem validFrom_append {inp base : ℕ} {l1 l2 : List Gate} (h1 : ValidFrom inp base l1)
    (h2 : ValidFrom inp (base + l1.length) l2) : ValidFrom inp base (l1 ++ l2) := by
  intro j hj
  rcases Nat.lt_or_ge j l1.length with h | h
  · rw [List.getElem_append_left h]; exact h1 j h
  · rw [List.getElem_append_right h]
    have := h2 (j - l1.length) (by simp at hj; omega)
    rwa [show base + l1.length + (j - l1.length) = base + j by omega] at this

theorem validFrom_cons {inp base : ℕ} {g : Gate} {l : List Gate} (hg : g.valid inp base = true)
    (hl : ValidFrom inp (base + 1) l) : ValidFrom inp base (g :: l) := by
  have := validFrom_append (l1 := [g]) (l2 := l) (base := base) (inp := inp)
    (fun j hj => by simp at hj; subst hj; simpa using hg) (by simpa using hl)
  simpa using this

theorem validFrom_map_range {inp base n : ℕ} {f : ℕ → Gate}
    (hf : ∀ b < n, (f b).valid inp (base + b) = true) :
    ValidFrom inp base ((List.range n).map f) := by
  intro j hj; simp at hj; simpa using hf j hj

theorem validFrom_flatMap_range {inp base T B : ℕ} {f : ℕ → List Gate}
    (hlen : ∀ i < T, (f i).length = B) (hf : ∀ i < T, ValidFrom inp (base + i * B) (f i)) :
    ValidFrom inp base ((List.range T).flatMap f) := by
  induction T with
  | zero => simpa using validFrom_nil inp base
  | succ T ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply validFrom_append (ih (fun i hi => hlen i (by omega)) (fun i hi => hf i (by omega)))
    rw [length_flatMap_range T B f (fun i hi => hlen i (by omega))]
    exact hf T (by omega)

theorem validFrom_list {inp base : ℕ} {l : List Gate}
    (h : ∀ j (hj : j < l.length), l[j].valid inp (base + j) = true) : ValidFrom inp base l := h

structure Good (p : GP) (cg : List Gate) (co : List ℕ) : Prop where
  hN : p.N = p.d * p.n
  hR : p.R = p.k * p.N + p.k
  hU : p.U + 1 ≤ p.Q
  hco : co.length = p.n
  hcoG : ∀ o ∈ co, o < cg.length
  hG : p.G = cg.length
  hcg : ∀ j (hj : j < cg.length), cg[j].valid p.c j = true

variable {p : GP} {cg : List Gate} {co : List ℕ}

theorem Good.U_le_m (hp : Good p cg co) : p.U ≤ p.m := by
  have := hp.hU; unfold GP.m; omega

theorem inBlk_add_lt (hp : Good p cg co) {i e : ℕ} (hi : i < p.t) (he : e < p.W) :
    p.inBlk i + e < p.m := by
  have h1 := hp.U_le_m
  have : (i + 1) * p.W ≤ p.t * p.W := Nat.mul_le_mul_right _ (by omega)
  unfold GP.U at h1; unfold GP.inBlk; nlinarith

theorem inIdx_lt (hp : Good p cg co) {i b : ℕ} (hi : i < p.t) (hb : b < p.h) :
    p.inIdx i b < p.m := inBlk_add_lt hp hi (by unfold GP.W; omega)

theorem inU_lt (hp : Good p cg co) {i a e : ℕ} (hi : i < p.t) (ha : a < p.d) (he : e < p.c) :
    p.inU i a + e < p.m := by
  have : (a + 1) * p.c ≤ p.d * p.c := Nat.mul_le_mul_right _ (by omega)
  have := inBlk_add_lt hp hi (e := p.h + a * p.c + e) (by unfold GP.W; nlinarith)
  unfold GP.inU; omega

theorem inA_lt (hp : Good p cg co) {i q : ℕ} (hi : i < p.t) (hq : q < p.k * p.N) :
    p.inA i q < p.m := by
  have := inBlk_add_lt hp hi (e := p.h + p.d * p.c + q) (by unfold GP.W; omega)
  unfold GP.inA; omega

theorem inShift_lt (hp : Good p cg co) {j q : ℕ} (hj : j < p.ell) (hq : q < p.R) :
    p.inShift j q < p.m := by
  have h1 := hp.U_le_m
  have : (j + 1) * p.R ≤ p.ell * p.R := Nat.mul_le_mul_right _ (by omega)
  unfold GP.U at h1; unfold GP.inShift; nlinarith

theorem shiftGate_valid (hp : Good p cg co) {i a g : ℕ} (hi : i < p.t) (ha : a < p.d)
    (hg : g < cg.length) (base : ℕ) (hbase : base = p.Bb i + a * p.G) :
    (shiftGate base (p.inU i a) cg[g]).valid p.m (base + g) = true := by
  have hv := hp.hcg g hg
  generalize cg[g] = gg at hv ⊢
  cases gg with
  | const b => rfl
  | input j =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [shiftGate, Gate.valid, decide_eq_true_eq]
    exact inU_lt hp hi ha hv
  | neg j => simp only [Gate.valid, decide_eq_true_eq] at hv; simp [shiftGate, Gate.valid]; omega
  | conj j j' =>
    simp only [Gate.valid, decide_eq_true_eq] at hv; simp [shiftGate, Gate.valid]; omega
  | disj j j' =>
    simp only [Gate.valid, decide_eq_true_eq] at hv; simp [shiftGate, Gate.valid]; omega

theorem sWire_lt (hp : Good p cg co) {i col : ℕ} (hcol : col < p.N) :
    sWire p co i col < p.Bb i + p.d * p.G := by
  have hn : 0 < p.n := by
    rcases Nat.eq_zero_or_pos p.n with h | h
    · rw [hp.hN, h] at hcol; simp at hcol
    · exact h
  have h1 : col / p.n < p.d := by
    rw [Nat.div_lt_iff_lt_mul hn]; rw [hp.hN] at hcol; exact hcol
  have h2 : co.getD (col % p.n) 0 < p.G := by
    have hm : col % p.n < co.length := by rw [hp.hco]; exact Nat.mod_lt _ hn
    rw [List.getD_eq_getElem _ _ hm, hp.hG]
    exact hp.hcoG _ (List.getElem_mem hm)
  have : (col / p.n + 1) * p.G ≤ p.d * p.G := Nat.mul_le_mul_right _ h1
  unfold sWire; nlinarith

theorem copyGates_valid (hp : Good p cg co) {i : ℕ} (hi : i < p.t) :
    ValidFrom p.m (p.Bb i) (copyGates p cg i) := by
  unfold copyGates
  apply validFrom_flatMap_range (B := p.G) (fun _ _ => by simp [hp.hG])
  intro a ha j hj
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  exact shiftGate_valid hp hi ha hj _ rfl

theorem negGates_valid (hp : Good p cg co) {i : ℕ} (hi : i < p.t) :
    ValidFrom p.m (p.Bb i + p.d * p.G) (negGates p i) := by
  unfold negGates
  apply validFrom_map_range
  intro b hb
  simp only [Gate.valid, decide_eq_true_eq]
  have := inIdx_lt hp hi hb
  unfold GP.Bb; omega

theorem eqGates_valid (hp : Good p cg co) {i : ℕ} (hi : i < p.t) :
    ValidFrom p.m (p.Bb i + p.d * p.G + p.h) (eqGates p i) := by
  unfold eqGates
  apply validFrom_flatMap_range (B := p.h + 1) (fun _ _ => by simp)
  intro j hj
  apply validFrom_cons rfl
  apply validFrom_map_range
  intro b hb
  simp only [Gate.valid, decide_eq_true_eq]
  have := inIdx_lt hp hi hb
  refine ⟨by simp only [GP.eqG, GP.offEq, GP.offNeg]; omega, ?_⟩
  split
  · unfold GP.Bb; omega
  · simp only [GP.wNeg, GP.offNeg]; omega

theorem xorGates_valid (hp : Good p cg co) {i : ℕ} (hi : i < p.t) :
    ValidFrom p.m (p.Bb i + p.offX) (xorGates p co i) := by
  unfold xorGates
  apply validFrom_flatMap_range (B := 1 + 5 * p.N) (fun r _ => xorRow_length p co i r)
  intro r hr
  unfold xorRow
  apply validFrom_cons rfl
  apply validFrom_flatMap_range (B := 5) (fun _ _ => by simp)
  intro col hcol
  apply validFrom_list
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  have hsw := sWire_lt hp (i := i) hcol
  have hrc : r * p.N + col < p.k * p.N := by
    have : (r + 1) * p.N ≤ p.k * p.N := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hA := inA_lt hp hi hrc
  have hoff : p.Bb i + p.d * p.G ≤ p.Bb i + p.offX := by
    simp only [GP.offX, GP.offEq, GP.offNeg]; omega
  have hBb : p.m ≤ p.Bb i := by unfold GP.Bb; omega
  interval_cases j <;> simp [Gate.valid, GP.xG] <;> first | omega | (constructor <;> omega)

theorem selGates_valid (hp : Good p cg co) {i : ℕ} (hi : i < p.t) :
    ValidFrom p.m (p.Bb i + p.offS) (selGates p i) := by
  unfold selGates
  apply validFrom_flatMap_range (B := 2 * p.ell + 5) (fun q _ => selRow_length p i q)
  intro q hq
  unfold selRow
  apply validFrom_cons rfl
  apply validFrom_append
  · apply validFrom_flatMap_range (B := 2) (fun _ _ => by simp)
    intro j hj
    apply validFrom_list
    intro e he
    simp only [List.length_cons, List.length_nil] at he
    have hsh := inShift_lt hp hj hq
    have hjh : j * (p.h + 1) + p.h < p.ell * (p.h + 1) := by
      have : (j + 1) * (p.h + 1) ≤ p.ell * (p.h + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    interval_cases e
    · simp only [List.getElem_cons_zero, Gate.valid, decide_eq_true_eq, GP.eqWire, GP.eqG]
      constructor
      · simp only [GP.offS, GP.offX]; omega
      · unfold GP.Bb; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Gate.valid,
        decide_eq_true_eq, GP.sG]
      constructor <;> omega
  · rw [length_flatMap_range p.ell 2 _ (fun _ _ => by simp)]
    apply validFrom_list
    intro e he
    simp only [List.length_cons, List.length_nil] at he
    have hval : valWire p i q < p.sG i q (2 * p.ell) + 1 := by
      unfold valWire
      split
      · have := inA_lt hp hi (by assumption)
        simp only [GP.sG, GP.Bb]; omega
      · have hR := hp.hR
        have hr : q - p.k * p.N < p.k := by omega
        have : (q - p.k * p.N + 1) * (1 + 5 * p.N) ≤ p.k * (1 + 5 * p.N) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [GP.xG, GP.sG, GP.offS]; nlinarith
    interval_cases e <;> simp [Gate.valid, GP.sG] at hval ⊢ <;> first | omega | (constructor <;> omega)

theorem blockGates_valid (hp : Good p cg co) {i : ℕ} (hi : i < p.t) :
    ValidFrom p.m (p.Bb i) (blockGates p cg co i) := by
  unfold blockGates
  apply validFrom_append _ (by
    rw [List.length_append, List.length_append, List.length_append, copyGates_length p cg hp.hG,
      negGates_length, eqGates_length, xorGates_length,
      show p.Bb i + (p.d * p.G + p.h + p.ell * (p.h + 1) + p.k * (1 + 5 * p.N)) = p.Bb i + p.offS by
        simp only [GP.offS, GP.offX, GP.offEq, GP.offNeg] <;> omega]
    exact selGates_valid hp hi)
  apply validFrom_append _ (by
    rw [List.length_append, List.length_append, copyGates_length p cg hp.hG,
      negGates_length, eqGates_length,
      show p.Bb i + (p.d * p.G + p.h + p.ell * (p.h + 1)) = p.Bb i + p.offX by
        simp only [GP.offX, GP.offEq, GP.offNeg] <;> omega]
    exact xorGates_valid hp hi)
  apply validFrom_append _ (by
    rw [List.length_append, copyGates_length p cg hp.hG, negGates_length, ← Nat.add_assoc]
    exact eqGates_valid hp hi)
  apply validFrom_append (copyGates_valid hp hi)
  rw [copyGates_length p cg hp.hG]
  exact negGates_valid hp hi

theorem buildGates_valid (hp : Good p cg co) : ValidFrom p.m 0 (buildGates p cg co) := by
  unfold buildGates
  apply validFrom_append
  · apply validFrom_map_range
    intro b hb; simp [Gate.valid, hb]
  · rw [List.length_map, List.length_range, Nat.zero_add]
    apply validFrom_flatMap_range (B := p.BS) (fun i _ => blockGates_length p cg co hp.hG i)
    intro i hi
    exact blockGates_valid hp hi

theorem outWire_lt (hp : Good p cg co) {i q : ℕ} (hi : i < p.t) (hq : q < p.R) :
    p.outWire i q < (buildGates p cg co).length := by
  rw [buildGates_length p cg co hp.hG]
  have h1 : (q + 1) * (2 * p.ell + 5) ≤ p.R * (2 * p.ell + 5) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (i + 1) * p.BS ≤ p.t * p.BS := Nat.mul_le_mul_right _ (by omega)
  simp only [GP.outWire, GP.sG, GP.Bb, GP.BS] at h2 ⊢
  nlinarith

theorem buildCircuit_valid (hp : Good p cg co) : (buildCircuit p cg co).valid = true := by
  have hv := buildGates_valid hp
  simp only [Circuit.valid, buildCircuit, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨g, j⟩ hm
    rw [List.mk_mem_zipIdx_iff_getElem?] at hm
    obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hm
    have := hv j hj
    simp only [Nat.zero_add] at this
    rw [hgj] at this; exact this
  · intro o ho
    simp only [buildOutputs, List.mem_flatMap, List.mem_range, List.mem_map] at ho
    obtain ⟨i, hi, q, hq, rfl⟩ := ho
    exact decide_eq_true (outWire_lt hp hi hq)

theorem buildCircuit_outputs_length (p : GP) : (buildCircuit p cg co).outputs.length = p.Q := by
  simp only [buildCircuit, buildOutputs]
  rw [length_flatMap_range p.t p.R _ (fun _ _ => by simp)]; rfl

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

variable {p : GP} {cg : List Gate} {co : List ℕ}

def V (p : GP) (cg : List Gate) (co : List ℕ) (z : Bits) (e : ℕ) : Bool :=
  (vals z (buildGates p cg co)).getD e false

theorem V_eq (hp : Good p cg co) (z : Bits) {e : ℕ} {g : Gate}
    (h : (buildGates p cg co)[e]? = some g) :
    V p cg co z e = g.eval z (vals z (buildGates p cg co)) := by
  obtain ⟨he, hg⟩ := List.getElem?_eq_some_iff.1 h
  have hv := buildGates_valid hp
  have := vals_char z (buildGates p cg co)
    (fun j hj => refsLt_of_valid (by simpa using hv j hj)) e he
  rw [hg] at this; exact this

theorem V_input (hp : Good p cg co) (z : Bits) {e : ℕ} (he : e < p.m) :
    V p cg co z e = z.getD e false := by
  rw [V_eq hp z (gat_input p cg co e he)]; rfl

theorem V_block (hp : Good p cg co) (z : Bits) {i r : ℕ} {g : Gate} (hi : i < p.t)
    (hr : r < p.BS) (h : (blockGates p cg co i)[r]? = some g) :
    V p cg co z (p.Bb i + r) = g.eval z (vals z (buildGates p cg co)) := by
  apply V_eq hp z
  rw [gat_block p cg co hp.hG i r hi hr, h]

theorem offX_le_BS (p : GP) : p.offX + p.k * (1 + 5 * p.N) ≤ p.BS := by
  simp only [GP.BS, GP.offS]; omega

theorem V_copy (hp : Good p cg co) (z : Bits) {i a : ℕ} (hi : i < p.t) (ha : a < p.d)
    (u : Bits) (hu : ∀ j < p.c, u.getD j false = z.getD (p.inU i a + j) false) :
    ∀ g < cg.length, V p cg co z (p.Bb i + a * p.G + g) = (vals u cg).getD g false := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg
  have hgG : g < p.G := by rw [hp.hG]; exact hg
  have hr : a * p.G + g < p.BS := by
    have : (a + 1) * p.G ≤ p.d * p.G := Nat.mul_le_mul_right _ (by omega)
    have := offX_le_BS p
    simp only [GP.offX, GP.offEq, GP.offNeg] at this; nlinarith
  rw [Nat.add_assoc, V_block hp z hi hr (blk_copy p cg co hp.hG i a g ha hgG)]
  have hcv : ∀ j (hj : j < cg.length), refsLt j cg[j] := fun j hj => refsLt_of_valid (hp.hcg j hj)
  rw [vals_char u cg hcv g hg]
  have hv := hp.hcg g hg
  generalize cg[g] = gg at hv ⊢
  cases gg with
  | const b => rfl
  | input j =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [shiftGate, Gate.eval]; rw [hu j hv]
  | neg j =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [shiftGate, Gate.eval]
    have := ih j hv (by omega)
    unfold V at this; rw [← this, show j + (p.Bb i + a * p.G) = p.Bb i + a * p.G + j by ring]
  | conj j j' =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [shiftGate, Gate.eval]
    have h1 := ih j hv.1 (by omega)
    have h2 := ih j' hv.2 (by omega)
    unfold V at h1 h2
    rw [← h1, ← h2, show j + (p.Bb i + a * p.G) = p.Bb i + a * p.G + j by ring,
      show j' + (p.Bb i + a * p.G) = p.Bb i + a * p.G + j' by ring]
  | disj j j' =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [shiftGate, Gate.eval]
    have h1 := ih j hv.1 (by omega)
    have h2 := ih j' hv.2 (by omega)
    unfold V at h1 h2
    rw [← h1, ← h2, show j + (p.Bb i + a * p.G) = p.Bb i + a * p.G + j by ring,
      show j' + (p.Bb i + a * p.G) = p.Bb i + a * p.G + j' by ring]

theorem V_neg (hp : Good p cg co) (z : Bits) {i b : ℕ} (hi : i < p.t) (hb : b < p.h) :
    V p cg co z (p.wNeg i b) = !z.getD (p.inIdx i b) false := by
  have hr : p.offNeg + b < p.BS := by
    have := offX_le_BS p; simp only [GP.offX, GP.offEq] at this; omega
  unfold GP.wNeg
  rw [Nat.add_assoc, V_block hp z hi hr (blk_neg p cg co hp.hG i b hb)]
  simp only [Gate.eval]
  have := V_input hp z (inIdx_lt hp hi hb); unfold V at this; rw [this]

theorem V_eqG (hp : Good p cg co) (z : Bits) {i j : ℕ} (hi : i < p.t) (hj : j < p.ell) :
    ∀ b ≤ p.h, V p cg co z (p.eqG i j b) =
      decide (∀ b' < b, z.getD (p.inIdx i b') false = j.testBit b') := by
  have hjr : ∀ b ≤ p.h, p.offEq + j * (p.h + 1) + b < p.BS := by
    intro b hb
    have := offX_le_BS p
    have : (j + 1) * (p.h + 1) ≤ p.ell * (p.h + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [GP.offX] at *; nlinarith
  intro b
  induction b with
  | zero =>
    intro _
    rw [show p.eqG i j 0 = p.Bb i + (p.offEq + j * (p.h + 1)) by unfold GP.eqG; ring,
      V_block hp z hi (by have := hjr 0 (by omega); omega) (blk_eq0 p cg co hp.hG i j hj)]
    simp [Gate.eval]
  | succ b ih =>
    intro hb
    have hr := hjr (b + 1) hb
    rw [show p.eqG i j (b + 1) = p.Bb i + (p.offEq + j * (p.h + 1) + (b + 1)) by
        unfold GP.eqG; ring,
      V_block hp z hi hr (blk_eqS p cg co hp.hG i j b hj (by omega))]
    simp only [Gate.eval]
    have h1 := ih (by omega); unfold V at h1
    rw [h1]
    have hlit : (vals z (buildGates p cg co)).getD
        (if j.testBit b then p.inIdx i b else p.wNeg i b) false =
        (z.getD (p.inIdx i b) false == j.testBit b) := by
      split
      · next ht =>
        have := V_input hp z (inIdx_lt hp hi (by omega : b < p.h)); unfold V at this
        rw [this, ht]; cases z.getD (p.inIdx i b) false <;> rfl
      · next ht =>
        have := V_neg hp z hi (by omega : b < p.h); unfold V at this
        rw [this]; simp only [Bool.not_eq_true] at ht; rw [ht]
        cases z.getD (p.inIdx i b) false <;> rfl
    rw [hlit]
    by_cases hall : ∀ b' < b, z.getD (p.inIdx i b') false = j.testBit b'
    · have e1 : (∀ b' < b + 1, z.getD (p.inIdx i b') false = j.testBit b') ↔
          z.getD (p.inIdx i b) false = j.testBit b := by
        constructor
        · intro h; exact h b (by omega)
        · intro h b' hb'
          rcases Nat.lt_or_ge b' b with h' | h'
          · exact hall b' h'
          · have : b' = b := by omega
            subst this; exact h
      rw [decide_eq_true hall, Bool.true_and, show decide (∀ b' < b + 1, z.getD (p.inIdx i b') false = j.testBit b') = decide (z.getD (p.inIdx i b) false = j.testBit b) from by simp only [e1]]; cases z.getD (p.inIdx i b) false <;> cases j.testBit b <;> rfl
    · have : ¬ ∀ b' < b + 1, z.getD (p.inIdx i b') false = j.testBit b' :=
        fun h => hall (fun b' hb' => h b' (by omega))
      rw [decide_eq_false hall, decide_eq_false this, Bool.false_and]

def xacc (p : GP) (cg : List Gate) (co : List ℕ) (z : Bits) (i r : ℕ) : ℕ → Bool
  | 0 => false
  | col + 1 => Bool.xor (xacc p cg co z i r col)
      (z.getD (p.inA i (r * p.N + col)) false && V p cg co z (sWire p co i col))

theorem V_xG (hp : Good p cg co) (z : Bits) {i r : ℕ} (hi : i < p.t) (hr : r < p.k) :
    ∀ col ≤ p.N, V p cg co z (p.xG i r (5 * col)) = xacc p cg co z i r col := by
  have hrb : ∀ e < 1 + 5 * p.N, p.offX + (r * (1 + 5 * p.N) + e) < p.BS := by
    intro e he
    have := offX_le_BS p
    have : (r + 1) * (1 + 5 * p.N) ≤ p.k * (1 + 5 * p.N) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hpos : ∀ e, p.xG i r e = p.Bb i + (p.offX + (r * (1 + 5 * p.N) + e)) := by
    intro e; unfold GP.xG; ring
  have hcol : ∀ col < p.N, ∀ s < 5, ∀ g,
      [Gate.conj (p.inA i (r * p.N + col)) (sWire p co i col),
       .disj (p.xG i r (5 * col)) (p.xG i r (5 * col + 1)),
       .conj (p.xG i r (5 * col)) (p.xG i r (5 * col + 1)),
       .neg (p.xG i r (5 * col + 3)),
       .conj (p.xG i r (5 * col + 2)) (p.xG i r (5 * col + 4))][s]? = some g →
      V p cg co z (p.xG i r (5 * col + s + 1)) = g.eval z (vals z (buildGates p cg co)) := by
    intro col hc s hs g hg
    rw [hpos]
    apply V_block hp z hi (hrb _ (by omega))
    rw [blk_xrow p cg co hp.hG i r _ hr (by omega), xorRow_col p co i r col s hc hs, hg]
  intro col
  induction col with
  | zero =>
    intro _
    rw [hpos, Nat.mul_zero]
    rw [V_block hp z hi (hrb 0 (by omega)) (by
      rw [blk_xrow p cg co hp.hG i r 0 hr (by omega), xorRow_zero])]
    rfl
  | succ col ih =>
    intro hc
    have h5 := hcol col (by omega) 4 (by omega) _ rfl
    have h1 := hcol col (by omega) 1 (by omega) _ rfl
    have h2 := hcol col (by omega) 2 (by omega) _ rfl
    have h3 := hcol col (by omega) 3 (by omega) _ rfl
    have h0 := hcol col (by omega) 0 (by omega) _ rfl
    simp only [Gate.eval] at h0 h1 h2 h3 h5
    have hA := V_input hp z (e := p.inA i (r * p.N + col)) (inA_lt hp hi (by
      have : (r + 1) * p.N ≤ p.k * p.N := Nat.mul_le_mul_right _ (by omega)
      nlinarith))
    unfold V at h0 h1 h2 h3 h5 hA ih ⊢
    rw [show 5 * (col + 1) = 5 * col + 4 + 1 by ring, h5,
      show 5 * col + 2 = 5 * col + 1 + 1 by ring, h1,
      show 5 * col + 4 = 5 * col + 3 + 1 by ring, h3,
      show 5 * col + 3 = 5 * col + 2 + 1 by ring, h2,
      show 5 * col + 1 = 5 * col + 0 + 1 by ring, h0, hA, ih (by omega)]
    simp only [xacc, V]
    cases xacc p cg co z i r col <;>
      cases (z.getD (p.inA i (r * p.N + col)) false &&
        (vals z (buildGates p cg co)).getD (sWire p co i col) false) <;> rfl

def sacc (p : GP) (cg : List Gate) (co : List ℕ) (z : Bits) (i q : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => sacc p cg co z i q j || (V p cg co z (p.eqWire i j) && z.getD (p.inShift j q) false)

theorem V_sG (hp : Good p cg co) (z : Bits) {i q : ℕ} (hi : i < p.t) (hq : q < p.R) :
    (∀ j ≤ p.ell, V p cg co z (p.sG i q (2 * j)) = sacc p cg co z i q j) ∧
    V p cg co z (p.outWire i q) =
      Bool.xor (V p cg co z (valWire p i q)) (sacc p cg co z i q p.ell) := by
  have hrb : ∀ e < 2 * p.ell + 5, p.offS + (q * (2 * p.ell + 5) + e) < p.BS := by
    intro e he
    have : (q + 1) * (2 * p.ell + 5) ≤ p.R * (2 * p.ell + 5) := Nat.mul_le_mul_right _ (by omega)
    simp only [GP.BS]; nlinarith
  have hpos : ∀ e, p.sG i q e = p.Bb i + (p.offS + (q * (2 * p.ell + 5) + e)) := by
    intro e; unfold GP.sG; ring
  have hstep : ∀ e < 2 * p.ell + 5, ∀ g, (selRow p i q)[e]? = some g →
      V p cg co z (p.sG i q e) = g.eval z (vals z (buildGates p cg co)) := by
    intro e he g hg
    rw [hpos]
    apply V_block hp z hi (hrb e he)
    rw [blk_srow p cg co hp.hG i q e hq he, hg]
  have hacc : ∀ j ≤ p.ell, V p cg co z (p.sG i q (2 * j)) = sacc p cg co z i q j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.mul_zero, hstep 0 (by omega) _ (selRow_zero p i q)]; rfl
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
        hstep _ (by omega) _ (by rw [selRow_j p i q j 1 (by omega) (by omega)]; rfl)]
      simp only [Gate.eval]
      have h0 := hstep (2 * j + 0 + 1) (by omega) _ (selRow_j p i q j 0 (by omega) (by omega))
      simp only [List.getElem?_cons_zero, Gate.eval] at h0
      have hsh := V_input hp z (inShift_lt hp (j := j) (by omega) hq)
      unfold V at h0 ih hsh
      rw [ih (by omega), show 2 * j + 1 = 2 * j + 0 + 1 by ring, h0, hsh]
      rfl
  refine ⟨hacc, ?_⟩
  have g4 := hstep (2 * p.ell + 3 + 1) (by omega) _ (selRow_tail p i q 3 (by omega))
  have g1 := hstep (2 * p.ell + 0 + 1) (by omega) _ (selRow_tail p i q 0 (by omega))
  have g2 := hstep (2 * p.ell + 1 + 1) (by omega) _ (selRow_tail p i q 1 (by omega))
  have g3 := hstep (2 * p.ell + 2 + 1) (by omega) _ (selRow_tail p i q 2 (by omega))
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Gate.eval] at g1 g2 g3 g4
  have ha := hacc p.ell le_rfl
  unfold V at g1 g2 g3 g4 ha ⊢
  unfold GP.outWire
  rw [show 2 * p.ell + 4 = 2 * p.ell + 3 + 1 by ring, g4,
    show 2 * p.ell + 3 = 2 * p.ell + 2 + 1 by ring, g3,
    show 2 * p.ell + 2 = 2 * p.ell + 1 + 1 by ring, g2,
    show 2 * p.ell + 1 = 2 * p.ell + 0 + 1 by ring, g1, ha]
  cases (vals z (buildGates p cg co)).getD (valWire p i q) false <;>
    cases sacc p cg co z i q p.ell <;> rfl

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

variable {p : GP} {cg : List Gate} {co : List ℕ}

theorem flatMap_range_congr {β : Type} (T : ℕ) (f g : ℕ → List β)
    (h : ∀ i < T, f i = g i) : (List.range T).flatMap f = (List.range T).flatMap g := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton, ih (fun i hi => h i (by omega)), h T (by omega)]

theorem flatMap_getD_eq (T B : ℕ) (y : Bits) (hy : y.length = T * B) :
    (List.range T).flatMap (fun i => (List.range B).map (fun q => y.getD (i * B + q) false)) =
      y := by
  apply List.ext_getElem?
  intro e
  rcases Nat.lt_or_ge e (T * B) with he | he
  · have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · rw [h] at he; simp at he
      · exact h
    have hi : e / B < T := by rw [Nat.div_lt_iff_lt_mul hB]; exact he
    have hr : e % B < B := Nat.mod_lt _ hB
    have he' : e = e / B * B + e % B := by rw [Nat.mul_comm]; exact (Nat.div_add_mod e B).symm
    rw [he', getElem?_flatMap_range T B _ (fun _ _ => by simp) _ _ hi hr]
    simp only [List.getElem?_map, List.getElem?_range hr, Option.map_some]
    rw [← he', List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
  · have hl := length_flatMap_range T B
      (fun i => (List.range B).map (fun q => y.getD (i * B + q) false)) (fun _ _ => by simp)
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem testBit_inj {h j j' : ℕ} (hj : j < 2 ^ h) (hj' : j' < 2 ^ h)
    (hb : ∀ b < h, j.testBit b = j'.testBit b) : j = j' := by
  apply Nat.eq_of_testBit_eq
  intro b
  rcases Nat.lt_or_ge b h with h1 | h1
  · exact hb b h1
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) h1)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj' (Nat.pow_le_pow_right (by norm_num) h1))]

def blkIn (p : GP) (J : ℕ → ℕ) (U : ℕ → ℕ → Bits) (rho : ℕ → Bits) (i : ℕ) : Bits :=
  (List.range p.h).map (fun b => (J i).testBit b) ++ (List.range p.d).flatMap (U i) ++
    (List.range (p.k * p.N)).map (fun q => (rho i).getD q false)

def zIn (p : GP) (w : Bits) (J : ℕ → ℕ) (U : ℕ → ℕ → Bits) (rho : ℕ → Bits) : Bits :=
  (List.range (p.ell * p.R)).map (fun e => w.getD e false) ++
    (List.range p.t).flatMap (blkIn p J U rho) ++ List.replicate (p.m - p.U) false

theorem getD_eq_of_getElem? {l l' : Bits} {e e' : ℕ} (h : l[e]? = l'[e']?) :
    l.getD e false = l'.getD e' false := by
  simp only [List.getD_eq_getElem?_getD, h]

section
variable (w : Bits) (J : ℕ → ℕ) (U : ℕ → ℕ → Bits) (rho : ℕ → Bits)
  (hU : ∀ i < p.t, ∀ a < p.d, (U i a).length = p.c)

include hU in
theorem blkIn_length {i : ℕ} (hi : i < p.t) : (blkIn p J U rho i).length = p.W := by
  unfold blkIn GP.W
  simp only [List.length_append, List.length_map, List.length_range]
  rw [length_flatMap_range p.d p.c _ (fun a ha => hU i hi a ha)]

include hU in
theorem zIn_length (hp : Good p cg co) : (zIn p w J U rho).length = p.m := by
  unfold zIn
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]
  rw [length_flatMap_range p.t p.W _ (fun i hi => blkIn_length J U rho hU hi)]
  have h1 := hp.U_le_m
  have h2 : p.U = p.ell * p.R + p.t * p.W := rfl
  omega

theorem zIn_shift {j q : ℕ} (hj : j < p.ell) (hq : q < p.R) :
    (zIn p w J U rho).getD (p.inShift j q) false = w.getD (j * p.R + q) false := by
  have hlt : j * p.R + q < p.ell * p.R := by
    have : (j + 1) * p.R ≤ p.ell * p.R := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  unfold zIn GP.inShift
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hlt)]
  simp [hlt]

include hU in
theorem zIn_blk {i o : ℕ} (hi : i < p.t) (ho : o < p.W) :
    (zIn p w J U rho).getD (p.inBlk i + o) false = (blkIn p J U rho i).getD o false := by
  apply getD_eq_of_getElem?
  unfold zIn GP.inBlk
  have hlen := length_flatMap_range p.t p.W _ (fun i hi => blkIn_length J U rho hU hi)
  have hlt : i * p.W + o < p.t * p.W := by
    have : (i + 1) * p.W ≤ p.t * p.W := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rw [List.getElem?_append_left (by
      simp only [List.length_append, List.length_map, List.length_range, hlen]; omega),
    List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega),
    List.length_map, List.length_range,
    show p.ell * p.R + i * p.W + o - p.ell * p.R = i * p.W + o by omega,
    getElem?_flatMap_range p.t p.W _ (fun i hi => blkIn_length J U rho hU hi) i o hi ho]

include hU in
theorem zIn_idx {i b : ℕ} (hi : i < p.t) (hb : b < p.h) :
    (zIn p w J U rho).getD (p.inIdx i b) false = (J i).testBit b := by
  unfold GP.inIdx
  rw [zIn_blk w J U rho hU hi (by unfold GP.W; omega)]
  unfold blkIn
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hb)]
  simp [hb]

include hU in
theorem zIn_u {i a jj : ℕ} (hi : i < p.t) (ha : a < p.d) (hjj : jj < p.c) :
    (zIn p w J U rho).getD (p.inU i a + jj) false = (U i a).getD jj false := by
  have hac : a * p.c + jj < p.d * p.c := by
    have : (a + 1) * p.c ≤ p.d * p.c := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  unfold GP.inU
  rw [show p.inBlk i + p.h + a * p.c + jj = p.inBlk i + (p.h + (a * p.c + jj)) by ring,
    zIn_blk w J U rho hU hi (by unfold GP.W; omega)]
  apply getD_eq_of_getElem?
  unfold blkIn
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
    List.length_range, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_flatMap_range p.d p.c _ (fun a ha => hU i hi a ha)]; exact hac),
    getElem?_flatMap_range p.d p.c _ (fun a ha => hU i hi a ha) a jj ha hjj]

include hU in
theorem zIn_A {i q : ℕ} (hi : i < p.t) (hq : q < p.k * p.N) :
    (zIn p w J U rho).getD (p.inA i q) false = (rho i).getD q false := by
  unfold GP.inA
  rw [show p.inBlk i + p.h + p.d * p.c + q = p.inBlk i + (p.h + p.d * p.c + q) by ring,
    zIn_blk w J U rho hU hi (by unfold GP.W; omega)]
  unfold blkIn
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by
      simp only [List.length_append, List.length_map, List.length_range]
      rw [length_flatMap_range p.d p.c _ (fun a ha => hU i hi a ha)]; omega)]
  simp only [List.length_append, List.length_map, List.length_range]
  rw [length_flatMap_range p.d p.c _ (fun a ha => hU i hi a ha),
    show p.h + p.d * p.c + q - (p.h + p.d * p.c) = q by omega]
  simp [hq]
end

theorem slice_getD (b : Bits) (st cnt j : ℕ) (hj : j < cnt) :
    (slice b st cnt).getD j false = b.getD (st + j) false := by
  simp [slice, List.getD_eq_getElem?_getD, hj]

theorem preimage (hp : Good p cg co) (r w : Bits) (J : ℕ → ℕ) (s rho : ℕ → Bits)
    (U : ℕ → ℕ → Bits) (hU : ∀ i < p.t, ∀ a < p.d, (U i a).length = p.c)
    (hJ : ∀ i < p.t, J i < p.ell)
    (hrho : ∀ i < p.t, ∀ q < p.R,
      (rho i).getD q false = Bool.xor (r.getD (i * p.R + q) false) (w.getD (J i * p.R + q) false))
    (hdot : ∀ i < p.t, ∀ row < p.k,
      (List.range p.N).foldl (fun v j => Bool.xor v ((rho i).getD (row * p.N + j) false &&
        (s i).getD j false)) false = (rho i).getD (p.k * p.N + row) false)
    (hcov : ∀ i < p.t, ∀ a < p.d,
      co.map (fun g => (vals (U i a) cg).getD g false) = slice (s i) (a * p.n) p.n)
    (hell : p.ell ≤ 2 ^ p.h) :
    (buildCircuit p cg co).eval (zIn p w J U rho) =
      (List.range p.t).flatMap (fun i => (List.range p.R).map (fun q => r.getD (i * p.R + q) false)) := by
  set z := zIn p w J U rho with hz
  rw [circuit_eval_eq]
  simp only [buildCircuit, buildOutputs, List.map_flatMap, List.map_map]
  apply flatMap_range_congr p.t
  intro i hi
  apply List.map_congr_left
  intro q hq
  rw [List.mem_range] at hq
  simp only [Function.comp]
  have hsem := (V_sG hp z hi hq)
  change V p cg co z (p.outWire i q) = _
  rw [hsem.2]

  have hsel : ∀ j' ≤ p.ell, sacc p cg co z i q j' =
      (decide (J i < j') && w.getD (J i * p.R + q) false) := by
    intro j'
    induction j' with
    | zero => intro _; simp [sacc]
    | succ j' ih =>
      intro hj'
      simp only [sacc]
      rw [ih (by omega)]
      have heq : V p cg co z (p.eqWire i j') = decide (J i = j') := by
        unfold GP.eqWire
        rw [V_eqG hp z hi (by omega) p.h le_rfl]
        rw [decide_eq_decide]
        constructor
        · intro hb
          apply testBit_inj (h := p.h) (lt_of_lt_of_le (hJ i hi) hell) (by omega)
          intro b hb'
          rw [← hb b hb', zIn_idx w J U rho hU hi hb']
        · intro he b hb
          rw [zIn_idx w J U rho hU hi hb, he]
      rw [heq, zIn_shift w J U rho (by omega) hq]
      by_cases h1 : J i < j'
      · simp [h1, show J i < j' + 1 by omega, show J i ≠ j' by omega]
      · by_cases h2 : J i = j'
        · subst h2; simp
        · simp [h1, h2, show ¬ J i < j' + 1 by omega]
  rw [hsel p.ell le_rfl, decide_eq_true (hJ i hi), Bool.true_and]

  have hval : V p cg co z (valWire p i q) = (rho i).getD q false := by
    unfold valWire
    split
    · next hq' =>
      rw [V_input hp z (inA_lt hp hi hq'), zIn_A w J U rho hU hi hq']
    · next hq' =>
      have hrow : q - p.k * p.N < p.k := by have := hp.hR; omega
      rw [V_xG hp z hi hrow p.N le_rfl]
      have hx : ∀ col ≤ p.N, xacc p cg co z i (q - p.k * p.N) col =
          (List.range col).foldl (fun v j => Bool.xor v
            ((rho i).getD ((q - p.k * p.N) * p.N + j) false && (s i).getD j false)) false := by
        intro col
        induction col with
        | zero => intro _; rfl
        | succ col ih =>
          intro hc
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
          simp only [xacc]
          have hA : (q - p.k * p.N) * p.N + col < p.k * p.N := by
            have : (q - p.k * p.N + 1) * p.N ≤ p.k * p.N := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          rw [zIn_A w J U rho hU hi hA]
          congr 2

          have hn : 0 < p.n := by
            rcases Nat.eq_zero_or_pos p.n with h | h
            · have := hp.hN; rw [h] at this; omega
            · exact h
          have ha : col / p.n < p.d := by
            rw [Nat.div_lt_iff_lt_mul hn]; have := hp.hN; rw [this] at hc; omega
          have hm : col % p.n < co.length := by rw [hp.hco]; exact Nat.mod_lt _ hn
          have hg : co[col % p.n] < cg.length := hp.hcoG _ (List.getElem_mem hm)
          unfold sWire
          rw [List.getD_eq_getElem _ _ hm,
            V_copy hp z hi ha (U i (col / p.n)) (fun j hj => by
              rw [zIn_u w J U rho hU hi ha hj])
              _ hg]
          have hc2 := congrArg (fun l => l.getD (col % p.n) false) (hcov i hi (col / p.n) ha)
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm,
            Option.map_some, Option.getD_some, slice_getD _ _ _ _ (Nat.mod_lt _ hn),
            Nat.div_add_mod' col p.n] at hc2
          rw [hc2]
      rw [hx p.N le_rfl]
      have := hdot i hi (q - p.k * p.N) hrow
      rw [this, show p.k * p.N + (q - p.k * p.N) = q by omega]
  rw [hval, hrho i hi q hq]
  cases r.getD (i * p.R + q) false <;> cases w.getD (J i * p.R + q) false <;> rfl

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

theorem dc_le (τ d : ℕ) (hτ : 0 < τ) : d * ceilLog2 τ ≤ floorLog2 (τ ^ d) + d := by
  unfold ceilLog2 floorLog2
  rcases Nat.lt_or_ge 1 τ with h1 | h1
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have hpos := Nat.clog_pos (b := 2) (by norm_num) h1
    have hp : 2 ^ (d * (Nat.clog 2 τ - 1)) ≤ τ ^ d := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hlt.le d
    have hl := Nat.le_log_of_pow_le (by norm_num) hp
    have e : d * Nat.clog 2 τ = d * (Nat.clog 2 τ - 1) + d := by
      rw [Nat.mul_sub, Nat.mul_one]
      have : d ≤ d * Nat.clog 2 τ := Nat.le_mul_of_pos_right d hpos
      omega
    omega
  · have : τ = 1 := by omega
    subst this; simp [Nat.clog_one_right]

theorem ell_bound (n L : ℕ) (hn : 2 ≤ n) (hL : L < 12 * n * n) :
    (2 * (12 * n) - 1 + L) * (12 * n * n + 1) + 1 ≤ 2 ^ (12 * n - 2) := by
  have hk : 2 * (12 * n) - 1 + L ≤ 24 * n * n := by
    have : 24 * n ≤ 12 * n * n := by nlinarith
    have : 24 * n * n = 2 * (12 * n * n) := by ring
    omega
  have h1 : (2 * (12 * n) - 1 + L) * (12 * n * n + 1) ≤ 24 * n * n * (13 * n * n) := by
    have : 12 * n * n + 1 ≤ 13 * n * n := by nlinarith
    exact Nat.mul_le_mul hk this
  have h4 : n ^ 4 < 2 ^ (4 * n) := by
    rw [pow_mul']
    exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by norm_num)
  have h5 : 2 ^ 9 * 2 ^ (4 * n) ≤ 2 ^ (12 * n - 2) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 24 * n * n * (13 * n * n) = 312 * n ^ 4 := by ring
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

theorem param_ok (I : SSLBInstance) (hτ0 : 0 < I.threshold) (hτ : 4 * I.threshold ≤ 2 ^ I.n) :
    (gpOf I).U + 1 ≤ (gpOf I).Q := by
  have hn2 : 2 ≤ I.n := by
    by_contra h
    push Not at h
    interval_cases hn : I.n <;> simp at hτ <;> omega
  have hτlt : I.threshold < 2 ^ I.n := by omega
  have hLlt : floorLog2 (I.threshold ^ (12 * I.n)) < 12 * I.n * I.n := by
    unfold floorLog2
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [show 2 ^ (12 * I.n * I.n) = (2 ^ I.n) ^ (12 * I.n) by rw [← pow_mul]; ring_nf]
    exact Nat.pow_lt_pow_left hτlt (by omega)
  have hdc := dc_le I.threshold (12 * I.n) hτ0
  simp only [gpOf, parameters, GP.U, GP.Q, GP.W]
  generalize floorLog2 (I.threshold ^ (12 * I.n)) = L at hLlt hdc ⊢
  generalize ceilLog2 I.threshold = c at hdc ⊢
  have hh : ceilLog2 ((2 * (12 * I.n) - 1 + L) * (12 * I.n * I.n + 1) + 1) ≤ 12 * I.n - 2 :=
    Nat.clog_le_of_le_pow (ell_bound I.n L hn2 hLlt)
  generalize ceilLog2 ((2 * (12 * I.n) - 1 + L) * (12 * I.n * I.n + 1) + 1) = h at hh ⊢
  generalize hk : 2 * (12 * I.n) - 1 + L = k
  have hkey : h + 12 * I.n * c + 1 ≤ k := by omega
  generalize 12 * I.n * I.n = N
  generalize 12 * I.n * c = dc at hkey ⊢
  generalize hR : k * (N + 1) = R
  have hRW : h + dc + k * N + 1 ≤ R := by rw [← hR]; ring_nf; omega
  have := Nat.mul_le_mul_left ((R + 1) * R + 2) hRW
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem good_of (I : SSLBInstance) (hv : I.valid = true) (hU : (gpOf I).U + 1 ≤ (gpOf I).Q) :
    Good (gpOf I) I.cover.gates I.cover.outputs := by
  simp only [SSLBInstance.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨_, _, _, hci, hco⟩, _⟩, hcv⟩ := hv
  simp only [Circuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcv
  obtain ⟨hz, ho⟩ := hcv
  refine ⟨rfl, ?_, hU, hco, ho, rfl, ?_⟩
  · simp only [gpOf, parameters]; ring
  · intro j hj
    have hm : (I.cover.gates[j], j) ∈ I.cover.gates.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?]; simp
    have := hz _ hm
    simp only [gpOf]; rw [← hci]; exact this

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

theorem bitsNat_bits (n : ℕ) : bitsNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsNat]
  | bit b m h ih =>
    rw [Nat.bits_append_bit _ _ h, bitsNat, ih]
    cases b <;> simp [Nat.bit] <;> omega

theorem readUnary_rep (n : ℕ) (rest : Bits) :
    readUnary (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]

theorem readFrame_frame (b rest : Bits) : readFrame (frame b ++ rest) = some (b, rest) := by
  unfold readFrame frame
  rw [List.append_assoc, List.append_assoc, List.singleton_append, readUnary_rep]
  simp

theorem readNat_natCode (n : ℕ) (rest : Bits) : readNat (natCode n ++ rest) = some (n, rest) := by
  unfold readNat natCode
  rw [readFrame_frame]
  simp [bitsNat_bits]

theorem readGate_code (g : Gate) (rest : Bits) : readGate (g.code ++ rest) = some (g, rest) := by
  cases g with
  | const b =>
    simp only [Gate.code, List.append_assoc, List.singleton_append, readGate, readNat_natCode]
    rfl
  | input i => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]
  | neg i => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]
  | conj i j => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]
  | disj i j => simp [Gate.code, readGate, List.append_assoc, readNat_natCode]

theorem readGates_code (gs : List Gate) (rest : Bits) :
    readGates gs.length ((gs.map Gate.code).flatten ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [readGates, List.append_assoc, readGate_code, ih]

theorem readNats_code (os : List ℕ) (rest : Bits) :
    readNats os.length ((os.map natCode).flatten ++ rest) = some (os, rest) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [readNats, List.append_assoc, readNat_natCode, ih]

theorem readCircuit_code (C : Circuit) (hC : C.valid = true) (rest : Bits) :
    readCircuit (C.code ++ rest) = some (C, rest) := by
  obtain ⟨inp, gs, os⟩ := C
  unfold readCircuit Circuit.code
  simp only [List.append_assoc]
  rw [readFrame_frame]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have h1 : (List.replicate inp false).any id = false := by simp
  simp only [h1, Bool.false_eq_true, ↓reduceIte, readNat_natCode, Option.bind_some,
    readGates_code, readNats_code, List.length_replicate]
  simp [hC]

theorem decodeSSLB_code (I : SSLBInstance) (h : I.valid = true) :
    decodeSSLB I.code = some I := by
  obtain ⟨n, w, τ, P, C⟩ := I
  have hv := h
  simp only [SSLBInstance.valid, Bool.and_eq_true] at hv
  obtain ⟨⟨_, hP⟩, hCv⟩ := hv
  unfold decodeSSLB SSLBInstance.code
  simp only [List.append_assoc]
  rw [readNat_natCode]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readNat_natCode]; simp only [Option.bind_some]
  rw [readNat_natCode]; simp only [Option.bind_some]
  rw [readCircuit_code _ hP]; simp only [Option.bind_some]
  rw [← List.append_nil C.code, readCircuit_code _ hCv]
  simp [h]

theorem decodeCircuit_code (C : Circuit) (hC : C.valid = true) :
    decodeCircuit C.code = some C := by
  unfold decodeCircuit
  rw [← List.append_nil C.code, readCircuit_code C hC]
  simp

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

theorem decodeSSLB_valid' {x : Bits} {I : SSLBInstance} (h : decodeSSLB x = some I) :
    I.valid = true := by
  unfold decodeSSLB at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
  split_ifs at h with hc
  · simp only [pure, Option.some.injEq] at h
    subst h
    exact hc.2

theorem wordBits_bitsWord (n : ℕ) (l : Bits) (hl : l.length = n) : wordBits (bitsWord n l) = l := by
  apply List.ext_getElem
  · simp [wordBits, hl]
  · intro e h1 h2
    simp only [wordBits, bitsWord, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h2]

theorem wordBits_length {n : ℕ} (u : Word n) : (wordBits u).length = n := by simp [wordBits]

noncomputable def pickU (I : SSLBInstance) (obj : Bits) : Bits :=
  if h : ∃ u : Word I.cover.inputs, I.cover.eval (wordBits u) = obj then
    wordBits (Classical.choose h) else List.replicate I.cover.inputs false

theorem pickU_length (I : SSLBInstance) (obj : Bits) : (pickU I obj).length = I.cover.inputs := by
  unfold pickU; split
  · exact wordBits_length _
  · simp

theorem pickU_spec (I : SSLBInstance) (obj : Bits) (h : obj ∈ I.cover.image) :
    I.cover.eval (pickU I obj) = obj := by
  have h' : ∃ u : Word I.cover.inputs, I.cover.eval (wordBits u) = obj := h
  unfold pickU
  rw [dif_pos h']
  exact Classical.choose_spec h'

theorem trivial_valid : trivialCircuit.valid = true := by decide

theorem fCirc_spec (x : Bits) : (fCirc x).valid = true ∧
    (fCirc x).outputs.length = (fCirc x).inputs + 1 := by
  unfold fCirc
  split
  · next I hI =>
    unfold circOf
    split
    · next hU =>
      have hp := good_of I (decodeSSLB_valid' hI) hU
      refine ⟨buildCircuit_valid hp, ?_⟩
      rw [buildCircuit_outputs_length]
      show (gpOf I).Q = (gpOf I).Q - 1 + 1
      omega
    · exact ⟨trivial_valid, rfl⟩
  · exact ⟨trivial_valid, rfl⟩

theorem decode_f35 (x : Bits) : decodeCircuit (f35 x) = some (fCirc x) :=
  decodeCircuit_code _ (fCirc_spec x).1

theorem g35_length (x y : Bits) : (g35 x y).length = protocolBound x.length := by
  unfold g35
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

theorem g35_getD (x y : Bits) {e : ℕ} (he : e < y.length) (hP : y.length ≤ protocolBound x.length) :
    (g35 x y).getD e false = y.getD e false := by
  unfold g35
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]

theorem rho_spec (R : ℕ) (r wb : Bits) (J : ℕ → ℕ) (i q : ℕ) (hq : q < R) :
    ((List.range R).map (fun q =>
      Bool.xor (r.getD (i * R + q) false) (wb.getD (J i * R + q) false))).getD q false =
      Bool.xor (r.getD (i * R + q) false) (wb.getD (J i * R + q) false) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
    Option.map_some, Option.getD_some]

theorem accept_imp (x y wb : Bits) (hno : x ∈ SSLB.no) (hy : y.length = (fCirc x).outputs.length)
    (hacc : protocolAccept x (g35 x y) wb = true) : y ∈ (fCirc x).image := by
  obtain ⟨I, hdec, hτ0, _, hcovI⟩ := hno
  have hv := decodeSSLB_valid' hdec
  have hv' := hv
  simp only [SSLBInstance.valid, Bool.and_eq_true, decide_eq_true_eq] at hv'
  obtain ⟨⟨⟨_, _, _, hci, hco⟩, _⟩, _⟩ := hv'
  unfold protocolAccept at hacc
  rw [hdec] at hacc
  simp only at hacc
  split_ifs at hacc with h1 h2 h3
  set r := g35 x y with hr
  clear_value r
  set a := parameters I with ha
  set p := gpOf I with hpdef
  have hU := param_ok I hτ0 h2
  have hp : Good p I.cover.gates I.cover.outputs := good_of I hv hU
  have hC : fCirc x = buildCircuit p I.cover.gates I.cover.outputs := by
    unfold fCirc circOf; simp only [hdec, if_pos hU]; rfl
  rw [hC, buildCircuit_outputs_length] at hy
  rw [hC]

  let start : ℕ → ℕ := fun i => a.ell * a.R + i * a.blockResponse I.witness
  let J : ℕ → ℕ := fun i => bitsNat (slice wb (start i) a.h)
  let s : ℕ → Bits := fun i => slice wb (start i + a.h) a.N
  let rho : ℕ → Bits := fun i => (List.range a.R).map (fun q =>
    Bool.xor (r.getD (i * a.R + q) false) (wb.getD (J i * a.R + q) false))
  let U : ℕ → ℕ → Bits := fun i a' => pickU I (slice (s i) (a' * I.n) I.n)
  have hchk : ∀ i < p.t, checkResponseBlock I a r wb i = true := by
    intro i hi
    rw [List.all_eq_true] at hacc
    exact hacc i (List.mem_range.2 hi)
  have hcheck : ∀ i < p.t, J i < p.ell ∧
      (∀ row < p.k, dotRow a (rho i) (s i) row = (rho i).getD (p.k * p.N + row) false) ∧
      (∀ u < p.d, (I.membership.eval (slice (s i) (u * I.n) I.n ++
        slice wb (start i + a.h + a.N + u * I.witness) I.witness)).getD 0 false = true) := by
    intro i hi
    have hc := hchk i hi
    simp only [checkResponseBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  have hQP : p.Q ≤ protocolBound x.length := by
    have := h3.1; rw [h1.1] at this; exact this
  have hpre := preimage hp r wb J s rho U
    (fun i hi a' ha' => by rw [pickU_length, hci]; rfl)
    (fun i hi => (hcheck i hi).1)
    (fun i hi q hq => rho_spec a.R r wb J i q hq)
    (fun i hi row hrow => (hcheck i hi).2.1 row hrow)
    (fun i hi a' ha' => by
      have hobj : slice (s i) (a' * I.n) I.n ∈ I.cover.image := by
        have hlen : (slice (s i) (a' * I.n) I.n).length = I.n := by simp [slice]
        rw [← wordBits_bitsWord I.n _ hlen]
        apply hcovI
        simp only [SSLBInstance.elements, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨bitsWord I.witness (slice wb (start i + a.h + a.N + a' * I.witness) I.witness), ?_⟩
        rw [wordBits_bitsWord I.n _ hlen, wordBits_bitsWord _ _ (by simp [slice])]
        exact (hcheck i hi).2.2 a' ha'
      have := pickU_spec I _ hobj
      show _ = slice (s i) (a' * I.n) I.n
      rw [← this]; rfl)
    (Nat.le_pow_clog (by norm_num) _)
  have hzl := zIn_length wb J U rho (fun i hi a' ha' => by rw [pickU_length, hci]; rfl) hp
  refine ⟨bitsWord p.m (zIn p wb J U rho), ?_⟩
  show (buildCircuit p I.cover.gates I.cover.outputs).eval (wordBits (bitsWord p.m _)) = y
  rw [wordBits_bitsWord _ _ hzl, hpre]
  have hQ : p.Q = p.t * p.R := rfl
  rw [hQ] at hy hQP
  clear_value p a
  rw [← flatMap_getD_eq p.t p.R y hy]
  apply flatMap_range_congr
  intro i hi
  apply List.map_congr_left
  intro q hq
  rw [List.mem_range] at hq
  have hlt : i * p.R + q < p.t * p.R := by
    have : (i + 1) * p.R ≤ p.t * p.R := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rw [hr]
  exact g35_getD x y (by omega) (by omega)

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

section build
variable {γ : Type} {e : γ ↪ List Bool} {P : γ → GP} {cg : γ → List Gate} {co : γ → List ℕ}

theorem buildGates_ptime (hP : ComputableTidilyInPolyTime P e encGP)
    (hcg : ComputableTidilyInPolyTime cg e (encList encGate))
    (hco : ComputableTidilyInPolyTime co e (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => buildGates (P x) (cg x) (co x)) e (encList encGate) := by
  unfold buildGates
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := gpFields hP
  have hm : ComputableTidilyInPolyTime (fun x => (P x).m) e encUnary := by
    unfold GP.m GP.Q; fun_prop
  refine listAppend' (mapWithInput (range.comp hm) (ginput (snd _ _))) ?_
  exact flatMapWithInput (range.comp f8)
    (blockGates_ptime (hP.comp (fst _ _)) (hcg.comp (fst _ _)) (hco.comp (fst _ _)) (snd _ _))

theorem buildOutputs_ptime (hP : ComputableTidilyInPolyTime P e encGP) :
    ComputableTidilyInPolyTime (fun x => buildOutputs (P x)) e (encList encNat) := by
  unfold buildOutputs
  obtain ⟨-, -, -, -, -, -, -, f8, -, -⟩ := gpFields hP
  refine flatMapWithInput (range.comp f8) ?_
  have hP1 : ComputableTidilyInPolyTime (fun z : γ × ℕ => P z.1) (encPair e encUnary) encGP :=
    hP.comp (fst _ _)
  obtain ⟨-, -, -, -, -, g6, -, -, -, -⟩ := gpFields hP1
  refine mapWithInput (range.comp g6) ?_
  have hP2 : ComputableTidilyInPolyTime (fun z : (γ × ℕ) × ℕ => P z.1.1)
      (encPair (encPair e encUnary) encUnary) encGP := hP1.comp (fst _ _)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := gpFields hP2
  have hi : ComputableTidilyInPolyTime (fun z : (γ × ℕ) × ℕ => z.1.2)
      (encPair (encPair e encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hq : ComputableTidilyInPolyTime (fun z : (γ × ℕ) × ℕ => z.2)
      (encPair (encPair e encUnary) encUnary) encUnary := snd _ _
  have h : ComputableTidilyInPolyTime (fun z : (γ × ℕ) × ℕ => (P z.1.1).outWire z.1.2 z.2)
      (encPair (encPair e encUnary) encUnary) encUnary := by
    unfold GP.outWire GP.sG GP.Bb GP.m GP.Q GP.BS GP.offS GP.offX GP.offEq GP.offNeg; fun_prop
  exact unary_to_binary.comp h

theorem buildCircuit_ptime (hP : ComputableTidilyInPolyTime P e encGP)
    (hcg : ComputableTidilyInPolyTime cg e (encList encGate))
    (hco : ComputableTidilyInPolyTime co e (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => buildCircuit (P x) (cg x) (co x)) e encCircuit := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := gpFields hP
  have hm : ComputableTidilyInPolyTime (fun x => (P x).m) e encUnary := by
    unfold GP.m GP.Q; fun_prop
  have h := circMk_ptime.comp (hm.prod ((buildGates_ptime hP hcg hco).prod (buildOutputs_ptime hP)))
  have heq : ((fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2) ∘
      fun x => ((P x).m, buildGates (P x) (cg x) (co x), buildOutputs (P x))) =
      fun x => buildCircuit (P x) (cg x) (co x) := funext fun _ => rfl
  rw [heq] at h; exact h

def guardBuild (p : GP) (cg : List Gate) (co : List ℕ) : Circuit :=
  if p.U + 1 ≤ p.Q then buildCircuit p cg co else trivialCircuit

theorem guardBuild_ptime (hP : ComputableTidilyInPolyTime P e encGP)
    (hcg : ComputableTidilyInPolyTime cg e (encList encGate))
    (hco : ComputableTidilyInPolyTime co e (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => guardBuild (P x) (cg x) (co x)) e encCircuit := by
  unfold guardBuild
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := gpFields hP
  have hU : ComputableTidilyInPolyTime (fun x => (P x).U + 1) e encUnary := by
    unfold GP.U GP.W; fun_prop
  have hQ : ComputableTidilyInPolyTime (fun x => (P x).Q) e encUnary := by
    unfold GP.Q; fun_prop
  exact ite_decide (unary_le' hU hQ) (buildCircuit_ptime hP hcg hco) (const _)

end build

def gpT (τ G n : ℕ) : GP :=
  ⟨n, if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1, 12 * n, 12 * n * n,
    2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n)),
    (2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1),
    (2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1) + 1,
    ((2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1) + 1) *
      ((2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1)) + 2,
    Nat.clog 2 ((2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1) + 1), G⟩

theorem ceilLog2_eq' (τ : ℕ) : ceilLog2 τ = if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1 := by
  unfold ceilLog2
  split_ifs with h
  · exact Nat.clog_of_right_le_one h 2
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (τ - 1)
    have h2 := Nat.pow_log_le_self 2 (x := τ - 1) (by omega)
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      rw [Nat.succ_eq_add_one] at h1
      omega
    · by_contra hc
      have : Nat.clog 2 τ ≤ Nat.log 2 (τ - 1) := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at this
      omega

theorem gpOf_eq_gpT (I : SSLBInstance) :
    gpOf I = gpT I.threshold I.cover.gates.length I.n := by
  simp only [gpOf, parameters, gpT, floorLog2]
  congr 1
  exact ceilLog2_eq' _

def circOf' (I : SSLBInstance) : Circuit :=
  guardBuild (gpT I.threshold I.cover.gates.length I.cover.outputs.length) I.cover.gates I.cover.outputs

def fCirc' (x : Bits) : Circuit := (decodeSSLB x).elim trivialCircuit circOf'

theorem fCirc'_eq (x : Bits) : fCirc' x = fCirc x := by
  unfold fCirc' fCirc
  cases hd : decodeSSLB x with
  | none => rfl
  | some I =>
    have hv := decodeSSLB_valid' hd
    simp only [SSLBInstance.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨_, _, _, _, hco⟩, _⟩, _⟩ := hv
    simp only [Option.elim, circOf', circOf, guardBuild, hco, gpOf_eq_gpT]

theorem circOf'_ptime : ComputableTidilyInPolyTime circOf' encSSLB encCircuit := by
  have hT : ComputableTidilyInPolyTime sslbTuple encSSLB encSSLBTuple := sslbTuple_ptime
  have hτ : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.threshold) encSSLB encNat := by
    have h := hT.snd'.snd'.fst'
    have heq : (fun I : SSLBInstance => (sslbTuple I).2.2.1) = fun I => I.threshold := funext fun _ => rfl
    rw [heq] at h; exact h
  have hC : ComputableTidilyInPolyTime (fun I : SSLBInstance => circTriple I.cover) encSSLB
      encCircTriple := by
    have h := circTriple_ptime.comp hT.snd'.snd'.snd'.snd'
    have heq : (circTriple ∘ fun I : SSLBInstance => (sslbTuple I).2.2.2.2) =
        fun I => circTriple I.cover := funext fun _ => rfl
    rw [heq] at h; exact h
  have hcg : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.cover.gates) encSSLB
      (encList encGate) := hC.snd'.fst'
  have hco : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.cover.outputs) encSSLB
      (encList encNat) := hC.snd'.snd'
  have hG : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.cover.gates.length) encSSLB
      encUnary := (length encGate).comp hcg
  have hn : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.cover.outputs.length) encSSLB
      encUnary := (length encNat).comp hco
  have hlog : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      Nat.log 2 (I.threshold ^ (12 * I.cover.outputs.length))) encSSLB encUnary :=
    binary_log_two.comp (binary_pow' hτ (by fun_prop))
  have hl1 : ComputableTidilyInPolyTime (fun I : SSLBInstance => Nat.log 2 (I.threshold - 1))
      encSSLB encUnary := binary_log_two.comp (binary_sub' hτ (const 1))
  have hc : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      if I.threshold ≤ 1 then 0 else Nat.log 2 (I.threshold - 1) + 1) encSSLB encUnary :=
    ite_decide (binary_le' hτ (const 1)) (const 0) (by fun_prop)
  have hd : ComputableTidilyInPolyTime (fun I : SSLBInstance => 12 * I.cover.outputs.length)
      encSSLB encUnary := by fun_prop
  have hN : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      12 * I.cover.outputs.length * I.cover.outputs.length) encSSLB encUnary := by fun_prop
  have hk : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      2 * (12 * I.cover.outputs.length) - 1 + Nat.log 2 (I.threshold ^ (12 * I.cover.outputs.length)))
      encSSLB encUnary := by fun_prop
  have hR : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      (2 * (12 * I.cover.outputs.length) - 1 + Nat.log 2 (I.threshold ^ (12 * I.cover.outputs.length))) *
        (12 * I.cover.outputs.length * I.cover.outputs.length + 1)) encSSLB encUnary := by fun_prop
  have hell : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      (2 * (12 * I.cover.outputs.length) - 1 + Nat.log 2 (I.threshold ^ (12 * I.cover.outputs.length))) *
        (12 * I.cover.outputs.length * I.cover.outputs.length + 1) + 1) encSSLB encUnary := by fun_prop
  have ht : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      ((2 * (12 * I.cover.outputs.length) - 1 + Nat.log 2 (I.threshold ^ (12 * I.cover.outputs.length))) *
        (12 * I.cover.outputs.length * I.cover.outputs.length + 1) + 1) *
      ((2 * (12 * I.cover.outputs.length) - 1 + Nat.log 2 (I.threshold ^ (12 * I.cover.outputs.length))) *
        (12 * I.cover.outputs.length * I.cover.outputs.length + 1)) + 2) encSSLB encUnary := by fun_prop
  have hh : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      Nat.clog 2 ((2 * (12 * I.cover.outputs.length) - 1 +
        Nat.log 2 (I.threshold ^ (12 * I.cover.outputs.length))) *
        (12 * I.cover.outputs.length * I.cover.outputs.length + 1) + 1)) encSSLB encUnary :=
    (unary_clog_const 2).comp hell
  have hP : ComputableTidilyInPolyTime (fun I : SSLBInstance =>
      gpT I.threshold I.cover.gates.length I.cover.outputs.length) encSSLB encGP :=
    gpMk_ptime.comp (hn.prod (hc.prod (hd.prod (hN.prod (hk.prod (hR.prod (hell.prod
      (ht.prod (hh.prod hG)))))))))
  exact guardBuild_ptime hP hcg hco

theorem fCirc'_ptime : ComputableTidilyInPolyTime fCirc' encBits encCircuit := by
  unfold fCirc'
  exact optionElimWithInput decodeSSLB_ptime (const _) (circOf'_ptime.comp (snd _ _))

theorem f35_polyTime : PolyTime f35 := by
  have h := circuitCode_ptime.comp fCirc'_ptime
  have heq : (Circuit.code ∘ fCirc') = f35 := by
    funext x; simp only [Function.comp_apply, fCirc'_eq]; rfl
  rw [heq] at h
  exact polyTime_of_tidy h

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

def gImpl (b : Bits) : Bits :=
  (readFrames 2 b).elim [] (fun lr =>
    if (lr.1.length == 2 && lr.2.isEmpty) = true then g35 (lr.1.getD 0 []) (lr.1.getD 1 []) else [])

theorem gFramed_eqG (G : Bits → Bits → Bits) (b : Bits) :
    (match readFrames 2 b with
      | some ([x, y], []) => G x y
      | _ => []) =
    (readFrames 2 b).elim [] (fun lr =>
      if (lr.1.length == 2 && lr.2.isEmpty) = true then G (lr.1.getD 0 []) (lr.1.getD 1 []) else []) := by
  rcases readFrames 2 b with _ | ⟨l, rest⟩
  · rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rcases rest with _ | ⟨c, rest⟩ <;> simp

theorem gFramed_eq (b : Bits) :
    (match readFrames 2 b with
      | some ([x, y], []) => g35 x y
      | _ => []) = gImpl b := gFramed_eqG g35 b

noncomputable def pbPoly : Polynomial ℕ := Polynomial.C 4000000 * (Polynomial.X + 1) ^ 12

theorem pbPoly_eval : pbPoly.eval = protocolBound := by
  funext L
  simp only [pbPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, protocolBound]

theorem pb_ptime : ComputableTidilyInPolyTime protocolBound encUnary encUnary := by
  have h := unary_eval pbPoly
  rw [pbPoly_eval] at h
  exact h

theorem g35_ptime : ComputableTidilyInPolyTime (fun p : Bits × Bits => g35 p.1 p.2)
    (encPair encBits encBits) encBits := by
  have hL : ComputableTidilyInPolyTime (fun p : Bits × Bits => protocolBound p.1.length)
      (encPair encBits encBits) encUnary := pb_ptime.comp (by fun_prop)
  unfold g35
  fun_prop

theorem gImpl_ptime : ComputableTidilyInPolyTime gImpl encBits encBits := by
  unfold gImpl
  have hbody : ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) =>
      if (p.2.1.length == 2 && p.2.2.isEmpty) = true then g35 (p.2.1.getD 0 []) (p.2.1.getD 1 [])
      else []) (encPair encBits (encPair (encList encBits) encBits)) encBits := by
    have hl : ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) => p.2.1)
        (encPair encBits (encPair (encList encBits) encBits)) (encList encBits) := by fun_prop
    have hg : ∀ i : ℕ, ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) => p.2.1.getD i [])
        (encPair encBits (encPair (encList encBits) encBits)) encBits := fun i =>
      (listGetD (encA := encBits) (encL := encList encBits) []).comp (hl.prod (const i))
    have h3 := g35_ptime.comp ((hg 0).prod (hg 1))
    have h1 : ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) =>
        (p.2.1.length == 2 && p.2.2.isEmpty))
        (encPair encBits (encPair (encList encBits) encBits)) encBool := by fun_prop
    have h1' : ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) =>
        decide ((p.2.1.length == 2 && p.2.2.isEmpty) = true))
        (encPair encBits (encPair (encList encBits) encBits)) encBool := by
      simp only [Bool.decide_eq_true]; exact h1
    exact ite_decide h1' h3 (const [])
  exact optionElimWithInput (readFrames_ptime 2) (const []) hbody

theorem gFramed_polyTime : PolyTime (fun b => match readFrames 2 b with
    | some ([x, y], []) => g35 x y
    | _ => []) := by
  have h : (fun b => match readFrames 2 b with
    | some ([x, y], []) => g35 x y
    | _ => []) = gImpl := funext gFramed_eq
  rw [h]
  exact polyTime_of_tidy gImpl_ptime

end AMRangeAvoid.Characterization.Aux.T35

namespace AMRangeAvoid.Characterization.Aux.T35

open AMRangeAvoid.Characterization

theorem corr35 (x y : Bits) (hx : x ∈ SSLB.no) (hy : y.length = (fCirc x).outputs.length)
    (hni : y ∉ (fCirc x).image) (wb : Bits) : protocolAccept x (g35 x y) wb = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  exact hni (accept_imp x y wb hx hy hc)

theorem sslbVerifier_run' : sslbVerifier.run = protocolAccept := rfl

theorem main35 : SearchReducesToAvoid (TargetedHitting SSLB sslbVerifier) := by
  refine ⟨f35, g35, f35_polyTime, gFramed_polyTime, ?_⟩
  intro x
  refine ⟨fCirc x, decode_f35 x, (fCirc_spec x).2, ?_, ?_⟩
  · intro y _
    exact g35_length x y
  · intro y hx hy hni
    refine ⟨g35_length x y, fun w => ?_⟩
    have hx' : x ∈ SSLB.no := hx
    have h1 := corr35 x y hx'
    have h2 := h1 hy
    have h3 := h2 hni
    rw [sslbVerifier_run']
    exact h3 _

end AMRangeAvoid.Characterization.Aux.T35

theorem solution : AMRangeAvoid.Characterization.SearchReducesToAvoid
    (AMRangeAvoid.Characterization.TargetedHitting AMRangeAvoid.Characterization.SSLB
      AMRangeAvoid.Characterization.sslbVerifier) :=
  AMRangeAvoid.Characterization.Aux.T35.main35
