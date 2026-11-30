-- Prove2me | solution 1 for APSCounting893.Main.uniform_formula_node_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:50:13.063826+00:00
-- url     : https://prove2.me/submissions/f9fbbf0e-361e-4365-99d7-038caeca3cf7

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_80.hex_52.Thm_APSCounting893_Main_uniform_rational_iteration
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_pairWord {α : Type} {encA : α ↪ Word} (f g : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) (hg : ComputableTidilyInPolyTime g encA encBits) :
    ComputableTidilyInPolyTime (fun x => pairWord (f x) (g x)) encA encBits :=
  (bitsAppend ((bitsFrame encBits).comp hf) hg).of_enc_eq (fun _ => rfl)

lemma native_extendedQueryDataWord {α : Type} {encA : α ↪ Word} (w : α → Word) (B Q P : α → ℕ)
    (hw : ComputableTidilyInPolyTime w encA encBits)
    (hB : ComputableTidilyInPolyTime B encA encNat) (hQ : ComputableTidilyInPolyTime Q encA encNat)
    (hP : ComputableTidilyInPolyTime P encA encNat) :
    ComputableTidilyInPolyTime (fun x => extendedQueryDataWord (w x) (B x) (Q x) (P x)) encA encBits := by
  exact (native_pairWord _ _ hw (native_pairWord _ _ (natBits.comp hB)
    (native_pairWord _ _ (natBits.comp hQ) (natBits.comp hP)))).of_enc_eq (fun _ => rfl)

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
def formulaNodeDecoder : Decoder (encPair encBits (encList encNat)) := Decoder.pair Decoder.bits (Decoder.list Decoder.nat)
def formulaNodeDecode (z : Word) : Word × List ℕ := formulaNodeDecoder.decode z

def formulaNodeChild (q : Word × ℕ) : Word :=
  let p := formulaNodeDecode q.1
  formulaNodeCode p.1 (p.2++[q.2])

lemma formulaNodeDecode_code (x : Word) (path : List ℕ) : formulaNodeDecode (formulaNodeCode x path)=(x,path) :=
  formulaNodeDecoder.decode_enc (x,path)
lemma formulaNodeChild_code (x : Word) (path : List ℕ) (i : ℕ) :
    formulaNodeChild (formulaNodeCode x path,i)=formulaNodeCode x (path++[i]) := by
  simp only [formulaNodeChild,formulaNodeDecode_code]
lemma native_formulaNodeDecode :
    ComputableTidilyInPolyTime formulaNodeDecode encBits (encPair encBits (encList encNat)) :=
  formulaNodeDecoder.computableInPolyTime.tidy
lemma native_formulaNodeCode :
    ComputableTidilyInPolyTime (fun p : Word × List ℕ => formulaNodeCode p.1 p.2)
      (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
lemma native_formulaNodeChild :
    ComputableTidilyInPolyTime formulaNodeChild (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hp := native_formulaNodeDecode.comp hi.fst'
  have hs := cons' hi.snd' (const ([] : List ℕ))
  have hpath := listAppend' hp.snd' hs
  exact native_formulaNodeCode.comp (hp.fst'.prod hpath)
lemma formulaNodeDecode_root_length (z : Word) : (formulaNodeDecode z).1.length≤z.length := by
  change (unframe z).length≤z.length
  have hh := length_unframe_add_dropFrame_le z
  omega
lemma formulaNodeCode_root_length (x : Word) : (formulaNodeCode x []).length=2*x.length+1 := by
  change (frame x++[]).length=_
  simp only [List.append_nil,length_frame]
end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def xorOracleQuery (left right : Word → Word) (z : Word) : Word :=
  let r := unframe z
  let x := unframe r
  let mode := (dropFrame r).headD false
  let sel := (dropFrame z).headD false
  let q := if sel then right x else left x
  let neg := if sel then !mode else mode
  false::neg::q

lemma native_xorOracleQuery (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ComputableTidilyInPolyTime (xorOracleQuery left right) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hs := (headD (encA:=encBool) (encL:=encBits) false).comp ComputableTidilyInPolyTime.dropFrame
  have hq := hs.cond (hR.comp hx) (hL.comp hx)
  have hn := hs.cond (bool_not.comp hm) hm
  exact (bitsCons (const false) (bitsCons hn hq)).of_enc_eq (fun z => by unfold xorOracleQuery;rfl)

lemma xorOracleQuery_pair (A : Language) (left right : Word → Word) (x w s : Word) :
    taggedOracle A (xorOracleQuery left right (pairWord (pairWord x w) s)) ↔
    if s.headD false then
      if w.headD false then A (right x) else ¬A (right x)
    else if w.headD false then ¬A (left x) else A (left x) := by
  simp only [xorOracleQuery,unframe_pairWord,dropFrame_pairWord]
  cases hs : s.headD false <;> cases hw : w.headD false <;> simp only [hs,hw,
    Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,taggedOracle]

lemma AtCHLevel.native_xor_preimages {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    AtCHLevel (j+4) (fun x => (A (left x) ∧ ¬A (right x)) ∨ (¬A (left x) ∧ A (right x))) := by
  let Mat : Language := fun r => ∀ s : Word,s.length=1 →
    taggedOracle A (xorOracleQuery left right (pairWord r s))
  have hMat : AtCHLevel (j+3) Mat := by
    simpa only [Mat,polyBound,pow_zero,mul_one] using
      hA.native_tagged_forall (xorOracleQuery left right) (native_xorOracleQuery left right hL hR).computableInPolyTime 1 0 (by decide)
  have hh : AtCHLevel (j+4) (fun x => ∃ w : Word,w.length=1 ∧ Mat (pairWord x w)) :=
    ⟨Mat,hMat,by simpa only [polyBound,pow_zero,mul_one] using (bounded_quantification_oracle_pp Mat 1 0 (by decide)).1⟩
  convert hh using 1
  funext x
  apply propext
  have hsingle : ∀ w : Word,w.length=1 → w=[false] ∨ w=[true] := by
    intro w hw
    rcases w with _|⟨a,w⟩
    · simp at hw
    rcases w with _|⟨b,w⟩
    · cases a <;> simp
    · simp at hw
  constructor
  · rintro (h|h)
    · refine ⟨[false],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;> simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
    · refine ⟨[true],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;> simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
  · rintro ⟨w,hw,hm⟩
    rcases hsingle w hw with rfl|rfl
    · left
      have hf := hm [false] rfl
      have ht := hm [true] rfl
      simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩
    · right
      have hf := hm [false] rfl
      have ht := hm [true] rfl
      simp only [xorOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def muxOracleQuery (cond left right : Word → Word) (z : Word) : Word :=
  let r := unframe z
  let x := unframe r
  let mode := (dropFrame r).headD false
  let sel := (dropFrame z).headD false
  if sel then [false,false]++(if mode then left x else right x)
  else false::(!mode)::cond x

lemma native_muxOracleQuery (cond left right : Word → Word)
    (hC : ComputableTidilyInPolyTime cond encBits encBits)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ComputableTidilyInPolyTime (muxOracleQuery cond left right) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hs := (headD (encA:=encBool) (encL:=encBits) false).comp ComputableTidilyInPolyTime.dropFrame
  have hq := bitsAppend (const [false,false]) (hm.cond (hL.comp hx) (hR.comp hx))
  have hcond := bitsCons (const false) (bitsCons (bool_not.comp hm) (hC.comp hx))
  exact (hs.cond hq hcond).of_enc_eq (fun z => by unfold muxOracleQuery;rfl)

lemma muxOracleQuery_pair (A : Language) (cond left right : Word → Word) (x w s : Word) :
    taggedOracle A (muxOracleQuery cond left right (pairWord (pairWord x w) s)) ↔
    if s.headD false then
      if w.headD false then A (left x) else A (right x)
    else if w.headD false then A (cond x) else ¬A (cond x) := by
  simp only [muxOracleQuery,unframe_pairWord,dropFrame_pairWord]
  cases hs : s.headD false <;> cases hw : w.headD false <;> simp only [hs,hw,
    Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,List.cons_append,List.nil_append,taggedOracle]

lemma AtCHLevel.native_mux_preimages {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (cond left right : Word → Word)
    (hC : ComputableTidilyInPolyTime cond encBits encBits)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    AtCHLevel (j+4) (fun x => (A (cond x) ∧ A (left x)) ∨ (¬A (cond x) ∧ A (right x))) := by
  let Mat : Language := fun r => ∀ s : Word,s.length=1 →
    taggedOracle A (muxOracleQuery cond left right (pairWord r s))
  have hMat : AtCHLevel (j+3) Mat := by
    simpa only [Mat,polyBound,pow_zero,mul_one] using
      hA.native_tagged_forall (muxOracleQuery cond left right)
        (native_muxOracleQuery cond left right hC hL hR).computableInPolyTime 1 0 (by decide)
  have hh : AtCHLevel (j+4) (fun x => ∃ w : Word,w.length=1 ∧ Mat (pairWord x w)) :=
    ⟨Mat,hMat,by simpa only [polyBound,pow_zero,mul_one] using (bounded_quantification_oracle_pp Mat 1 0 (by decide)).1⟩
  convert hh using 1
  funext x
  apply propext
  have hsingle : ∀ w : Word,w.length=1 → w=[false] ∨ w=[true] := by
    intro w hw
    rcases w with _|⟨a,w⟩
    · simp at hw
    rcases w with _|⟨b,w⟩
    · cases a <;> simp
    · simp at hw
  constructor
  · rintro (h|h)
    · refine ⟨[true],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;>
        simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
    · refine ⟨[false],rfl,?_⟩
      intro s hs
      rcases hsingle s hs with rfl|rfl <;>
        simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] <;> tauto
  · rintro ⟨w,hw,hm⟩
    have hf := hm [false] rfl
    have ht := hm [true] rfl
    rcases hsingle w hw with rfl|rfl
    · right
      simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩
    · left
      simp only [muxOracleQuery_pair,List.headD_cons,Bool.false_eq_true,ite_false,ite_true] at hf ht
      exact ⟨hf,ht⟩

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w<t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w<t}=
      lowBits s '' {n : ℕ | n<t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n<t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n<t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w<2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t≤ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w<t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t≤ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t≤2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w<t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w<2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturalBitQuery_correct (F : Word → ℕ) (x : Word) (q : ℕ) :
    NaturalBitLanguage F (naturalBitQuery x q) ↔ (F x).testBit q=true := by
  constructor
  · rintro ⟨y,r,he,hbit⟩
    have hframe := Turing.MultiTapeTM.frame_append_inj he
    have hy : x=y := hframe.1
    have hq : q=r := (encodeNat_append_injective q r [] [] (by simpa only [List.append_nil] using hframe.2)).1
    simpa only [hy,hq] using hbit
  · intro h;exact ⟨x,q,rfl,h⟩

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def parseNaturalBitQuery (z : Word) : Option (Word × ℕ) :=
  (decodeNat (Turing.MultiTapeTM.dropFrame z)).bind fun qr =>
    if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
      then some (Turing.MultiTapeTM.unframe z,qr.1) else none

lemma native_parseNaturalBitQuery : ComputableTidilyInPolyTime parseNaturalBitQuery encBits
    (encOption (encPair encBits encNat)) := by
  have hdecode := native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame
  have hs := fst encBits (encPair encNat encBits)
  have hqr := snd encBits (encPair encNat encBits)
  have htail := decide_eq' hqr.snd' (const [])
  have hcode := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hs))
    (ComputableTidilyInPolyTime.dropFrame.comp hs)
  have hguard := decide_and htail (decide_eq' hs hcode)
  have hresult := (optionSome (encPair encBits encNat)).comp
    ((ComputableTidilyInPolyTime.unframe.comp hs).prod hqr.fst')
  have hbody := ite_decide hguard hresult (const (none : Option (Word × ℕ)))
  have hh := optionElimWithInput
    (body:=fun (z : Word) (qr : ℕ × Word) =>
      if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
        then some (Turing.MultiTapeTM.unframe z,qr.1) else none)
    hdecode (const (none : Option (Word × ℕ))) hbody
  apply hh.of_enc_eq
  intro z
  unfold parseNaturalBitQuery
  dsimp only [Function.comp_apply]
  cases decodeNat (Turing.MultiTapeTM.dropFrame z) <;> rfl

lemma parseNaturalBitQuery_code (x : Word) (q : ℕ) :
    parseNaturalBitQuery (naturalBitQuery x q)=some (x,q) := by
  simp only [parseNaturalBitQuery,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa only [List.append_nil] using decodeNat_code q []
  rw [hd]
  simp

lemma parseNaturalBitQuery_inverse (z x : Word) (q : ℕ)
    (hp : parseNaturalBitQuery z=some (x,q)) : z=naturalBitQuery x q := by
  unfold parseNaturalBitQuery at hp
  cases hd : decodeNat (Turing.MultiTapeTM.dropFrame z) with
  | none => simp only [hd,Option.bind_none] at hp;cases hp
  | some qr =>
    simp only [hd,Option.bind_some] at hp
    by_cases h : qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
    · rw [if_pos h] at hp
      have heq : (Turing.MultiTapeTM.unframe z,qr.1)=(x,q) := Option.some.inj hp
      have hx : Turing.MultiTapeTM.unframe z=x := congrArg Prod.fst heq
      have hq : qr.1=q := congrArg Prod.snd heq
      have ht := decodeNat_inverse _ _ _ hd
      rw [h.1,List.append_nil] at ht
      unfold naturalBitQuery
      calc
        z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z := h.2
        _=Turing.MultiTapeTM.frame x++encodeNat q := by rw [hx,ht,hq]
    · rw [if_neg h] at hp
      cases hp


end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

def naturalGraphQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe whole
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  let q := ofBits (Turing.MultiTapeTM.dropFrame z)
  [false,!(v.testBit q)]++naturalBitQuery x q

lemma native_naturalGraphQuery : ComputableTidilyInPolyTime naturalGraphQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hq := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hb := native_binary_bit_read.comp (hv.prod hq)
  have hmode := bool_not.comp hb
  have hquery := bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hq)
  have hh := bitsCons (const false) (bitsCons hmode hquery)
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalGraphQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalBitLanguage F) (naturalGraphQuery (pairWord z w)) ↔
      (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w)=
        (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalGraphQuery,unframe_frame_append,dropFrame_frame_append]
  cases hf : (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w) <;>
    cases hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) <;>
    simp [taggedOracle,naturalBitQuery_correct,hf,hv]

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ)) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] fun u =>
    (phi u).elim [true,false] fun v => [false,false]++naturalBitQuery v.1 v.2

lemma native_mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat))) :
    ComputableTidilyInPolyTime (mappedNaturalBitQuery phi) encBits encBits := by
  let encI := encPair encBits encNat
  have hv := snd encI encI
  have htarget := bitsAppend (const [false,false]) (bitsAppend
    ((bitsFrame encBits).comp hv.fst') (native_graph_encodeNat.comp hv.snd'))
  have hinner := optionElimWithInput
    (body:=fun (_ : Word × ℕ) (v : Word × ℕ) => [false,false]++naturalBitQuery v.1 v.2)
    hphi (const [true,false]) htarget
  have hbody := hinner.comp (snd encBits encI)
  exact optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => (phi u).elim [true,false]
      (fun v => [false,false]++naturalBitQuery v.1 v.2))
    native_parseNaturalBitQuery (const [true,false]) hbody

lemma mappedNaturalBitQuery_correct (F G : Word → ℕ)
    (phi : Word × ℕ → Option (Word × ℕ))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2))
    (z : Word) :
    NaturalBitLanguage G z ↔ taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z) := by
  have hi (u : Word × ℕ) :
      taggedOracle (NaturalBitLanguage F)
        ((phi u).elim [true,false] (fun v => [false,false]++naturalBitQuery v.1 v.2)) ↔
          (G u.1).testBit u.2=true := by
    rw [hbits]
    cases hm : phi u with
    | none => simp [taggedOracle]
    | some v => simp only [Option.elim_some,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  unfold mappedNaturalBitQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,iff_false]
    rintro ⟨x,q,hz,hbit⟩
    rw [hz,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hi u]
    have hz := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [hz,naturalBitQuery_correct]

lemma AtCHLevel.natural_bit_map {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat)))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2)) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (mappedNaturalBitQuery phi)
    (native_mappedNaturalBitQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (mappedNaturalBitQuery_correct F G phi hbits z).symm
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def bitOracleTransformQuery (phi : Word × ℕ → Word) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] phi

lemma native_bitOracleTransformQuery (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (bitOracleTransformQuery phi) encBits encBits := by
  have hh := hphi.comp (snd encBits (encPair encBits encNat))
  exact (optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => phi u)
    native_parseNaturalBitQuery (const [true,false]) hh).of_enc_eq
      (fun z => by unfold bitOracleTransformQuery;rfl)

lemma bitOracleTransformQuery_correct (F G : Word → ℕ) (phi : Word × ℕ → Word)
    (hbits : ∀ x k,taggedOracle (NaturalBitLanguage F) (phi (x,k)) ↔ (G x).testBit k=true)
    (z : Word) :
    taggedOracle (NaturalBitLanguage F) (bitOracleTransformQuery phi z) ↔ NaturalBitLanguage G z := by
  unfold bitOracleTransformQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,he,hb⟩
    rw [he,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hbits]
    have he := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [he,naturalBitQuery_correct]

lemma AtCHLevel.native_bit_oracle_transform {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits)
    (hbits : ∀ x k,taggedOracle (NaturalBitLanguage F) (phi (x,k)) ↔ (G x).testBit k=true) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (bitOracleTransformQuery phi)
    (native_bitOracleTransformQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (bitOracleTransformQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (bitOracleTransformQuery_correct F G phi hbits z)
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma bitOracleTransformLanguage_correct (A : Language) (G : Word → ℕ) (phi : Word × ℕ → Word)
    (hbits : ∀ x k,taggedOracle A (phi (x,k)) ↔ (G x).testBit k=true)
    (z : Word) :
    taggedOracle A (bitOracleTransformQuery phi z) ↔ NaturalBitLanguage G z := by
  unfold bitOracleTransformQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,he,hb⟩
    rw [he,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hbits]
    have he := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [he,naturalBitQuery_correct]

lemma AtCHLevel.general_native_bit_transform {A : Language} {G : Word → ℕ} {j : ℕ}
    (hA : AtCHLevel j A) (phi : Word × ℕ → Word)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encBits)
    (hbits : ∀ x k,taggedOracle A (phi (x,k)) ↔ (G x).testBit k=true) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hA.native_tagged_preimage (bitOracleTransformQuery phi)
    (native_bitOracleTransformQuery phi hphi).computableInPolyTime
  convert hh using 1
  funext z
  exact propext (bitOracleTransformLanguage_correct A G phi hbits z).symm

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma AtCHLevel.general_bit_mux_transform {A : Language} {G : Word → ℕ} {j : ℕ}
    (hA : AtCHLevel j A) (cond left right : Word × ℕ → Word)
    (hC : ComputableTidilyInPolyTime cond (encPair encBits encNat) encBits)
    (hL : ComputableTidilyInPolyTime left (encPair encBits encNat) encBits)
    (hR : ComputableTidilyInPolyTime right (encPair encBits encNat) encBits)
    (hbits : ∀ x k,(taggedOracle A (cond (x,k)) ∧ taggedOracle A (left (x,k))) ∨
      (¬taggedOracle A (cond (x,k)) ∧ taggedOracle A (right (x,k))) ↔ (G x).testBit k=true) :
    AtCHLevel (j+7) (NaturalBitLanguage G) := by
  let decode := fun z : Word => (unframe z,ofBits (dropFrame z))
  have hDecode : ComputableTidilyInPolyTime decode encBits (encPair encBits encNat) :=
    ComputableTidilyInPolyTime.unframe.prod (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
  let L : Language := fun z =>
    (taggedOracle A (cond (decode z)) ∧ taggedOracle A (left (decode z))) ∨
    (¬taggedOracle A (cond (decode z)) ∧ taggedOracle A (right (decode z)))
  have hLclass : AtCHLevel (j+5) L := by
    simpa only [L,Function.comp_def,Nat.add_assoc] using hA.tagged.native_mux_preimages
      (cond ∘ decode) (left ∘ decode) (right ∘ decode) (hC.comp hDecode) (hL.comp hDecode) (hR.comp hDecode)
  have hi := id' (encIn:=encPair encBits encNat)
  have hQuery := bitsAppend (const [false,false]) (native_pairWord _ _ hi.fst' (natBits.comp hi.snd'))
  have hCorrect (x : Word) (k : ℕ) : taggedOracle L ([false,false]++pairWord x k.bits) ↔ (G x).testBit k=true := by
    simpa only [List.cons_append,List.nil_append,taggedOracle,L,decode,unframe_pairWord,dropFrame_pairWord,
      ofBits,Nat.foldr_bit_bits] using hbits x k
  have hh := hLclass.general_native_bit_transform (fun q : Word × ℕ => [false,false]++pairWord q.1 q.2.bits) hQuery hCorrect
  simpa only [Nat.add_assoc] using hh
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def carriedBinaryConstants (F : Word → ℕ) (x : Word) : ℕ :=
  if x.headD false then F x.tail else if x.tail.headD false then 1 else 0

def carriedBinaryConstantsQuery (q : Word × ℕ) : Word :=
  if q.1.headD false then [false,false]++naturalBitQuery q.1.tail q.2
  else [true,(q.1.tail.headD false && decide (q.2=0))]
lemma native_carriedBinaryConstantsQuery :
    ComputableTidilyInPolyTime carriedBinaryConstantsQuery (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hx := bitsTail.comp hi.fst'
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hi.fst'
  have ht := (headD (encA:=encBool) (encL:=encBits) false).comp hx
  have hb := bool_and.comp (ht.prod (decide_eq' hi.snd' (const 0)))
  have hq := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hi.snd'))
  exact (hm.cond hq (bitsCons (const true) (bitsCons hb (const [])))).of_enc_eq (fun q => rfl)
lemma carriedBinaryConstantsQuery_correct (F : Word → ℕ) (x : Word) (k : ℕ) :
    taggedOracle (NaturalBitLanguage F) (carriedBinaryConstantsQuery (x,k)) ↔
      (carriedBinaryConstants F x).testBit k=true := by
  unfold carriedBinaryConstantsQuery carriedBinaryConstants
  by_cases hm : x.headD false=true
  · simp only [hm,ite_true,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  · simp only [Bool.eq_false_iff.mpr hm,Bool.false_eq_true,ite_false,taggedOracle]
    by_cases ht : x.tail.headD false=true
    · simp only [ht,ite_true,Bool.true_and,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
    · simp only [Bool.eq_false_iff.mpr ht,Bool.false_eq_true,ite_false,Bool.false_and,Nat.zero_testBit]
lemma AtCHLevel.carried_binary_constants {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedBinaryConstants F)) :=
  hF.native_bit_oracle_transform carriedBinaryConstantsQuery native_carriedBinaryConstantsQuery
    (carriedBinaryConstantsQuery_correct F)
lemma carriedBinaryConstants_height (F : Word → ℕ) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∀ x,(carriedBinaryConstants F x).bits.length ≤ 2^polyBound c d x.length := by
  intro x
  unfold carriedBinaryConstants
  split_ifs
  · exact (hF x.tail).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (by simp only [List.length_tail];omega) d)))
  · change 1≤2^polyBound c d x.length
    exact Nat.one_le_pow _ _ (by decide)
  · exact Nat.zero_le _
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalInversePayload (z : Word) : Word :=
  if z.tail.headD false then z.tail.tail.tail else z.tail.tail

def rationalInverseSource (sign magnitude denominator : Word → Word) (z : Word) : Word :=
  if z.headD false then z.tail
  else if z.tail.headD false then
    if z.tail.tail.headD false then magnitude (rationalInversePayload z) else sign (rationalInversePayload z)
  else denominator (rationalInversePayload z)

def rationalInverseCond (q : Word × ℕ) : Word :=
  let zeroQuery := [false,false,false]++rationalInversePayload q.1
  if q.1.headD false then [true,false]
  else if q.1.tail.headD false then if q.1.tail.tail.headD false then zeroQuery else [true,false]
  else zeroQuery

def rationalInverseLeft (q : Word × ℕ) : Word := [true,q.1.tail.headD false && decide (q.2=0)]

def rationalInverseRight (sign magnitude denominator : Word → Word) (q : Word × ℕ) : Word :=
  let normal := [false,false,true]++naturalBitQuery (true::rationalInverseSource sign magnitude denominator q.1) q.2
  if q.1.headD false then normal
  else if q.1.tail.headD false then
    if q.1.tail.tail.headD false then normal else if q.2=0 then normal else [true,false]
  else normal

lemma native_rationalInversePayload : ComputableTidilyInPolyTime rationalInversePayload encBits encBits := by
  have ht := (headD (encA:=encBool) (encL:=encBits) false).comp bitsTail
  have hx := bitsTail.comp bitsTail
  exact ht.cond (bitsTail.comp hx) hx
lemma native_rationalInverseSource (sign magnitude denominator : Word → Word)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits)
    (hd : ComputableTidilyInPolyTime denominator encBits encBits) :
    ComputableTidilyInPolyTime (rationalInverseSource sign magnitude denominator) encBits encBits := by
  have ht := headD (encA:=encBool) (encL:=encBits) false
  have h2 := ht.comp bitsTail
  have h3 := ht.comp (bitsTail.comp bitsTail)
  exact ht.cond bitsTail (h2.cond (h3.cond (hm.comp native_rationalInversePayload)
    (hs.comp native_rationalInversePayload)) (hd.comp native_rationalInversePayload))
lemma native_rationalInverseCond :
    ComputableTidilyInPolyTime rationalInverseCond (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have ht := headD (encA:=encBool) (encL:=encBits) false
  have h1 := ht.comp hi.fst'
  have h2 := ht.comp (bitsTail.comp hi.fst')
  have h3 := ht.comp (bitsTail.comp (bitsTail.comp hi.fst'))
  have hz := bitsAppend (const [false,false,false]) (native_rationalInversePayload.comp hi.fst')
  exact h1.cond (const [true,false]) (h2.cond (h3.cond hz (const [true,false])) hz)
lemma native_rationalInverseLeft :
    ComputableTidilyInPolyTime rationalInverseLeft (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have ht := (headD (encA:=encBool) (encL:=encBits) false).comp (bitsTail.comp hi.fst')
  have hb := bool_and.comp (ht.prod (decide_eq' hi.snd' (const 0)))
  exact bitsCons (const true) (bitsCons hb (const []))
lemma native_rationalInverseRight (sign magnitude denominator : Word → Word)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits)
    (hd : ComputableTidilyInPolyTime denominator encBits encBits) :
    ComputableTidilyInPolyTime (rationalInverseRight sign magnitude denominator) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have ht := headD (encA:=encBool) (encL:=encBits) false
  have h1 := ht.comp hi.fst'
  have h2 := ht.comp (bitsTail.comp hi.fst')
  have h3 := ht.comp (bitsTail.comp (bitsTail.comp hi.fst'))
  have hsrc := bitsCons (const true) ((native_rationalInverseSource sign magnitude denominator hs hm hd).comp hi.fst')
  have hq := bitsAppend (const [false,false,true]) (bitsAppend ((bitsFrame encBits).comp hsrc)
    (native_graph_encodeNat.comp hi.snd'))
  have hsign := ite_decide (decide_eq' hi.snd' (const 0)) hq (const [true,false])
  exact h1.cond hq (h2.cond (h3.cond hq hsign) hq)
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  native_rationalInversePayload.of_enc_eq (fun _ => rfl)

lemma rational_small_sign_value (q a d : ℕ) (hq : q<2) :
    ((-1 : ℚ)^q*(a : ℚ))/(d : ℚ)=
      (if q.testBit 0 then -(a : ℚ) else (a : ℚ))/(d : ℚ) := by
  obtain rfl|rfl : q=0 ∨ q=1 := by omega
  · simp
  · simp
lemma rationalNodeValue_of_small_sign (F : Word → ℕ) (u : Word)
    (h : F (rationalNodeSign u)<2) :
    rationalNodeValue F u=((-1 : ℚ)^(F (rationalNodeSign u))*(F (rationalNodeMagnitude u) : ℚ))/
      (F (rationalNodeDenominator u) : ℚ) :=
  (rational_small_sign_value _ _ _ h).symm
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def formulaNodeDescriptor (describe : Word × List ℕ → ℕ × (ℕ × Word)) (z : Word) : ℕ × (ℕ × Word) :=
  describe (formulaNodeDecode z)
def formulaNodeTag (describe : Word × List ℕ → ℕ × (ℕ × Word)) (z : Word) : ℕ :=
  let t := (formulaNodeDescriptor describe z).1
  if t=3 then 1 else if t=4 then 2 else if t=5 then 4 else if t=6 then 3 else 0
def formulaNodeCount (describe : Word × List ℕ → ℕ × (ℕ × Word)) (z : Word) : ℕ :=
  (formulaNodeDescriptor describe z).2.1
def formulaNodeInput (describe : Word × List ℕ → ℕ × (ℕ × Word)) (z : Word) : Word × Word :=
  ((formulaNodeDecode z).1,(formulaNodeDescriptor describe z).2.2)
lemma formulaNodeDescriptor_code (describe : Word × List ℕ → ℕ × (ℕ × Word)) (x : Word) (path : List ℕ) :
    formulaNodeDescriptor describe (formulaNodeCode x path)=describe (x,path) := by
  simp only [formulaNodeDescriptor,formulaNodeDecode_code]
lemma native_formulaNodeDescriptor (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hd : ComputableTidilyInPolyTime describe (encPair encBits (encList encNat))
      (encPair encNat (encPair encNat encBits))) :
    ComputableTidilyInPolyTime (formulaNodeDescriptor describe) encBits (encPair encNat (encPair encNat encBits)) :=
  hd.comp native_formulaNodeDecode
lemma native_formulaNodeTag (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hd : ComputableTidilyInPolyTime describe (encPair encBits (encList encNat))
      (encPair encNat (encPair encNat encBits))) :
    ComputableTidilyInPolyTime (formulaNodeTag describe) encBits encNat := by
  have ht := (native_formulaNodeDescriptor describe hd).fst'
  exact ite_decide (decide_eq' ht (const 3)) (const 1)
    (ite_decide (decide_eq' ht (const 4)) (const 2)
      (ite_decide (decide_eq' ht (const 5)) (const 4)
        (ite_decide (decide_eq' ht (const 6)) (const 3) (const 0))))
lemma native_formulaNodeCount (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hd : ComputableTidilyInPolyTime describe (encPair encBits (encList encNat))
      (encPair encNat (encPair encNat encBits))) :
    ComputableTidilyInPolyTime (formulaNodeCount describe) encBits encNat :=
  (native_formulaNodeDescriptor describe hd).snd'.fst'
lemma native_formulaNodeInput (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hd : ComputableTidilyInPolyTime describe (encPair encBits (encList encNat))
      (encPair encNat (encPair encNat encBits))) :
    ComputableTidilyInPolyTime (formulaNodeInput describe) encBits (encPair encBits encBits) :=
  native_formulaNodeDecode.fst'.prod (native_formulaNodeDescriptor describe hd).snd'.snd'
end APSCounting893.Main
end Component_27

section Component_28

end Component_28

section Component_29
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma rationalInputBitQuery_injective (x i : Word) (part : CoefficientPart) (q : ℕ)
    (x' i' : Word) (part' : CoefficientPart) (q' : ℕ)
    (h : rationalInputBitQuery x i part q=rationalInputBitQuery x' i' part' q') :
    x=x' ∧ i=i' ∧ part=part' ∧ q=q' := by
  have hx := congrArg unframe h
  simp only [rationalInputBitQuery,List.append_assoc,unframe_frame_append] at hx
  subst x'
  have ht := congrArg dropFrame h
  simp only [rationalInputBitQuery,List.append_assoc,dropFrame_frame_append] at ht
  have hi := congrArg unframe ht
  simp only [unframe_frame_append] at hi
  subst i'
  have hp := congrArg dropFrame ht
  simp only [dropFrame_frame_append] at hp
  obtain ⟨he,hq⟩ := coefficientPart_append_injective part part' (encodeNat q) (encodeNat q') hp
  have hqq : q=q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl,rfl,he,hqq⟩

lemma rationalInputBitLanguage_query_iff (v : Word → Word → RationalPair) (x i : Word)
    (part : CoefficientPart) (q : ℕ) :
    RationalInputBitLanguage v (rationalInputBitQuery x i part q) ↔ representationBit (v x i) part q=true := by
  constructor
  · rintro ⟨x',i',part',q',he,hb⟩
    obtain ⟨hx,hi,hp,hq⟩ := rationalInputBitQuery_injective x i part q x' i' part' q' he
    subst x';subst i';subst part';subst q'
    exact hb
  · intro hb
    exact ⟨x,i,part,q,rfl,hb⟩
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def formulaInitialData (v : Word → Word → RationalPair)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (z : Word) : ℕ :=
  let node := rationalNodePayload z
  let input := formulaNodeInput describe node
  let p := v input.1 input.2
  let t := (formulaNodeDescriptor describe node).1
  if z.headD false then 0
  else if z.tail.headD false then
    if z.tail.tail.headD false then if t=1 then p.2 else 1
    else if t=1 then if p.1<0 then 1 else 0 else 0
  else if t=1 then p.1.natAbs else if t=2 then 1 else 0

lemma rationalNodePayload_length (z : Word) : (rationalNodePayload z).length ≤ z.length := by
  unfold rationalNodePayload
  split_ifs <;> simp only [List.length_tail] <;> omega

lemma formulaInitialData_height (v : Word → Word → RationalPair)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (c d : ℕ)
    (hnum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hden : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length) :
    ∀ z,(formulaInitialData v describe z).bits.length ≤ 2^polyBound c d z.length := by
  intro z
  have hlen : (formulaNodeInput describe (rationalNodePayload z)).1.length ≤ z.length :=
    (formulaNodeDecode_root_length _).trans (rationalNodePayload_length z)
  have hclock := Nat.pow_le_pow_right (by decide : 1≤2)
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))
  have hn := (hnum (formulaNodeInput describe (rationalNodePayload z)).1
    (formulaNodeInput describe (rationalNodePayload z)).2).trans hclock
  have hd := (hden (formulaNodeInput describe (rationalNodePayload z)).1
    (formulaNodeInput describe (rationalNodePayload z)).2).trans hclock
  unfold formulaInitialData
  dsimp only
  split_ifs <;> first
    | exact hn
    | exact hd
    | exact Nat.zero_le _
    | simpa using (Nat.one_le_pow (polyBound c d z.length) 2 (by decide))

lemma formulaInitialData_denominators_positive (v : Word → Word → RationalPair)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (hden : ∀ x i,0<(v x i).2) :
    RationalNodeDenominatorsPositive (formulaInitialData v describe) := by
  intro u
  change 0<(if (formulaNodeDescriptor describe u).1=1 then
    (v (formulaNodeInput describe u).1 (formulaNodeInput describe u).2).2 else 1)
  split_ifs
  · exact hden _ _
  · decide

lemma int_signed_natAbs_rat (z : ℤ) :
    (if z<0 then -(z.natAbs : ℚ) else (z.natAbs : ℚ))=(z : ℚ) := by
  by_cases hz : z<0
  · rw [if_pos hz]
    exact_mod_cast (Int.eq_neg_natAbs_of_nonpos hz.le).symm
  · rw [if_neg hz]
    have hz0 : (z.natAbs : ℤ)=z := Int.natAbs_of_nonneg (by omega : 0≤z)
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℚ)) hz0
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalInputOraclePart (part : CoefficientPart) (q : (Word × Word) × ℕ) : Word :=
  [false,false]++rationalInputBitQuery q.1.1 q.1.2 part q.2
lemma native_rationalInputOraclePart (part : CoefficientPart) :
    ComputableTidilyInPolyTime (rationalInputOraclePart part) (encPair (encPair encBits encBits) encNat) encBits := by
  have hi := id' (encIn:=encPair (encPair encBits encBits) encNat)
  have hx := (bitsFrame encBits).comp hi.fst'.fst'
  have haddr := (bitsFrame encBits).comp hi.fst'.snd'
  have hk := native_graph_encodeNat.comp hi.snd'
  exact (bitsAppend (const [false,false])
    (bitsAppend (bitsAppend (bitsAppend hx haddr) (const part.encode)) hk)).of_enc_eq (fun q => rfl)

def formulaInitialQuery (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × ℕ) : Word :=
  let node := rationalNodePayload q.1
  let input := formulaNodeInput describe node
  let t := (formulaNodeDescriptor describe node).1
  if q.1.headD false then [true,false]
  else if q.1.tail.headD false then
    if q.1.tail.tail.headD false then
      if t=1 then rationalInputOraclePart .denominator (input,q.2) else [true,decide (q.2=0)]
    else if q.2=0 then
      if t=1 then rationalInputOraclePart .sign (input,q.2) else [true,false]
    else [true,false]
  else if t=1 then rationalInputOraclePart .numerator (input,q.2)
    else [true,decide (t=2) && decide (q.2=0)]
lemma native_formulaInitialQuery (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hd : ComputableTidilyInPolyTime describe (encPair encBits (encList encNat))
      (encPair encNat (encPair encNat encBits))) :
    ComputableTidilyInPolyTime (formulaInitialQuery describe) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hnode := native_rationalNodePayload.comp hi.fst'
  have hinput := (native_formulaNodeInput describe hd).comp hnode
  have ht := ((native_formulaNodeDescriptor describe hd).comp hnode).fst'
  have hargs := hinput.prod hi.snd'
  have hNum := (native_rationalInputOraclePart .numerator).comp hargs
  have hDen := (native_rationalInputOraclePart .denominator).comp hargs
  have hSign := (native_rationalInputOraclePart .sign).comp hargs
  have hk0 := decide_eq' hi.snd' (const 0)
  have hOne := bitsCons (const true) (bitsCons hk0 (const []))
  have hOneMag := bitsCons (const true) (bitsCons
    (bool_and.comp ((decide_eq' ht (const 2)).prod hk0)) (const []))
  have hDenBranch := ite_decide (decide_eq' ht (const 1)) hDen hOne
  have hSignBranch := ite_decide hk0
    (ite_decide (decide_eq' ht (const 1)) hSign (const [true,false])) (const [true,false])
  have hMagBranch := ite_decide (decide_eq' ht (const 1)) hNum hOneMag
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  have h1 := hHead.comp hi.fst'
  have h2 := hHead.comp (bitsTail.comp hi.fst')
  have h3 := hHead.comp (bitsTail.comp (bitsTail.comp hi.fst'))
  exact (h1.cond (const [true,false]) (h2.cond (h3.cond hDenBranch hSignBranch) hMagBranch)).of_enc_eq (fun q => rfl)

lemma formulaInitialQuery_correct (v : Word → Word → RationalPair)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (z : Word) (k : ℕ) :
    taggedOracle (RationalInputBitLanguage v) (formulaInitialQuery describe (z,k)) ↔
      (formulaInitialData v describe z).testBit k=true := by
  unfold formulaInitialQuery formulaInitialData
  dsimp only
  cases h1 : z.headD false <;> cases h2 : z.tail.headD false <;> cases h3 : z.tail.tail.headD false <;>
    simp only [h1,h2,h3,Bool.false_eq_true,ite_true,ite_false]
  all_goals by_cases ht : (formulaNodeDescriptor describe (rationalNodePayload z)).1=1
  all_goals simp only [ht,ite_true,ite_false,rationalInputOraclePart,List.cons_append,List.nil_append,
    taggedOracle,rationalInputBitLanguage_query_iff,representationBit,Nat.zero_testBit,Bool.false_eq_true]
  all_goals first
    | rfl
    | skip
  all_goals by_cases hk : k=0
  all_goals simp only [rationalInputBitLanguage_query_iff,representationBit,hk,ite_true,ite_false,taggedOracle,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,
    Bool.false_eq_true,Bool.and_eq_true]
  all_goals split_ifs <;> simp_all only [rationalInputBitLanguage_query_iff,representationBit,Nat.zero_testBit,Bool.false_eq_true,
    Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq,and_true,and_false,true_and,false_and,
      not_false_eq_true,not_true_eq_false]

lemma AtCHLevel.formula_initial_data {v : Word → Word → RationalPair} {j : ℕ}
    (hbits : AtCHLevel j (RationalInputBitLanguage v))
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hd : ComputableTidilyInPolyTime describe (encPair encBits (encList encNat))
      (encPair encNat (encPair encNat encBits))) :
    AtCHLevel (j+2) (NaturalBitLanguage (formulaInitialData v describe)) :=
  hbits.general_native_bit_transform (formulaInitialQuery describe) (native_formulaInitialQuery describe hd)
    (formulaInitialQuery_correct v describe)
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main

lemma formulaInitialData_value_input (v : Word → Word → RationalPair)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (u : Word)
    (ht : (formulaNodeDescriptor describe u).1=1) :
    rationalNodeValue (formulaInitialData v describe) u=(v (formulaNodeInput describe u).1 (formulaNodeInput describe u).2).value := by
  let p := v (formulaNodeInput describe u).1 (formulaNodeInput describe u).2
  unfold rationalNodeValue
  simp only [formulaInitialData,rationalNodeMagnitude,rationalNodeSign,rationalNodeDenominator,rationalNodePayload,
    List.cons_append,List.nil_append,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_true,ite_false,ht]
  change (if (if p.1<0 then 1 else 0 : ℕ).testBit 0 then -(p.1.natAbs : ℚ) else (p.1.natAbs : ℚ))/(p.2 : ℚ)=p.value
  unfold RationalPair.value
  rw [←int_signed_natAbs_rat p.1]
  by_cases hp : p.1<0 <;> simp only [hp,ite_true,ite_false,Nat.testBit_one_zero,Nat.zero_testBit,Bool.false_eq_true]

lemma formulaInitialData_value_one (v : Word → Word → RationalPair)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (u : Word)
    (ht : (formulaNodeDescriptor describe u).1=2) :
    rationalNodeValue (formulaInitialData v describe) u=1 := by
  simp [rationalNodeValue,formulaInitialData,rationalNodeMagnitude,rationalNodeSign,rationalNodeDenominator,
    rationalNodePayload,ht]

lemma formulaInitialData_value_other (v : Word → Word → RationalPair)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (u : Word)
    (h1 : (formulaNodeDescriptor describe u).1≠1) (h2 : (formulaNodeDescriptor describe u).1≠2) :
    rationalNodeValue (formulaInitialData v describe) u=0 := by
  simp [rationalNodeValue,formulaInitialData,rationalNodeMagnitude,rationalNodeSign,rationalNodeDenominator,
    rationalNodePayload,h1,h2]
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
namespace ConstantFreeRationalFormula
variable {ι : Type}

lemma atPath_append (f : ConstantFreeRationalFormula ι) (path rest : List ℕ) :
    f.atPath (path++rest)=(f.atPath path).bind (fun g => g.atPath rest) := by
  induction path generalizing f with
  | nil => rfl
  | cons i path ih =>
    simp only [List.cons_append,atPath]
    cases h : f.child i with
    | none => simp only [h,Option.bind_none]
    | some g => simp only [h,Option.bind_some,ih]

lemma atPath_singleton (f : ConstantFreeRationalFormula ι) (i : ℕ) : f.atPath [i]=f.child i := by
  change (f.child i).bind (fun g => some g)=f.child i
  cases f.child i <;> rfl
lemma atPath_append_singleton (f : ConstantFreeRationalFormula ι) (path : List ℕ) (i : ℕ) :
    f.atPath (path++[i])=(f.atPath path).bind (fun g => g.child i) := by
  rw [atPath_append]
  simp only [atPath_singleton]

lemma depth_child_lt (f g : ConstantFreeRationalFormula ι) (i : ℕ) (h : f.child i=some g) :
    g.depth < f.depth := by
  cases f with
  | input k => simp only [child] at h;cases h
  | one => simp only [child] at h;cases h
  | neg f =>
    by_cases hi : i=0
    · simp only [child,hi,ite_true] at h
      have he : f=g := Option.some.inj h
      subst g
      exact Nat.lt_succ_self _
    · simp only [child,hi,ite_false] at h;cases h
  | inv f =>
    by_cases hi : i=0
    · simp only [child,hi,ite_true] at h
      have he : f=g := Option.some.inj h
      subst g
      exact Nat.lt_succ_self _
    · simp only [child,hi,ite_false] at h;cases h
  | sum m fs =>
    by_cases hi : i < m
    · simp only [child,hi,ite_true] at h
      have he : fs ⟨i,hi⟩=g := Option.some.inj h
      subst g
      exact Nat.lt_succ_of_le (Finset.le_sup (f:=fun j : Fin m => (fs j).depth) (Finset.mem_univ (⟨i,hi⟩ : Fin m)))
    · simp only [child,hi,ite_false] at h;cases h
  | prod m fs =>
    by_cases hi : i < m
    · simp only [child,hi,ite_true] at h
      have he : fs ⟨i,hi⟩=g := Option.some.inj h
      subst g
      exact Nat.lt_succ_of_le (Finset.le_sup (f:=fun j : Fin m => (fs j).depth) (Finset.mem_univ (⟨i,hi⟩ : Fin m)))
    · simp only [child,hi,ite_false] at h;cases h
end ConstantFreeRationalFormula
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open ConstantFreeRationalFormula

noncomputable def formulaChildSum (V : Word → ℚ) (u : Word) (n : ℕ) : ℚ :=
  ∑ i : Fin n,V (formulaNodeChild (u,i.val))
noncomputable def formulaChildProduct (V : Word → ℚ) (u : Word) (n : ℕ) : ℚ :=
  ∏ i : Fin n,V (formulaNodeChild (u,i.val))

lemma formula_iteration_semantics (f : Word → ConstantFreeRationalFormula Word)
    (value : Word → Word → ℚ) (describe : Word × List ℕ → ℕ × (ℕ × Word)) (F : Word → ℕ)
    (hDescribe : ∀ x path,describe (x,path)=descriptor ((f x).atPath path))
    (hLeaf : ∀ x path g,(f x).atPath path=some g → g.depth=0 →
      rationalNodeValue F (formulaNodeCode x path)=g.eval (value x)) (D : ℕ) :
    ∀ x path g,(f x).atPath path=some g → g.depth≤D →
      rationalNodeIterate F (formulaNodeTag describe) (formulaNodeCount describe) formulaNodeChild D
        (formulaNodeCode x path)=g.eval (value x) := by
  induction D with
  | zero =>
    intro x path g hp hd
    exact hLeaf x path g hp (by omega)
  | succ D ih =>
    intro x path g hp hd
    have hHere : formulaNodeDescriptor describe (formulaNodeCode x path)=descriptor (some g) := by
      rw [formulaNodeDescriptor_code,hDescribe,hp]
    let V := rationalNodeIterate F (formulaNodeTag describe) (formulaNodeCount describe) formulaNodeChild D
    change rationalNodeLayer V (formulaNodeTag describe) (formulaNodeCount describe) formulaNodeChild
      (formulaNodeCode x path)=g.eval (value x)
    cases g with
    | input i =>
      have ht : formulaNodeTag describe (formulaNodeCode x path)=0 := by simp [formulaNodeTag,hHere,descriptor]
      unfold rationalNodeLayer
      rw [ht]
      change V (formulaNodeCode x path)= (value x) i
      exact ih x path (.input i) hp (by simp [depth])
    | one =>
      have ht : formulaNodeTag describe (formulaNodeCode x path)=0 := by simp [formulaNodeTag,hHere,descriptor]
      unfold rationalNodeLayer
      rw [ht]
      change V (formulaNodeCode x path)=1
      exact ih x path .one hp (by simp [depth])
    | neg g =>
      have ht : formulaNodeTag describe (formulaNodeCode x path)=1 := by simp [formulaNodeTag,hHere,descriptor]
      unfold rationalNodeLayer
      rw [ht]
      change -(V (formulaNodeChild (formulaNodeCode x path,0)))= -(g.eval (value x))
      rw [formulaNodeChild_code]
      have hc : (f x).atPath (path++[0])=some g := by rw [atPath_append_singleton,hp];rfl
      exact congrArg Neg.neg (ih x (path++[0]) g hc (by simpa only [depth,Nat.add_le_add_iff_right] using hd))
    | inv g =>
      have ht : formulaNodeTag describe (formulaNodeCode x path)=2 := by simp [formulaNodeTag,hHere,descriptor]
      unfold rationalNodeLayer
      rw [ht]
      change (V (formulaNodeChild (formulaNodeCode x path,0)))⁻¹=(g.eval (value x))⁻¹
      rw [formulaNodeChild_code]
      have hc : (f x).atPath (path++[0])=some g := by rw [atPath_append_singleton,hp];rfl
      exact congrArg Inv.inv (ih x (path++[0]) g hc (by simpa only [depth,Nat.add_le_add_iff_right] using hd))
    | sum m fs =>
      have ht : formulaNodeTag describe (formulaNodeCode x path)=4 := by simp [formulaNodeTag,hHere,descriptor]
      have hn : formulaNodeCount describe (formulaNodeCode x path)=m := by simp [formulaNodeCount,hHere,descriptor]
      unfold rationalNodeLayer
      rw [ht]
      change formulaChildSum V (formulaNodeCode x path) (formulaNodeCount describe (formulaNodeCode x path))=
        ∑ i : Fin m,(fs i).eval (value x)
      rw [hn]
      unfold formulaChildSum
      apply Finset.sum_congr rfl
      intro i hi
      rw [formulaNodeChild_code]
      have hc : (f x).atPath (path++[i.val])=some (fs i) := by
        rw [atPath_append_singleton,hp]
        simp only [Option.bind_some,child,dif_pos i.isLt]
      have hdepth : (fs i).depth≤D := by
        have hh := Finset.le_sup (f:=fun j : Fin m => (fs j).depth) (Finset.mem_univ i)
        simp only [depth] at hd
        omega
      exact ih x (path++[i.val]) (fs i) hc hdepth
    | prod m fs =>
      have ht : formulaNodeTag describe (formulaNodeCode x path)=3 := by simp [formulaNodeTag,hHere,descriptor]
      have hn : formulaNodeCount describe (formulaNodeCode x path)=m := by simp [formulaNodeCount,hHere,descriptor]
      unfold rationalNodeLayer
      rw [ht]
      change formulaChildProduct V (formulaNodeCode x path) (formulaNodeCount describe (formulaNodeCode x path))=
        ∏ i : Fin m,(fs i).eval (value x)
      rw [hn]
      unfold formulaChildProduct
      apply Finset.prod_congr rfl
      intro i hi
      rw [formulaNodeChild_code]
      have hc : (f x).atPath (path++[i.val])=some (fs i) := by
        rw [atPath_append_singleton,hp]
        simp only [Option.bind_some,child,dif_pos i.isLt]
      have hdepth : (fs i).depth≤D := by
        have hh := Finset.le_sup (f:=fun j : Fin m => (fs j).depth) (Finset.mem_univ i)
        simp only [depth] at hd
        omega
      exact ih x (path++[i.val]) (fs i) hc hdepth
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula

lemma formula_initial_leaf_semantics (f : Word → ConstantFreeRationalFormula Word)
    (v : Word → Word → RationalPair) (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hDescribe : ∀ x path,describe (x,path)=descriptor ((f x).atPath path)) :
    ∀ x path g,(f x).atPath path=some g → g.depth=0 →
      rationalNodeValue (formulaInitialData v describe) (formulaNodeCode x path)=
        g.eval (fun i => (v x i).value) := by
  intro x path g hp hd
  have hHere : formulaNodeDescriptor describe (formulaNodeCode x path)=descriptor (some g) := by
    rw [formulaNodeDescriptor_code,hDescribe,hp]
  cases g with
  | input i =>
    have ht : (formulaNodeDescriptor describe (formulaNodeCode x path)).1=1 := by simp [hHere,descriptor]
    rw [formulaInitialData_value_input v describe _ ht]
    simp only [formulaNodeInput,formulaNodeDecode_code,hHere,descriptor,eval]
  | one =>
    exact formulaInitialData_value_one v describe _ (by simp [hHere,descriptor])
  | neg g => simp only [depth] at hd;omega
  | inv g => simp only [depth] at hd;omega
  | sum m fs => simp only [depth] at hd;omega
  | prod m fs => simp only [depth] at hd;omega

lemma uniform_formula_node_evaluation_proof
    (f : Word → ConstantFreeRationalFormula Word) (v : Word → Word → RationalPair) (D j c d : ℕ)
    (hUniform : UniformRationalFormulaFamily f)
    (hDepth : ∀ x,(f x).depth≤D)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0<(v x i).2) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+2+4439*D) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,rationalNodeValue G (formulaNodeCode x [])=(f x).eval (fun i => (v x i).value)) := by
  obtain ⟨describe,hDescribeP,hDescribe⟩ := hUniform
  have hd := hDescribeP.tidy
  obtain ⟨G,C,E,hG,hHeight,hPositive,hValue,hCarry⟩ :=
    uniform_rational_iteration (formulaInitialData v describe) (formulaNodeTag describe)
      (formulaNodeCount describe) formulaNodeChild D (j+2) c d
      (hBits.formula_initial_data describe hd) (formulaInitialData_height v describe c d hNum hDenHeight)
      (formulaInitialData_denominators_positive v describe hDen)
      (native_formulaNodeTag describe hd) (native_formulaNodeCount describe hd) native_formulaNodeChild
  refine ⟨G,C,E,hG,hHeight,hPositive,?_⟩
  intro x
  rw [hValue]
  exact formula_iteration_semantics f (fun x i => (v x i).value) describe (formulaInitialData v describe)
    hDescribe (formula_initial_leaf_semantics f v describe hDescribe) D x [] (f x) rfl (hDepth x)
end APSCounting893.Main
end Component_35

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (f : Word → ConstantFreeRationalFormula Word) (v : Word → Word → RationalPair) (D j c d : ℕ)
    (hUniform : UniformRationalFormulaFamily f)
    (hDepth : ∀ x,(f x).depth≤D)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0<(v x i).2) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+2+4439*D) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,rationalNodeValue G ((encPair encBits (encList encNat)) (x,[]))=(f x).eval (fun i => (v x i).value)) := by
  exact uniform_formula_node_evaluation_proof f v D j c d hUniform hDepth hBits hNum hDenHeight hDen
