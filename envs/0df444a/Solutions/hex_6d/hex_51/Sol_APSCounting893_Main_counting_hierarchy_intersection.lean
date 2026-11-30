-- Prove2me | solution 1 for APSCounting893.Main.counting_hierarchy_intersection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:15:53.541363+00:00
-- url     : https://prove2.me/submissions/bd050377-c735-482f-bbc4-4d4812cff240

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_1

section Component_2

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
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
deriving instance Fintype for TapeSymbol
deriving instance DecidableEq for Move
instance : Fintype Move := Fintype.ofList [.left,.stay,.right] (by intro m;cases m <;> simp)
deriving instance Fintype for Action
noncomputable def encFixedFinite (α : Type) [Fintype α] : α ↪ Word :=
  ⟨fun x=>encNat (Fintype.equivFin α x).val,by
    intro x y h
    exact (Fintype.equivFin α).injective (Fin.ext (encNat.injective h))⟩
def encFixedTuple {α : Type} (k : ℕ) (encA : α ↪ Word) : (Fin k → α) ↪ Word :=
  ⟨fun f=>encList encA (List.ofFn f),by
    intro f g h
    exact List.ofFn_injective ((encList encA).injective h)⟩
abbrev LogPosition:=ℕ × ℕ
def logPositionValue (p : LogPosition) : ℤ:=(p.2 : ℤ)-(p.1 : ℤ)
def logPositionEq (p q : LogPosition) : Bool:=decide (p.2+q.1=q.2+p.1)
lemma log_position_eq_iff (p q : LogPosition) :
    logPositionEq p q=true ↔ logPositionValue p=logPositionValue q := by
  simp only [logPositionEq,decide_eq_true_eq,logPositionValue]
  omega
abbrev LogTape (a : ℕ):=List (LogPosition × TapeSymbol a) × LogPosition
noncomputable def encLogTape (a : ℕ) : LogTape a ↪ Word :=
  encPair (encList (encPair (encPair encNat encNat) (encFixedFinite (TapeSymbol a))))
    (encPair encNat encNat)
def logTapeRead {a : ℕ} (t : LogTape a) (p : LogPosition) : TapeSymbol a :=
  ((t.1.find? (fun cell=>logPositionEq cell.1 p)).map Prod.snd).getD .blank
def logPositionMove (p : LogPosition) : Move → LogPosition
  | .left=>(p.1+1,p.2)
  | .stay=>p
  | .right=>(p.1,p.2+1)
def logTapeStep {a : ℕ} (t : LogTape a) (s : TapeSymbol a) (m : Move) : LogTape a :=
  ((t.2,s)::t.1,logPositionMove t.2 m)
def decodeLogTape {a : ℕ} (t : LogTape a) : Tape a :=
  ⟨t.1.map (fun cell=>(logPositionValue cell.1,cell.2)),logPositionValue t.2⟩
lemma decode_log_tape_read {a : ℕ} (t : LogTape a) (p : LogPosition) :
    (decodeLogTape t).read (logPositionValue p)=logTapeRead t p := by
  have hPred : (fun cell : LogPosition × TapeSymbol a=>
      (logPositionValue cell.1==logPositionValue p))=
      (fun cell=>logPositionEq cell.1 p) := by
    funext cell
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using (log_position_eq_iff cell.1 p).symm
  simp only [decodeLogTape,Tape.read,List.find?_map,Function.comp_def,hPred,logTapeRead,Option.map_map]
lemma decode_log_tape_step {a : ℕ} (t : LogTape a) (s : TapeSymbol a) (m : Move) :
    decodeLogTape (logTapeStep t s m)=(decodeLogTape t).step s m := by
  have hMove : logPositionValue (logPositionMove t.2 m)=
      logPositionValue t.2+(match m with | .left=>(-1 : ℤ) | .stay=>0 | .right=>1) := by
    cases m <;> simp [logPositionMove,logPositionValue,Nat.cast_add] <;> ring
  simp only [decodeLogTape,logTapeStep,Tape.step,List.map_cons,hMove]
  rfl
def logTapeInput {a : ℕ} (w : Word) : LogTape a :=
  (w.zipIdx.map (fun p=>(((0,p.2+1) : LogPosition),TapeSymbol.bit p.1)),(0,0))
lemma decode_log_tape_input {a : ℕ} (w : Word) :
    decodeLogTape (logTapeInput (a:=a) w)=Tape.input w := by
  simp [decodeLogTape,logTapeInput,Tape.input,logPositionValue,List.map_map,Function.comp_def]
abbrev LogConfig (M : OracleMachine):=Fin M.states × ((Fin M.tapes → LogTape M.alphabet) × Option Bool)
noncomputable def encLogConfig (M : OracleMachine) : LogConfig M ↪ Word :=
  encPair (encFixedFinite (Fin M.states))
    (encPair (encFixedTuple M.tapes (encLogTape M.alphabet)) (encOption encBool))
def decodeLogConfig (M : OracleMachine) (c : LogConfig M) : MachineConfig M :=
  ⟨c.1,fun j=>decodeLogTape (c.2.1 j),c.2.2⟩
def logInitialConfig (M : OracleMachine) (x w : Word) : LogConfig M :=
  (M.initial,((fun j=>if j=M.inputTape then logTapeInput x else
    if j=M.randomTape then logTapeInput w else ([],(0,0))),none))
lemma decode_log_initial_config (M : OracleMachine) (x w : Word) :
    decodeLogConfig M (logInitialConfig M x w)=initialConfig M x w := by
  unfold decodeLogConfig logInitialConfig initialConfig
  congr 1
  funext j
  dsimp only
  by_cases hInput : j=M.inputTape
  · simp [hInput,decode_log_tape_input]
  by_cases hRandom : j=M.randomTape
  · simp [hRandom] at hInput
    simp [hInput,hRandom,decode_log_tape_input]
  · simp [hInput,hRandom,decodeLogTape,logPositionValue]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_fixed_tuple {α γ : Type} (k : ℕ) (encA : α ↪ Word) (encIn : γ ↪ Word)
    (f : γ → Fin k → α)
    (hf : ComputableTidilyInPolyTime (fun p : γ × Fin k=>f p.1 p.2)
      (encPair encIn (encFixedFinite (Fin k))) encA) :
    ComputableTidilyInPolyTime f encIn (encFixedTuple k encA) := by
  have hh:=mapWithInput (const (encMid:=encList (encFixedFinite (Fin k))) (List.ofFn (fun i : Fin k=>i))) hf
  apply hh.of_enc_eq
  intro x
  change encList encA (List.ofFn (f x))=encList encA ((List.ofFn (fun i : Fin k=>i)).map (f x))
  rw [List.map_ofFn]
  rfl
lemma native_fixed_tuple_lookup {α : Type} (k : ℕ) (encA : α ↪ Word) (fallback : α) :
    ComputableTidilyInPolyTime (fun p : (Fin k → α) × Fin k=>p.1 p.2)
      (encPair (encFixedTuple k encA) (encFixedFinite (Fin k))) encA := by
  have hList : ComputableTidilyInPolyTime List.ofFn (encFixedTuple k encA) (encList encA):=
    (id' (encIn:=encFixedTuple k encA)).of_enc_eq (fun _=>rfl)
  have hIndex : ComputableTidilyInPolyTime (fun i : Fin k=>i.val)
      (encFixedFinite (Fin k)) encNat:=of_finite _
  have hh:=listGetD_binary (encA:=encA) fallback
    (hList.comp (fst (encFixedTuple k encA) (encFixedFinite (Fin k))))
    (hIndex.comp (snd (encFixedTuple k encA) (encFixedFinite (Fin k))))
  apply hh.of_enc_eq
  intro p
  change encA (p.1 p.2)=encA ((List.ofFn p.1).getD p.2.val fallback)
  rw [List.getD_eq_getElem _ _ (by simpa using p.2.isLt),List.getElem_ofFn]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_log_position_eq :
    ComputableTidilyInPolyTime (fun p : LogPosition × LogPosition=>logPositionEq p.1 p.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
  have hi:=id' (encIn:=encPair (encPair encNat encNat) (encPair encNat encNat))
  exact decide_eq' (binary_add' hi.fst'.snd' hi.snd'.fst')
    (binary_add' hi.snd'.snd' hi.fst'.fst')
lemma native_log_position_move :
    ComputableTidilyInPolyTime (fun p : LogPosition × Move=>logPositionMove p.1 p.2)
      (encPair (encPair encNat encNat) (encFixedFinite Move)) (encPair encNat encNat) := by
  have hi:=id' (encIn:=encPair (encPair encNat encNat) (encFixedFinite Move))
  have hLeft:=decide_eq' hi.snd' (const Move.left)
  have hRight:=decide_eq' hi.snd' (const Move.right)
  have hL:=(binary_add' hi.fst'.fst' (const 1)).prod hi.fst'.snd'
  have hR:=hi.fst'.fst'.prod (binary_add' hi.fst'.snd' (const 1))
  apply (ite_decide hLeft hL (ite_decide hRight hR hi.fst')).of_enc_eq
  intro p
  cases p.2 <;> rfl
lemma native_log_tape_read (a : ℕ) :
    ComputableTidilyInPolyTime (fun p : LogTape a × LogPosition=>logTapeRead p.1 p.2)
      (encPair (encLogTape a) (encPair encNat encNat)) (encFixedFinite (TapeSymbol a)) := by
  let encI:=encPair (encLogTape a) (encPair encNat encNat)
  let encCell:=encPair (encPair encNat encNat) (encFixedFinite (TapeSymbol a))
  have hi:=id' (encIn:=encI)
  have hs:=fst encI encCell
  have hc:=snd encI encCell
  have hFound:=findWithInput (test:=fun (p : LogTape a × LogPosition) (cell : LogPosition × TapeSymbol a)=>
      logPositionEq cell.1 p.2) hi.fst'.fst'
    (native_log_position_eq.comp (hc.fst'.prod hs.snd'))
  have hGet:=optionGetDWithInput hFound (const ((0,0),TapeSymbol.blank))
  apply hGet.snd'.of_enc_eq
  intro p
  unfold logTapeRead
  cases p.1.1.find? (fun cell=>logPositionEq cell.1 p.2) <;> rfl
lemma native_log_tape_step (a : ℕ) :
    ComputableTidilyInPolyTime (fun p : LogTape a × (TapeSymbol a × Move)=>logTapeStep p.1 p.2.1 p.2.2)
      (encPair (encLogTape a) (encPair (encFixedFinite (TapeSymbol a)) (encFixedFinite Move)))
      (encLogTape a) := by
  have hi:=id' (encIn:=encPair (encLogTape a) (encPair (encFixedFinite (TapeSymbol a)) (encFixedFinite Move)))
  exact (cons' (hi.fst'.snd'.prod hi.snd'.fst') hi.fst'.fst').prod
    (native_log_position_move.comp (hi.fst'.snd'.prod hi.snd'.snd'))
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
def logReadHeads (M : OracleMachine) (c : LogConfig M) : Fin M.tapes → TapeSymbol M.alphabet :=
  fun j=>logTapeRead (c.2.1 j) (c.2.1 j).2
def logTransition (M : OracleMachine) (c : LogConfig M) : Action M.states M.alphabet M.tapes :=
  M.transition c.1 (logReadHeads M c)
def logMachineStepWithBit (M : OracleMachine) (c : LogConfig M) (b : Bool) : LogConfig M :=
  if c.2.2.isSome then c else
    match logTransition M c with
    | .step next write move=>(next,((fun j=>logTapeStep (c.2.1 j) (write j) (move j)),none))
    | .query yes no=>(if b then yes else no,(c.2.1,none))
    | .halt answer=>(c.1,(c.2.1,some answer))
lemma log_transition_decode (M : OracleMachine) (c : LogConfig M) :
    M.transition (decodeLogConfig M c).state
      (fun j=>((decodeLogConfig M c).tapes j).read ((decodeLogConfig M c).tapes j).head)=
      logTransition M c := by
  congr 1
  funext j
  exact decode_log_tape_read (c.2.1 j) (c.2.1 j).2
lemma decode_log_machine_step_with_bit (M : OracleMachine) (A : Language)
    (c : LogConfig M) (b : Bool)
    (hb : b=@decide (A (decodeLogTape (c.2.1 M.queryTape)).word) (Classical.propDecidable _)) :
    decodeLogConfig M (logMachineStepWithBit M c b)=machineStep M A (decodeLogConfig M c) := by
  classical
  have hAnswer : (decodeLogConfig M c).answer=c.2.2:=rfl
  by_cases h : c.2.2.isSome
  · rw [logMachineStepWithBit,if_pos h,machineStep_halted M A _ (by simpa only [hAnswer] using h)]
  · unfold logMachineStepWithBit
    rw [if_neg h]
    simp only [machineStep,hAnswer,if_neg h,log_transition_decode]
    cases ht : logTransition M c with
    | step next write move=>
      change MachineConfig.mk next (fun j=>decodeLogTape (logTapeStep (c.2.1 j) (write j) (move j))) none=
        MachineConfig.mk next (fun j=>(decodeLogTape (c.2.1 j)).step (write j) (move j)) c.2.2
      have hNone : c.2.2=none:=by cases hc : c.2.2 <;> simp_all
      rw [hNone]
      congr 1
      funext j
      exact decode_log_tape_step _ _ _
    | query yes no=>
      have hNone : c.2.2=none:=by cases hc : c.2.2 <;> simp_all
      subst b
      by_cases hA : A (decodeLogTape (c.2.1 M.queryTape)).word <;>
        simp [decodeLogConfig,hA,hNone]
    | halt answer=>rfl
end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma tape_read_nil {a : ℕ} (h i : ℤ) : (Tape.mk [] h : Tape a).read i = .blank := rfl

lemma tape_step_read_self {a : ℕ} (t : Tape a) (s : TapeSymbol a) (m : Move) :
    (t.step s m).read t.head = s := by
  simp [Tape.step, Tape.read]

lemma tape_step_read_ne {a : ℕ} (t : Tape a) (s : TapeSymbol a) (m : Move) (i : ℤ)
    (hi : i ≠ t.head) : (t.step s m).read i = t.read i := by
  simp [Tape.step, Tape.read, Ne.symm hi]

lemma tape_step_head_stay {a : ℕ} (t : Tape a) (s : TapeSymbol a) :
    (t.step s .stay).head = t.head := by simp [Tape.step]

lemma tape_step_head_left {a : ℕ} (t : Tape a) (s : TapeSymbol a) :
    (t.step s .left).head = t.head - 1 := by simp [Tape.step, sub_eq_add_neg]

lemma tape_step_head_right {a : ℕ} (t : Tape a) (s : TapeSymbol a) :
    (t.step s .right).head = t.head + 1 := rfl

lemma tape_read_eq_of_cells_eq {a : ℕ} (t u : Tape a) (h : t.cells = u.cells) (i : ℤ) :
    t.read i = u.read i := by simp only [Tape.read, h]

lemma tape_input_nil {a : ℕ} (i : ℤ) : (Tape.input (a := a) []).read i = .blank := rfl

lemma tape_read_of_uniform {a : ℕ} (t : Tape a) (i : ℤ) (s : TapeSymbol a)
    (hin : (i, s) ∈ t.cells)
    (hc : ∀ p ∈ t.cells, p.1 = i → p.2 = s) : t.read i = s := by
  unfold Tape.read
  cases h : t.cells.find? (fun p => p.1 == i) with
  | none =>
      have hn := List.find?_eq_none.mp h (i, s) hin
      simp at hn
  | some p =>
      have hp := List.mem_of_find?_eq_some h
      have hi : p.1 = i := by simpa using List.find?_some h
      simpa using hc p hp hi

lemma tape_read_blank_of_absent {a : ℕ} (t : Tape a) (i : ℤ)
    (h : ∀ p ∈ t.cells, p.1 ≠ i) : t.read i = .blank := by
  have hf : t.cells.find? (fun p => p.1 == i) = none := by
    apply List.find?_eq_none.mpr
    intro p hp
    simpa using h p hp
  simp [Tape.read, hf]

lemma tape_input_read {a : ℕ} (w : Word) (i : ℕ) :
    (Tape.input (a := a) w).read (i + 1) =
      if h : i < w.length then .bit w[i] else .blank := by
  classical
  by_cases hi : i < w.length
  · rw [dif_pos hi]
    apply tape_read_of_uniform
    · apply List.mem_map.mpr
      exact ⟨(w[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), by simp⟩
    · intro p hp hpi
      obtain ⟨⟨b, j⟩, hj, rfl⟩ := List.mem_map.mp hp
      have hji : j = i := by simpa using hpi
      subst j
      have hb : w[i]? = some b := List.mk_mem_zipIdx_iff_getElem?.mp hj
      rw [List.getElem?_eq_getElem hi] at hb
      exact congrArg (TapeSymbol.bit (a := a)) (Option.some.inj hb).symm
  · rw [dif_neg hi]
    apply tape_read_blank_of_absent
    intro p hp hpi
    obtain ⟨⟨b, j⟩, hj, rfl⟩ := List.mem_map.mp hp
    have hji : j = i := by simpa using hpi
    subst j
    have hb : w[i]? = some b := List.mk_mem_zipIdx_iff_getElem?.mp hj
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hb
    cases hb

lemma tapeSymbol_bits_prefix {a : ℕ} (w : Word) (ss : List (TapeSymbol a)) :
    TapeSymbol.bits (w.map TapeSymbol.bit ++ .blank :: ss) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [TapeSymbol.bits] using congrArg (List.cons b) ih

lemma bits_map_range {a : ℕ} (f : ℕ → TapeSymbol a) (w : Word) (N : ℕ)
    (hN : w.length < N) (hf : ∀ i (hi : i < w.length), f i = .bit w[i])
    (hblank : f w.length = .blank) :
    TapeSymbol.bits ((List.range N).map f) = w := by
  have hp : (List.range w.length).map f = w.map TapeSymbol.bit := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simpa using hf i (by simpa using hi)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hN
  rw [show N = w.length + (r + 1) by omega, List.range_add, List.map_append, hp, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.add_zero, hblank]
  apply tapeSymbol_bits_prefix

lemma tape_extent_init_le {a : ℕ} (cells : List (ℤ × TapeSymbol a)) (m : ℕ) :
    m ≤ cells.foldl (fun r p => max r (p.1.natAbs + 2)) m := by
  induction cells generalizing m with
  | nil => rfl
  | cons p cells ih =>
      exact (Nat.le_max_left _ _).trans (ih _)

lemma tape_extent_cell_le {a : ℕ} (cells : List (ℤ × TapeSymbol a)) (m : ℕ)
    (p : ℤ × TapeSymbol a) (hp : p ∈ cells) :
    p.1.natAbs + 2 ≤ cells.foldl (fun r p => max r (p.1.natAbs + 2)) m := by
  induction cells generalizing m with
  | nil => simp at hp
  | cons q cells ih =>
      obtain rfl | hp := List.mem_cons.mp hp
      · exact (Nat.le_max_right _ _).trans (tape_extent_init_le cells _)
      · exact ih _ hp

lemma tape_extent_of_read_ne_blank {a : ℕ} (t : Tape a) (i : ℤ)
    (h : t.read i ≠ .blank) :
    i.natAbs + 2 ≤ t.cells.foldl (fun r p => max r (p.1.natAbs + 2)) 1 := by
  cases hf : t.cells.find? (fun p => p.1 == i) with
  | none => simp [Tape.read, hf] at h
  | some p =>
      have hi : p.1 = i := by simpa using List.find?_some hf
      simpa [hi] using tape_extent_cell_le t.cells 1 p (List.mem_of_find?_eq_some hf)

lemma tape_word_of_reads {a : ℕ} (t : Tape a) (w : Word)
    (h : ∀ i : ℕ, t.read (i + 1) = if hi : i < w.length then .bit w[i] else .blank) :
    t.word = w := by
  unfold Tape.word
  simp only [bind_pure_comp]
  change TapeSymbol.bits (List.map (fun i : ℤ => t.read (i + 1))
    (List.map (fun i : ℕ => (i : ℤ)) (List.range _))) = w
  rw [List.map_map]
  apply bits_map_range
  · cases w with
    | nil => exact tape_extent_init_le t.cells 1
    | cons b w =>
        have hr : t.read ((w.length : ℤ) + 1) ≠ .blank := by
          rw [h w.length, dif_pos (by simp)]
          intro hbad; cases hbad
        have he := tape_extent_of_read_ne_blank t ((w.length : ℤ) + 1) hr
        have habs : ((w.length : ℤ) + 1).natAbs = w.length + 1 := by omega
        rw [habs] at he
        simp only [List.length_cons]
        omega
  · intro i hi
    dsimp only [Function.comp_apply]
    rw [h, dif_pos hi]
  · dsimp only [Function.comp_apply]
    rw [h, dif_neg (by omega)]

lemma tape_input_word {a : ℕ} (w : Word) : (Tape.input (a := a) w).word = w :=
  tape_word_of_reads _ w (tape_input_read w)

lemma tape_step_same_reads {a : ℕ} (t : Tape a) (m : Move) (i : ℤ) :
    (t.step (t.read t.head) m).read i = t.read i := by
  by_cases h : i = t.head
  · subst i; exact tape_step_read_self ..
  · exact tape_step_read_ne t _ m i h


lemma tape_input_read_of_getElem {a : ℕ} (w : Word) (i : ℕ) (b : Bool)
    (hb : w[i]? = some b) : (Tape.input (a := a) w).read (i + 1) = .bit b := by
  have hi : i < w.length := List.getElem?_eq_some_iff.mp hb |>.1
  rw [tape_input_read, dif_pos hi]
  rw [List.getElem?_eq_getElem hi] at hb
  exact congrArg (TapeSymbol.bit (a := a)) (Option.some.inj hb)

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
def TapePositionsBounded {a : ℕ} (t : Tape a) (N : ℕ) : Prop :=
  t.head.natAbs ≤ N ∧ ∀ p∈t.cells,p.1.natAbs ≤ N
def ConfigPositionsBounded (M : OracleMachine) (c : MachineConfig M) (N : ℕ) : Prop :=
  ∀ j,TapePositionsBounded (c.tapes j) N
lemma tape_positions_bound_mono {a : ℕ} (t : Tape a) {N K : ℕ}
    (h : TapePositionsBounded t N) (hNK : N ≤ K) : TapePositionsBounded t K :=
  ⟨h.1.trans hNK,fun p hp=>(h.2 p hp).trans hNK⟩
lemma tape_input_positions_bounded {a : ℕ} (w : Word) :
    TapePositionsBounded (Tape.input (a:=a) w) w.length := by
  refine ⟨by simp [Tape.input],?_⟩
  intro p hp
  obtain ⟨⟨b,i⟩,hi,rfl⟩:=List.mem_map.mp hp
  have hGet : w[i]?=some b:=List.mk_mem_zipIdx_iff_getElem?.mp hi
  have hI : i < w.length:=by
    by_contra hNot
    rw [List.getElem?_eq_none (by omega : w.length ≤ i)] at hGet
    cases hGet
  simpa only [Int.natAbs_natCast] using Nat.succ_le_of_lt hI
lemma tape_step_positions_bounded {a : ℕ} (t : Tape a) (N : ℕ)
    (h : TapePositionsBounded t N) (s : TapeSymbol a) (m : Move) :
    TapePositionsBounded (t.step s m) (N+1) := by
  constructor
  · change (t.head+(match m with | .left=>(-1 : ℤ) | .stay=>0 | .right=>1)).natAbs ≤ N+1
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add h.1
    cases m <;> decide
  · intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · subst p
      exact h.1.trans (Nat.le_succ N)
    · exact (h.2 p hp).trans (Nat.le_succ N)
lemma machine_initial_positions_bounded (M : OracleMachine) (x w : Word) :
    ConfigPositionsBounded M (initialConfig M x w) (x.length+w.length) := by
  intro j
  unfold initialConfig
  dsimp only
  split
  · exact tape_positions_bound_mono _ (tape_input_positions_bounded x) (Nat.le_add_right _ _)
  · split
    · exact tape_positions_bound_mono _ (tape_input_positions_bounded w) (Nat.le_add_left _ _)
    · exact ⟨by simp,by simp⟩
lemma machine_step_positions_bounded (M : OracleMachine) (A : Language) (c : MachineConfig M)
    (N : ℕ) (h : ConfigPositionsBounded M c N) :
    ConfigPositionsBounded M (machineStep M A c) (N+1) := by
  classical
  unfold machineStep
  split
  · intro j
    exact tape_positions_bound_mono _ (h j) (Nat.le_succ N)
  · cases ht : M.transition c.state (fun j=>(c.tapes j).read (c.tapes j).head) with
    | step next write move=>
      intro j
      exact tape_step_positions_bounded _ N (h j) _ _
    | query yes no=>
      intro j
      exact tape_positions_bound_mono _ (h j) (Nat.le_succ N)
    | halt b=>
      intro j
      exact tape_positions_bound_mono _ (h j) (Nat.le_succ N)
lemma machine_run_positions_bounded (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    ConfigPositionsBounded M (machineRun M A x w t) (x.length+w.length+t) := by
  induction t with
  | zero=>exact machine_initial_positions_bounded M x w
  | succ t ih=>
    simpa only [machineRun_succ,Nat.add_assoc] using
      machine_step_positions_bounded M A (machineRun M A x w t) (x.length+w.length+t) ih
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
lemma tape_extent_bounded {a : ℕ} (cells : List (ℤ × TapeSymbol a)) (N m : ℕ)
    (hCells : ∀ p∈cells,p.1.natAbs ≤ N) (hm : m ≤ N+2) :
    cells.foldl (fun v p=>max v (p.1.natAbs+2)) m ≤ N+2 := by
  induction cells generalizing m with
  | nil=>exact hm
  | cons p ps ih=>
    apply ih
    · exact fun q hq=>hCells q (List.mem_cons_of_mem p hq)
    · exact max_le hm (Nat.add_le_add_right (hCells p (by simp)) 2)
lemma tape_symbol_bits_append_blank {a : ℕ} (xs ys : List (TapeSymbol a)) :
    TapeSymbol.bits (xs++(.blank::ys))=TapeSymbol.bits xs := by
  induction xs with
  | nil=>rfl
  | cons s xs ih=>cases s <;> simp [TapeSymbol.bits,ih]
lemma tape_word_range_stable {a : ℕ} (t : Tape a) (B : ℕ)
    (hB : t.cells.foldl (fun v p=>max v (p.1.natAbs+2)) 1 ≤ B) :
    TapeSymbol.bits ((List.range B).map (fun i : ℕ=>t.read ((i : ℤ)+1)))=t.word := by
  let E:=t.cells.foldl (fun v p=>max v (p.1.natAbs+2)) 1
  unfold Tape.word
  simp only [bind_pure_comp,List.map_map]
  change _=TapeSymbol.bits (List.map (fun i : ℤ=>t.read (i+1))
    (List.map (fun i : ℕ=>(i : ℤ)) (List.range E)))
  rw [List.map_map]
  have hEB : E ≤ B:=hB
  obtain ⟨k,hK⟩:=Nat.exists_eq_add_of_le hEB
  rw [hK,List.range_add,List.map_append]
  cases k with
  | zero=>simp [Function.comp_def]
  | succ k=>
    have hBlank : t.read ((E : ℤ)+1)=.blank := by
      apply tape_read_blank_of_absent
      intro p hp hPos
      have hCell:=tape_extent_cell_le t.cells 1 p hp
      have hAbs : p.1.natAbs=E+1:=by omega
      change p.1.natAbs+2 ≤ E at hCell
      omega
    simp only [List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,Nat.add_zero,hBlank]
    exact tape_symbol_bits_append_blank _ _
def logTapeWordBounded {a : ℕ} (t : LogTape a) (B : ℕ) : Word :=
  TapeSymbol.bits ((List.range B).map (fun i=>logTapeRead t (0,i+1)))
lemma log_tape_word_bounded_correct {a : ℕ} (t : LogTape a) (N B : ℕ)
    (hPositions : TapePositionsBounded (decodeLogTape t) N) (hB : N+2 ≤ B) :
    logTapeWordBounded t B=(decodeLogTape t).word := by
  have hRead : (fun i : ℕ=>logTapeRead t (0,i+1))=
      (fun i : ℕ=>(decodeLogTape t).read ((i : ℤ)+1)) := by
    funext i
    have hh:=decode_log_tape_read t (0,i+1)
    simpa [logPositionValue] using hh.symm
  unfold logTapeWordBounded
  rw [hRead]
  exact tape_word_range_stable (decodeLogTape t) B
    ((tape_extent_bounded _ N 1 hPositions.2 (by omega)).trans hB)
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def logMachineStep (M : OracleMachine) (A : Language) (c : LogConfig M) : LogConfig M :=
  logMachineStepWithBit M c (@decide (A (decodeLogTape (c.2.1 M.queryTape)).word) (Classical.propDecidable _))
noncomputable def logMachineRun (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) : LogConfig M :=
  (logMachineStep M A)^[t] (logInitialConfig M x w)
lemma decode_log_machine_step (M : OracleMachine) (A : Language) (c : LogConfig M) :
    decodeLogConfig M (logMachineStep M A c)=machineStep M A (decodeLogConfig M c) :=
  decode_log_machine_step_with_bit M A c _ rfl
lemma decode_log_machine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    decodeLogConfig M (logMachineRun M A x w t)=machineRun M A x w t := by
  induction t with
  | zero=>exact decode_log_initial_config M x w
  | succ t ih=>
    rw [logMachineRun,Function.iterate_succ_apply',decode_log_machine_step]
    change machineStep M A (decodeLogConfig M (logMachineRun M A x w t))=_
    rw [ih,machineRun_succ]
lemma log_machine_run_positions_bounded (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    ConfigPositionsBounded M (decodeLogConfig M (logMachineRun M A x w t))
      (x.length+w.length+t) := by
  rw [decode_log_machine_run]
  exact machine_run_positions_bounded M A x w t
def logActionIsQuery {q a k : ℕ} : Action q a k → Bool
  | .query _ _=>true | _=>false
def logMachineQuestion (M : OracleMachine) (B : ℕ) (c : LogConfig M) : Option Word :=
  if c.2.2.isSome then none else
    if logActionIsQuery (logTransition M c) then some (logTapeWordBounded (c.2.1 M.queryTape) B) else none
lemma log_machine_query_word_correct (M : OracleMachine) (c : LogConfig M) (N B : ℕ)
    (hPositions : ConfigPositionsBounded M (decodeLogConfig M c) N) (hB : N+2 ≤ B) :
    logTapeWordBounded (c.2.1 M.queryTape) B=(decodeLogTape (c.2.1 M.queryTape)).word :=
  log_tape_word_bounded_correct _ N B (hPositions M.queryTape) hB
lemma log_machine_step_bits_irrelevant (M : OracleMachine) (c : LogConfig M) (b b' : Bool)
    (hBit : ∀ yes no,logTransition M c=.query yes no → b=b') :
    logMachineStepWithBit M c b=logMachineStepWithBit M c b' := by
  unfold logMachineStepWithBit
  by_cases h : c.2.2.isSome
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    cases ht : logTransition M c with
    | step next write move=>rfl
    | halt answer=>rfl
    | query yes no=>rw [hBit yes no ht]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_log_read_heads (M : OracleMachine) :
    ComputableTidilyInPolyTime (logReadHeads M) (encLogConfig M)
      (encFixedTuple M.tapes (encFixedFinite (TapeSymbol M.alphabet))) := by
  apply native_fixed_tuple M.tapes (encFixedFinite (TapeSymbol M.alphabet)) (encLogConfig M) (logReadHeads M)
  have hc:=fst (encLogConfig M) (encFixedFinite (Fin M.tapes))
  have hj:=snd (encLogConfig M) (encFixedFinite (Fin M.tapes))
  have ht:=(native_fixed_tuple_lookup M.tapes (encLogTape M.alphabet) ([],(0,0))).comp
    (hc.snd'.fst'.prod hj)
  have hResult:=(native_log_tape_read M.alphabet).comp (ht.prod ht.snd')
  apply hResult.of_enc_eq
  intro p
  simp only [logReadHeads,Function.comp_apply]
lemma native_log_transition (M : OracleMachine) :
    ComputableTidilyInPolyTime (logTransition M) (encLogConfig M)
      (encFixedFinite (Action M.states M.alphabet M.tapes)) := by
  have hTransition : ComputableTidilyInPolyTime
      (fun p : Fin M.states × (Fin M.tapes → TapeSymbol M.alphabet)=>M.transition p.1 p.2)
      (encPair (encFixedFinite (Fin M.states))
        (encFixedTuple M.tapes (encFixedFinite (TapeSymbol M.alphabet))))
      (encFixedFinite (Action M.states M.alphabet M.tapes)):=of_finite _
  have hResult:=hTransition.comp ((id' (encIn:=encLogConfig M)).fst'.prod (native_log_read_heads M))
  apply hResult.of_enc_eq
  intro c
  simp only [logTransition,Function.comp_apply]
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def logActionState {q a k : ℕ} (old : Fin q) (action : Action q a k) (b : Bool) : Fin q :=
  match action with
  | .step next _ _=>next
  | .query yes no=>if b then yes else no
  | .halt _=>old
def logActionAnswer {q a k : ℕ} : Action q a k → Option Bool
  | .halt b=>some b
  | _=>none
def logActionIsStep {q a k : ℕ} : Action q a k → Bool
  | .step _ _ _=>true
  | _=>false
def logActionWrite {q a k : ℕ} (action : Action q a k) (j : Fin k) : TapeSymbol a :=
  match action with | .step _ write _=>write j | _=>.blank
def logActionMove {q a k : ℕ} (action : Action q a k) (j : Fin k) : Move :=
  match action with | .step _ _ move=>move j | _=>.stay
lemma log_action_parts (M : OracleMachine) (c : LogConfig M) (b : Bool)
    (a : Action M.states M.alphabet M.tapes) :
    (match a with
      | .step next write move=>(next,((fun j=>logTapeStep (c.2.1 j) (write j) (move j)),none))
      | .query yes no=>(if b then yes else no,(c.2.1,none))
      | .halt answer=>(c.1,(c.2.1,some answer)))=
    (logActionState c.1 a b,
      ((if logActionIsStep a then
        (fun j=>logTapeStep (c.2.1 j) (logActionWrite a j) (logActionMove a j)) else c.2.1),
        logActionAnswer a)) := by
  cases a <;> rfl
lemma native_log_machine_step_with_bit (M : OracleMachine) :
    ComputableTidilyInPolyTime (fun p : LogConfig M × Bool=>logMachineStepWithBit M p.1 p.2)
      (encPair (encLogConfig M) encBool) (encLogConfig M) := by
  let encI:=encPair (encLogConfig M) encBool
  let encA:=encFixedFinite (Action M.states M.alphabet M.tapes)
  have hi:=id' (encIn:=encI)
  have hc:=hi.fst'
  have ha:=(native_log_transition M).comp hc
  have hState : ComputableTidilyInPolyTime
      (fun p : Fin M.states × (Action M.states M.alphabet M.tapes × Bool)=>logActionState p.1 p.2.1 p.2.2)
      (encPair (encFixedFinite (Fin M.states)) (encPair encA encBool))
      (encFixedFinite (Fin M.states)):=of_finite _
  have hStateNew:=hState.comp (hc.fst'.prod (ha.prod hi.snd'))
  have hAnswer : ComputableTidilyInPolyTime (@logActionAnswer M.states M.alphabet M.tapes) encA (encOption encBool):=
    of_finite _
  have hIsStep : ComputableTidilyInPolyTime (@logActionIsStep M.states M.alphabet M.tapes) encA encBool:=
    of_finite _
  have hWrite : ComputableTidilyInPolyTime
      (fun p : Action M.states M.alphabet M.tapes × Fin M.tapes=>logActionWrite p.1 p.2)
      (encPair encA (encFixedFinite (Fin M.tapes))) (encFixedFinite (TapeSymbol M.alphabet)):=of_finite _
  have hMove : ComputableTidilyInPolyTime
      (fun p : Action M.states M.alphabet M.tapes × Fin M.tapes=>logActionMove p.1 p.2)
      (encPair encA (encFixedFinite (Fin M.tapes))) (encFixedFinite Move):=of_finite _
  have hTapeUpdate : ComputableTidilyInPolyTime
      (fun p : (LogConfig M × Bool) × Fin M.tapes=>
        logTapeStep (p.1.1.2.1 p.2) (logActionWrite (logTransition M p.1.1) p.2)
          (logActionMove (logTransition M p.1.1) p.2))
      (encPair encI (encFixedFinite (Fin M.tapes))) (encLogTape M.alphabet) := by
    have hs:=fst encI (encFixedFinite (Fin M.tapes))
    have hj:=snd encI (encFixedFinite (Fin M.tapes))
    have ht:=(native_fixed_tuple_lookup M.tapes (encLogTape M.alphabet) ([],(0,0))).comp
      ((hc.snd'.fst'.comp hs).prod hj)
    have hAction:=(ha.comp hs).prod hj
    have hResult:=(native_log_tape_step M.alphabet).comp
      (ht.prod ((hWrite.comp hAction).prod (hMove.comp hAction)))
    apply hResult.of_enc_eq
    intro p
    simp only [Function.comp_apply]
  have hTapesNew:=(hIsStep.comp ha).cond (native_fixed_tuple M.tapes (encLogTape M.alphabet) encI
    (fun p : LogConfig M × Bool=>fun j=>logTapeStep (p.1.2.1 j)
      (logActionWrite (logTransition M p.1) j) (logActionMove (logTransition M p.1) j)) hTapeUpdate) hc.snd'.fst'
  have hNew:=hStateNew.prod (hTapesNew.prod (hAnswer.comp ha))
  have hResult:=hc.snd'.snd'.optionIsSome.cond hc hNew
  apply hResult.of_enc_eq
  intro p
  unfold logMachineStepWithBit
  dsimp only [Function.comp_apply]
  exact congrArg
    (fun value : LogConfig M=>encLogConfig M (if p.1.2.2.isSome then p.1 else value))
    (log_action_parts M p.1 p.2 (logTransition M p.1))
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def fixedFiniteDecode (α : Type) [Fintype α] (fallback : α) (w : Word) : α :=
  (List.ofFn (Fintype.equivFin α).symm).getD (ofBits w) fallback
lemma native_fixed_finite_decode (α : Type) [Fintype α] (fallback : α) :
    ComputableTidilyInPolyTime (fixedFiniteDecode α fallback) encBits (encFixedFinite α) :=
  listGetD_binary (encA:=encFixedFinite α) fallback
    (const (encMid:=encList (encFixedFinite α)) (List.ofFn (Fintype.equivFin α).symm)) bitsToNat
lemma fixed_finite_decode_enc (α : Type) [Fintype α] (fallback x : α) :
    fixedFiniteDecode α fallback (encFixedFinite α x)=x := by
  unfold fixedFiniteDecode
  change (List.ofFn (Fintype.equivFin α).symm).getD
    (ofBits (Nat.bits (Fintype.equivFin α x).val)) fallback=x
  rw [ofBits,Nat.foldr_bit_bits,List.getD_eq_getElem _ _ (by simpa using (Fintype.equivFin α x).isLt),
    List.getElem_ofFn]
  exact (Fintype.equivFin α).symm_apply_apply x
noncomputable def fixedFiniteDecoder (α : Type) [Fintype α] (fallback : α) :
    Decoder (encFixedFinite α) where
  decode:=fixedFiniteDecode α fallback
  decode_enc:=fixed_finite_decode_enc α fallback
  computable:=(native_fixed_finite_decode α fallback).computableInPolyTime.exists_degree
noncomputable def fixedTupleDecode {α : Type} {encA : α ↪ Word} (D : Decoder encA)
    (k : ℕ) (fallback : α) (w : Word) : Fin k → α :=
  fun j=>(D.list.decode w).getD j.val fallback
lemma native_fixed_tuple_decode {α : Type} {encA : α ↪ Word} (D : Decoder encA)
    (k : ℕ) (fallback : α) :
    ComputableTidilyInPolyTime (fixedTupleDecode D k fallback) encBits (encFixedTuple k encA) := by
  apply native_fixed_tuple k encA encBits
  have hList:=D.list.computableInPolyTime.tidy.comp (fst encBits (encFixedFinite (Fin k)))
  have hIndex : ComputableTidilyInPolyTime (fun i : Fin k=>i.val) (encFixedFinite (Fin k)) encNat:=
    of_finite _
  exact listGetD_binary fallback hList (hIndex.comp (snd encBits (encFixedFinite (Fin k))))
lemma fixed_tuple_decode_enc {α : Type} {encA : α ↪ Word} (D : Decoder encA)
    (k : ℕ) (fallback : α) (f : Fin k → α) :
    fixedTupleDecode D k fallback (encFixedTuple k encA f)=f := by
  funext j
  change (D.list.decode (encList encA (List.ofFn f))).getD j.val fallback=f j
  rw [D.list.decode_enc,List.getD_eq_getElem _ _ (by simpa using j.isLt),List.getElem_ofFn]
noncomputable def fixedTupleDecoder {α : Type} {encA : α ↪ Word} (D : Decoder encA)
    (k : ℕ) (fallback : α) : Decoder (encFixedTuple k encA) where
  decode:=fixedTupleDecode D k fallback
  decode_enc:=fixed_tuple_decode_enc D k fallback
  computable:=(native_fixed_tuple_decode D k fallback).computableInPolyTime.exists_degree
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def tapeSymbolBitsStep {a : ℕ} (acc : Word) : TapeSymbol a → Word
  | .bit b=>b::acc
  | _=>[]
lemma tape_symbol_bits_reverse_fold {a : ℕ} (xs : List (TapeSymbol a)) :
    xs.reverse.foldl tapeSymbolBitsStep []=TapeSymbol.bits xs := by
  rw [List.foldl_reverse]
  induction xs with
  | nil=>rfl
  | cons s xs ih=>
    change tapeSymbolBitsStep (xs.foldr (fun x y=>tapeSymbolBitsStep y x) []) s=_
    rw [ih]
    cases s <;> rfl
def tapeSymbolIsBit {a : ℕ} : TapeSymbol a → Bool
  | .bit _=>true | _=>false
def tapeSymbolBitValue {a : ℕ} : TapeSymbol a → Bool
  | .bit b=>b | _=>false
lemma tape_symbol_bits_step_parts {a : ℕ} (acc : Word) (s : TapeSymbol a) :
    tapeSymbolBitsStep acc s=
      if tapeSymbolIsBit s then tapeSymbolBitValue s::acc else [] := by
  cases s <;> rfl
lemma native_tape_symbol_bits (a : ℕ) :
    ComputableTidilyInPolyTime (@TapeSymbol.bits a) (encList (encFixedFinite (TapeSymbol a))) encBits := by
  let encS:=encFixedFinite (TapeSymbol a)
  let encI:=encList encS
  have hlist:=listReverse encS
  have hs:=snd (encPair encI encBits) encS
  have hAcc:=(fst (encPair encI encBits) encS).snd'
  have hFlag : ComputableTidilyInPolyTime
      (@tapeSymbolIsBit a) encS encBool:=of_finite _
  have hBit : ComputableTidilyInPolyTime
      (@tapeSymbolBitValue a) encS encBool:=of_finite _
  have hStep : ComputableTidilyInPolyTime
      (fun p : (List (TapeSymbol a) × Word) × TapeSymbol a=>tapeSymbolBitsStep p.1.2 p.2)
      (encPair (encPair encI encBits) encS) encBits := by
    have hResult:=(hFlag.comp hs).cond (bitsCons (hBit.comp hs) hAcc) (const (encMid:=encBits) [])
    apply hResult.of_enc_eq
    intro p
    dsimp only [Function.comp_apply]
    exact congrArg encBits (tape_symbol_bits_step_parts p.1.2 p.2)
  have hFold : ComputableTidilyInPolyTime
      (fun xs : List (TapeSymbol a)=>xs.reverse.foldl tapeSymbolBitsStep []) encI encBits := by
    apply foldlWithInput_of_bounded_growth (growth:=fun _ : List (TapeSymbol a)=>1)
      (const (encMid:=encBits) []) ⟨hlist,hStep,inferInstance,inferInstance⟩
    refine ⟨PolyBounded.of_forall_le 1 0 (by intro xs;simp),?_⟩
    intro xs acc s _
    cases s <;> simp [tapeSymbolBitsStep]
  apply hFold.of_enc_eq
  intro xs
  exact congrArg encBits (tape_symbol_bits_reverse_fold xs).symm
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_log_tape_word_bounded (a : ℕ) :
    ComputableTidilyInPolyTime (fun p : ℕ × LogTape a=>logTapeWordBounded p.2 p.1)
      (encPair encUnary (encLogTape a)) encBits := by
  let encI:=encPair encUnary (encLogTape a)
  have hRange:=native_bounded_sum_range.comp (fst encUnary (encLogTape a))
  have hs:=fst encI encNat
  have hj:=snd encI encNat
  have hRead:=(native_log_tape_read a).comp
    (hs.snd'.prod ((const 0).prod (binary_add' hj (const 1))))
  have hRead' : ComputableTidilyInPolyTime
      (fun p : (ℕ × LogTape a) × ℕ=>logTapeRead p.1.2 (0,p.2+1))
      (encPair encI encNat) (encFixedFinite (TapeSymbol a)) := by
    apply hRead.of_enc_eq
    intro p
    simp only [Function.comp_apply]
  have hList:=mapWithInput
    (f:=fun (p : ℕ × LogTape a) (i : ℕ)=>logTapeRead p.2 (0,i+1)) hRange hRead' 
  have hResult:=(native_tape_symbol_bits a).comp hList
  apply hResult.of_enc_eq
  intro p
  simp only [logTapeWordBounded,Function.comp_apply]
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def logTapeDecoder (a : ℕ) : Decoder (encLogTape a) :=
  Decoder.pair (Decoder.list (Decoder.pair (Decoder.pair Decoder.nat Decoder.nat)
    (fixedFiniteDecoder (TapeSymbol a) .blank))) (Decoder.pair Decoder.nat Decoder.nat)
noncomputable def logConfigDecoder (M : OracleMachine) : Decoder (encLogConfig M) :=
  Decoder.pair (fixedFiniteDecoder (Fin M.states) M.initial)
    (Decoder.pair (fixedTupleDecoder (logTapeDecoder M.alphabet) M.tapes ([],(0,0)))
      (Decoder.option Decoder.bool))
lemma log_config_decode_encode (M : OracleMachine) (c : LogConfig M) :
    (logConfigDecoder M).decode (encLogConfig M c)=c:=
  (logConfigDecoder M).decode_enc c
lemma native_log_config_decode (M : OracleMachine) :
    ComputableTidilyInPolyTime (logConfigDecoder M).decode encBits (encLogConfig M):=
  (logConfigDecoder M).computableInPolyTime.tidy
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma log_tape_input_cells_range (a : ℕ) (w : Word) :
    (List.range w.length).map (fun i=>(((0,i+1) : LogPosition),TapeSymbol.bit (a:=a) (w.getD i false)))=
      (logTapeInput (a:=a) w).1 := by
  apply List.ext_getElem
  · simp [logTapeInput]
  · intro i hi hj
    have hI : i < w.length:=by simpa using hi
    simp only [List.getElem_map,List.getElem_range,logTapeInput,List.getElem_zipIdx,Nat.zero_add]
    rw [List.getD_eq_getElem _ _ hI]
lemma native_log_tape_input (a : ℕ) :
    ComputableTidilyInPolyTime (@logTapeInput a) encBits (encLogTape a) := by
  have hRange:=native_bounded_sum_range.comp length_bits
  have hw:=fst encBits encNat
  have hi:=snd encBits encNat
  have hGet:=listGetD_binary (encA:=encBool) (encL:=encBits) false hw hi
  have hBit : ComputableTidilyInPolyTime (@TapeSymbol.bit a) encBool (encFixedFinite (TapeSymbol a)):=of_finite _
  have hCell : ComputableTidilyInPolyTime
      (fun p : Word × ℕ=>(((0,p.2+1) : LogPosition),TapeSymbol.bit (a:=a) (p.1.getD p.2 false)))
      (encPair encBits encNat) (encPair (encPair encNat encNat) (encFixedFinite (TapeSymbol a))) :=
    ((const (encMid:=encNat) 0).prod (binary_add' hi (const 1))).prod (hBit.comp hGet)
  have hCells:=mapWithInput
    (f:=fun (w : Word) (i : ℕ)=>(((0,i+1) : LogPosition),TapeSymbol.bit (a:=a) (w.getD i false)))
    hRange hCell
  have hResult:=hCells.prod (const (encMid:=encPair encNat encNat) (0,0))
  apply hResult.of_enc_eq
  intro w
  exact congrArg (encLogTape a)
    (congrArg (fun cells : List (LogPosition × TapeSymbol a)=>(cells,((0,0) : LogPosition)))
      (log_tape_input_cells_range a w).symm)
lemma native_log_initial_config (M : OracleMachine) :
    ComputableTidilyInPolyTime (fun p : Word × Word=>logInitialConfig M p.1 p.2)
      (encPair encBits encBits) (encLogConfig M) := by
  let encI:=encPair encBits encBits
  have hTapes : ComputableTidilyInPolyTime
      (fun p : Word × Word=>fun j : Fin M.tapes=>
        if j=M.inputTape then logTapeInput (a:=M.alphabet) p.1 else
          if j=M.randomTape then logTapeInput (a:=M.alphabet) p.2 else ([],(0,0)))
      encI (encFixedTuple M.tapes (encLogTape M.alphabet)) := by
    apply native_fixed_tuple M.tapes (encLogTape M.alphabet) encI
    have hs:=fst encI (encFixedFinite (Fin M.tapes))
    have hj:=snd encI (encFixedFinite (Fin M.tapes))
    have hInput : ComputableTidilyInPolyTime (fun j : Fin M.tapes=>decide (j=M.inputTape))
        (encFixedFinite (Fin M.tapes)) encBool:=of_finite _
    have hRandom : ComputableTidilyInPolyTime (fun j : Fin M.tapes=>decide (j=M.randomTape))
        (encFixedFinite (Fin M.tapes)) encBool:=of_finite _
    have hResult:=(hInput.comp hj).cond ((native_log_tape_input M.alphabet).comp hs.fst')
      ((hRandom.comp hj).cond ((native_log_tape_input M.alphabet).comp hs.snd') (const ([],(0,0))))
    apply hResult.of_enc_eq
    intro p
    simp only [Function.comp_apply,decide_eq_true_eq]
  have hResult:=(const (encMid:=encFixedFinite (Fin M.states)) M.initial).prod (hTapes.prod (const (encMid:=encOption encBool) none))
  apply hResult.of_enc_eq
  intro p
  simp only [logInitialConfig,Function.comp_apply]
  rfl
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_log_machine_question (M : OracleMachine) :
    ComputableTidilyInPolyTime (fun p : ℕ × LogConfig M=>logMachineQuestion M p.1 p.2)
      (encPair encUnary (encLogConfig M)) (encOption encBits) := by
  have hi:=id' (encIn:=encPair encUnary (encLogConfig M))
  have hc:=hi.snd'
  have hQT:=(native_fixed_tuple_lookup M.tapes (encLogTape M.alphabet) ([],(0,0))).comp
    (hc.snd'.fst'.prod (const M.queryTape))
  have hWord:=(native_log_tape_word_bounded M.alphabet).comp (hi.fst'.prod hQT)
  have hSome:=(optionSome encBits).comp hWord
  have hAction:=(native_log_transition M).comp hc
  have hQuery : ComputableTidilyInPolyTime (@logActionIsQuery M.states M.alphabet M.tapes)
      (encFixedFinite (Action M.states M.alphabet M.tapes)) encBool:=of_finite _
  have hResult:=hc.snd'.snd'.optionIsSome.cond (const (encMid:=encOption encBits) none)
    ((hQuery.comp hAction).cond hSome (const (encMid:=encOption encBits) none))
  apply hResult.of_enc_eq
  intro p
  simp only [logMachineQuestion,Function.comp_apply]
end APSCounting893.Main
end Component_18

section Component_19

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
end Component_19

section Component_20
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
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev LogStepRecord (M : OracleMachine):=ℕ × (LogConfig M × (Bool × LogConfig M))
noncomputable def encLogStepRecord (M : OracleMachine) : LogStepRecord M ↪ Word :=
  encPair encUnary (encPair (encLogConfig M) (encPair encBool (encLogConfig M)))
noncomputable def logStepVerificationQuery (M : OracleMachine) (p : LogStepRecord M) : Word :=
  if encLogConfig M (logMachineStepWithBit M p.2.1 p.2.2.1)=encLogConfig M p.2.2.2 then
    (logMachineQuestion M p.1 p.2.1).elim [true,true] (fun q=>false::(!p.2.2.1)::q)
  else [true,false]
lemma native_log_step_verification_query (M : OracleMachine) :
    ComputableTidilyInPolyTime (logStepVerificationQuery M) (encLogStepRecord M) encBits := by
  have hi:=id' (encIn:=encLogStepRecord M)
  have hc:=hi.snd'.fst'
  have hb:=hi.snd'.snd'.fst'
  have hn:=hi.snd'.snd'.snd'
  have hStep:=(native_log_machine_step_with_bit M).comp (hc.prod hb)
  have hEq:=decide_eq' hStep.encoded hn.encoded
  have hQuestion:=(native_log_machine_question M).comp (hi.fst'.prod hc)
  have hs:=fst (encLogStepRecord M) encBits
  have hq:=snd (encLogStepRecord M) encBits
  have hBody:=bitsCons (const false) (bitsCons (bool_not.comp (hb.comp hs)) hq)
  have hOracle:=optionElimWithInput
    (body:=fun (p : LogStepRecord M) (q : Word)=>false::(!p.2.2.1)::q)
    hQuestion (const [true,true]) hBody
  have hResult:=ite_decide hEq hOracle (const [true,false])
  apply hResult.of_enc_eq
  intro p
  simp only [logStepVerificationQuery,Function.comp_apply]
lemma tagged_signed_query (A : Language) (b : Bool) (q : Word) :
    taggedOracle A (false::(!b)::q) ↔ if b then A q else ¬A q := by
  cases b <;> rfl
lemma log_step_verification_query_iff (M : OracleMachine) (A : Language) (p : LogStepRecord M) :
    taggedOracle A (logStepVerificationQuery M p) ↔
      encLogConfig M (logMachineStepWithBit M p.2.1 p.2.2.1)=encLogConfig M p.2.2.2 ∧
      (match logMachineQuestion M p.1 p.2.1 with
        | none=>True | some q=>if p.2.2.1 then A q else ¬A q) := by
  classical
  unfold logStepVerificationQuery
  by_cases hEq : encLogConfig M (logMachineStepWithBit M p.2.1 p.2.2.1)=encLogConfig M p.2.2.2
  · rw [if_pos hEq]
    cases hQ : logMachineQuestion M p.1 p.2.1 with
    | none=>simp only [Option.elim_none,taggedOracle,hEq,and_true,true_and]
    | some q=>simpa only [Option.elim_some,hEq,true_and] using tagged_signed_query A p.2.2.1 q
  · simp only [if_neg hEq,taggedOracle,Bool.false_eq_true,hEq,false_and,if_false]
lemma log_machine_question_some (M : OracleMachine) (B : ℕ) (c : LogConfig M) (q : Word)
    (h : logMachineQuestion M B c=some q) :
    q=logTapeWordBounded (c.2.1 M.queryTape) B := by
  unfold logMachineQuestion at h
  split at h
  · cases h
  · split at h
    · exact (Option.some.inj h).symm
    · cases h
lemma boolean_answer_eq_decide (b : Bool) (P : Prop) [Decidable P]
    (h : if b then P else ¬P) : b=decide P := by
  cases b <;> simp_all
lemma log_step_verification_sound (M : OracleMachine) (A : Language) (p : LogStepRecord M)
    (N : ℕ) (hPositions : ConfigPositionsBounded M (decodeLogConfig M p.2.1) N)
    (hBound : N+2 ≤ p.1)
    (hCheck : taggedOracle A (logStepVerificationQuery M p)) :
    p.2.2.2=logMachineStep M A p.2.1 := by
  classical
  obtain ⟨hStep,hOracle⟩:=(log_step_verification_query_iff M A p).mp hCheck
  have hEq:= (encLogConfig M).injective hStep
  refine hEq.symm.trans ?_
  by_cases hHalted : p.2.1.2.2.isSome
  · simp only [logMachineStep,logMachineStepWithBit,hHalted,if_pos]
  · apply log_machine_step_bits_irrelevant
    intro yes no hAction
    have hQ : logMachineQuestion M p.1 p.2.1=
        some (logTapeWordBounded (p.2.1.2.1 M.queryTape) p.1) := by
      simp only [logMachineQuestion,hHalted,if_neg,hAction,logActionIsQuery,if_true,Bool.false_eq_true,if_false]
    rw [hQ] at hOracle
    have hWord:=log_machine_query_word_correct M p.2.1 N p.1 hPositions hBound
    rw [hWord] at hOracle
    exact boolean_answer_eq_decide p.2.2.1 _ hOracle
lemma log_step_verification_complete (M : OracleMachine) (A : Language) (p : LogStepRecord M)
    (N : ℕ) (hPositions : ConfigPositionsBounded M (decodeLogConfig M p.2.1) N)
    (hBound : N+2 ≤ p.1)
    (hBit : p.2.2.1=@decide (A (decodeLogTape (p.2.1.2.1 M.queryTape)).word) (Classical.propDecidable _))
    (hNext : p.2.2.2=logMachineStep M A p.2.1) :
    taggedOracle A (logStepVerificationQuery M p) := by
  classical
  apply (log_step_verification_query_iff M A p).mpr
  constructor
  · rw [hNext,logMachineStep,←hBit]
  · cases hQ : logMachineQuestion M p.1 p.2.1 with
    | none=>trivial
    | some q=>
      have hWord:=log_machine_question_some M p.1 p.2.1 q hQ
      rw [log_machine_query_word_correct M p.2.1 N p.1 hPositions hBound] at hWord
      rw [hWord,hBit]
      by_cases hA : A (decodeLogTape (p.2.1.2.1 M.queryTape)).word <;> simp [hA]
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev LogHistory (M : OracleMachine):=List (LogConfig M × Bool) × LogConfig M
noncomputable def encLogHistory (M : OracleMachine) : LogHistory M ↪ Word :=
  encPair (encList (encPair (encLogConfig M) encBool)) (encLogConfig M)
noncomputable def logHistoryDecoder (M : OracleMachine) : Decoder (encLogHistory M) :=
  Decoder.pair (Decoder.list (Decoder.pair (logConfigDecoder M) Decoder.bool)) (logConfigDecoder M)
def logHistoryEntry (M : OracleMachine) (H : LogHistory M) (i : ℕ) : LogConfig M × Bool :=
  (H.1[i]?).getD (H.2,false)
lemma log_history_entry_of_lt (M : OracleMachine) (H : LogHistory M) (i : ℕ) (hi : i < H.1.length) :
    logHistoryEntry M H i=H.1[i] := by
  simp only [logHistoryEntry,List.getElem?_eq_getElem hi,Option.getD_some]
lemma log_history_entry_of_le (M : OracleMachine) (H : LogHistory M) (i : ℕ) (hi : H.1.length ≤ i) :
    logHistoryEntry M H i=(H.2,false) := by
  simp only [logHistoryEntry,List.getElem?_eq_none hi,Option.getD_none]
abbrev LogHistoryInput (M : OracleMachine):=ℕ × ((Word × Word) × LogHistory M)
noncomputable def encLogHistoryInput (M : OracleMachine) : LogHistoryInput M ↪ Word :=
  encPair encUnary (encPair (encPair encBits encBits) (encLogHistory M))
noncomputable def logHistoryHeader (M : OracleMachine) (p : LogHistoryInput M) : Bool :=
  decide (p.2.2.1.length=p.1) &&
    (decide (encLogConfig M (logHistoryEntry M p.2.2 0).1=
      encLogConfig M (logInitialConfig M p.2.1.1 p.2.1.2)) &&
      decide (p.2.2.2.2.2=some true))
def logHistoryQueryBound (M : OracleMachine) (p : LogHistoryInput M) : ℕ :=
  p.1+p.2.1.1.length+p.2.1.2.length+2
noncomputable def logHistoryStepQuery (M : OracleMachine) (p : LogHistoryInput M × ℕ) : Word :=
  if logHistoryHeader M p.1 then
    if p.2 < p.1.1 then
      logStepVerificationQuery M (logHistoryQueryBound M p.1,
        ((logHistoryEntry M p.1.2.2 p.2).1,
          ((logHistoryEntry M p.1.2.2 p.2).2,(logHistoryEntry M p.1.2.2 (p.2+1)).1)))
    else [true,true]
  else [true,false]
noncomputable def canonicalLogHistory (M : OracleMachine) (A : Language) (x w : Word) (T : ℕ) :
    LogHistory M :=
  ((List.range T).map (fun i=>(logMachineRun M A x w i,
    @decide (A (decodeLogTape ((logMachineRun M A x w i).2.1 M.queryTape)).word) (Classical.propDecidable _))),
    logMachineRun M A x w T)
lemma canonical_log_history_length (M : OracleMachine) (A : Language) (x w : Word) (T : ℕ) :
    (canonicalLogHistory M A x w T).1.length=T := by
  simp only [canonicalLogHistory,List.length_map,List.length_range]
lemma canonical_log_history_entry (M : OracleMachine) (A : Language) (x w : Word) (T i : ℕ)
    (hi : i < T) :
    logHistoryEntry M (canonicalLogHistory M A x w T) i=
      (logMachineRun M A x w i,
        @decide (A (decodeLogTape ((logMachineRun M A x w i).2.1 M.queryTape)).word) (Classical.propDecidable _)) := by
  rw [log_history_entry_of_lt M _ i (by simpa only [canonical_log_history_length] using hi)]
  change ((List.range T).map (fun j=>(logMachineRun M A x w j,
    @decide (A (decodeLogTape ((logMachineRun M A x w j).2.1 M.queryTape)).word) (Classical.propDecidable _))))[i]'(by simpa using hi)=_
  rw [List.getElem_map]
  exact congrArg (fun j=>(logMachineRun M A x w j,
    @decide (A (decodeLogTape ((logMachineRun M A x w j).2.1 M.queryTape)).word) (Classical.propDecidable _)))
    (List.getElem_range (by simpa using hi))
lemma canonical_log_history_state (M : OracleMachine) (A : Language) (x w : Word) (T i : ℕ)
    (hi : i ≤ T) :
    (logHistoryEntry M (canonicalLogHistory M A x w T) i).1=logMachineRun M A x w i := by
  by_cases h : i < T
  · rw [canonical_log_history_entry M A x w T i h]
  · have he : i=T:=by omega
    subst i
    rw [log_history_entry_of_le M _ T (by rw [canonical_log_history_length])]
    rfl
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_log_history_entry (M : OracleMachine) :
    ComputableTidilyInPolyTime (fun p : LogHistory M × ℕ=>logHistoryEntry M p.1 p.2)
      (encPair (encLogHistory M) encNat) (encPair (encLogConfig M) encBool) := by
  let encI:=encPair (encLogHistory M) encNat
  let encE:=encPair (encLogConfig M) encBool
  have hH:=fst (encLogHistory M) encNat
  have hI:=snd (encLogHistory M) encNat
  have hGet:=native_getElem_binary encE encI (fun p : LogHistory M × ℕ=>p.1.1)
    (fun p=>p.2) (logInitialConfig M [] [],false) hH.fst' hI
  have hResult:=optionGetDWithInput hGet (hH.snd'.prod (const (encMid:=encBool) false))
  apply hResult.of_enc_eq
  intro p
  simp only [logHistoryEntry,Function.comp_apply]
  rfl
lemma native_log_history_header (M : OracleMachine) :
    ComputableTidilyInPolyTime (logHistoryHeader M) (encLogHistoryInput M) encBool := by
  have hi:=id' (encIn:=encLogHistoryInput M)
  have hH:=hi.snd'.snd'
  have hLength:=(length_list (encPair (encLogConfig M) encBool)).comp hH.fst'
  have hEntry:=(native_log_history_entry M).comp (hH.prod (const 0))
  have hInitial:=(native_log_initial_config M).comp hi.snd'.fst'
  have hFirst:=decide_eq' hEntry.fst'.encoded hInitial.encoded
  have hFinal:=decide_eq' hH.snd'.snd'.snd' (const (some true))
  have hResult:=bool_and' (decide_eq' hLength hi.fst') (bool_and' hFirst hFinal)
  apply hResult.of_enc_eq
  intro p
  simp only [logHistoryHeader,Function.comp_apply]
lemma native_log_history_query_bound (M : OracleMachine) :
    ComputableTidilyInPolyTime (logHistoryQueryBound M) (encLogHistoryInput M) encUnary := by
  have hi:=id' (encIn:=encLogHistoryInput M)
  have hX:=length_bits.comp hi.snd'.fst'.fst'
  have hW:=length_bits.comp hi.snd'.fst'.snd'
  exact unary_add.comp ((unary_add.comp ((unary_add.comp (hi.fst'.prod hX)).prod hW)).prod (const 2))
lemma native_log_history_step_query (M : OracleMachine) :
    ComputableTidilyInPolyTime (logHistoryStepQuery M) (encPair (encLogHistoryInput M) encNat) encBits := by
  have hs:=fst (encLogHistoryInput M) encNat
  have hi:=snd (encLogHistoryInput M) encNat
  have hEntry:=(native_log_history_entry M).comp (hs.snd'.snd'.prod hi)
  have hNext:=(native_log_history_entry M).comp (hs.snd'.snd'.prod (binary_add' hi (const 1)))
  have hRecord:=((native_log_history_query_bound M).comp hs).prod
    (hEntry.fst'.prod (hEntry.snd'.prod hNext.fst'))
  have hCheck:=(native_log_step_verification_query M).comp hRecord
  have hTime:=binary_lt' hi (unary_to_binary.comp hs.fst')
  have hResult:=((native_log_history_header M).comp hs).cond
    (ite_decide hTime hCheck (const [true,true])) (const [true,false])
  apply hResult.of_enc_eq
  intro p
  simp only [logHistoryStepQuery,Function.comp_apply]
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
def LogTapeCoordinatesBounded {a : ℕ} (t : LogTape a) (N : ℕ) : Prop :=
  t.1.length ≤ N ∧ t.2.1 ≤ N ∧ t.2.2 ≤ N ∧
    ∀ p∈t.1,p.1.1 ≤ N ∧ p.1.2 ≤ N
def LogConfigCoordinatesBounded (M : OracleMachine) (c : LogConfig M) (N : ℕ) : Prop :=
  ∀ j,LogTapeCoordinatesBounded (c.2.1 j) N
lemma log_tape_coordinate_bound_mono {a : ℕ} (t : LogTape a) {N K : ℕ}
    (h : LogTapeCoordinatesBounded t N) (hNK : N ≤ K) : LogTapeCoordinatesBounded t K :=
  ⟨h.1.trans hNK,h.2.1.trans hNK,h.2.2.1.trans hNK,
    fun p hp=>⟨(h.2.2.2 p hp).1.trans hNK,(h.2.2.2 p hp).2.trans hNK⟩⟩
lemma log_input_coordinates_bounded {a : ℕ} (w : Word) :
    LogTapeCoordinatesBounded (logTapeInput (a:=a) w) w.length := by
  refine ⟨by simp [logTapeInput],by simp [logTapeInput],by simp [logTapeInput],?_⟩
  intro p hp
  obtain ⟨⟨b,i⟩,hi,rfl⟩:=List.mem_map.mp hp
  have hGet : w[i]?=some b:=List.mk_mem_zipIdx_iff_getElem?.mp hi
  have hI : i < w.length:=by
    by_contra hn
    rw [List.getElem?_eq_none (by omega : w.length ≤ i)] at hGet
    cases hGet
  exact ⟨Nat.zero_le _,Nat.succ_le_of_lt hI⟩
lemma log_step_coordinates_bounded {a : ℕ} (t : LogTape a) (N : ℕ)
    (h : LogTapeCoordinatesBounded t N) (s : TapeSymbol a) (m : Move) :
    LogTapeCoordinatesBounded (logTapeStep t s m) (N+1) := by
  have hL:=h.2.1
  have hR:=h.2.2.1
  refine ⟨by simpa only [logTapeStep,List.length_cons] using Nat.add_le_add_right h.1 1,?_,?_,?_⟩
  · cases m <;> simp only [logTapeStep,logPositionMove] <;> omega
  · cases m <;> simp only [logTapeStep,logPositionMove] <;> omega
  · intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · subst p
      exact ⟨h.2.1.trans (Nat.le_succ N),h.2.2.1.trans (Nat.le_succ N)⟩
    · exact ⟨(h.2.2.2 p hp).1.trans (Nat.le_succ N),(h.2.2.2 p hp).2.trans (Nat.le_succ N)⟩
lemma log_initial_coordinates_bounded (M : OracleMachine) (x w : Word) :
    LogConfigCoordinatesBounded M (logInitialConfig M x w) (x.length+w.length) := by
  intro j
  change LogTapeCoordinatesBounded
    (if j=M.inputTape then logTapeInput x else if j=M.randomTape then logTapeInput w else ([],(0,0))) _
  split
  · exact log_tape_coordinate_bound_mono _ (log_input_coordinates_bounded x) (Nat.le_add_right _ _)
  · split
    · exact log_tape_coordinate_bound_mono _ (log_input_coordinates_bounded w) (Nat.le_add_left _ _)
    · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,by simp⟩
lemma log_machine_step_coordinates_bounded (M : OracleMachine) (c : LogConfig M) (b : Bool)
    (N : ℕ) (h : LogConfigCoordinatesBounded M c N) :
    LogConfigCoordinatesBounded M (logMachineStepWithBit M c b) (N+1) := by
  unfold logMachineStepWithBit
  split
  · intro j
    exact log_tape_coordinate_bound_mono _ (h j) (Nat.le_succ N)
  · cases ht : logTransition M c with
    | step next write move=>
      intro j
      exact log_step_coordinates_bounded _ N (h j) _ _
    | query yes no=>
      intro j
      exact log_tape_coordinate_bound_mono _ (h j) (Nat.le_succ N)
    | halt answer=>
      intro j
      exact log_tape_coordinate_bound_mono _ (h j) (Nat.le_succ N)
lemma log_machine_run_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    logMachineRun M A x w (t+1)=logMachineStep M A (logMachineRun M A x w t) :=
  Function.iterate_succ_apply' _ _ _
lemma log_machine_run_coordinates_bounded (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    LogConfigCoordinatesBounded M (logMachineRun M A x w t) (x.length+w.length+t) := by
  induction t with
  | zero=>exact log_initial_coordinates_bounded M x w
  | succ t ih=>
    rw [log_machine_run_succ]
    exact log_machine_step_coordinates_bounded M _ _ _ ih
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma log_history_header_iff (M : OracleMachine) (p : LogHistoryInput M) :
    logHistoryHeader M p=true ↔
      p.2.2.1.length=p.1 ∧
      (logHistoryEntry M p.2.2 0).1=logInitialConfig M p.2.1.1 p.2.1.2 ∧
      p.2.2.2.2.2=some true := by
  simp only [logHistoryHeader,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨hLen,hFirst,hLast⟩
    exact ⟨hLen,(encLogConfig M).injective hFirst,hLast⟩
  · rintro ⟨hLen,hFirst,hLast⟩
    exact ⟨hLen,congrArg (encLogConfig M) hFirst,hLast⟩
lemma log_history_step_query_iff (M : OracleMachine) (A : Language)
    (p : LogHistoryInput M) (i : ℕ) :
    taggedOracle A (logHistoryStepQuery M (p,i)) ↔
      logHistoryHeader M p=true ∧
      (i < p.1 → taggedOracle A (logStepVerificationQuery M (logHistoryQueryBound M p,
        ((logHistoryEntry M p.2.2 i).1,
          ((logHistoryEntry M p.2.2 i).2,(logHistoryEntry M p.2.2 (i+1)).1))))) := by
  classical
  unfold logHistoryStepQuery
  by_cases hHeader : logHistoryHeader M p=true
  · rw [if_pos hHeader]
    by_cases hi : i < p.1
    · simp only [if_pos hi,hHeader,true_and,hi,forall_const,if_true]
    · simp only [if_neg hi,taggedOracle,hHeader,true_and,hi,false_implies,true_iff,if_false]
  · simp only [if_neg hHeader,taggedOracle,hHeader,false_and,Bool.false_eq_true,if_false]
lemma log_history_sound (M : OracleMachine) (A : Language) (T : ℕ) (x w : Word)
    (H : LogHistory M)
    (hHeader : logHistoryHeader M (T,((x,w),H))=true)
    (hSteps : ∀ i,i < T → taggedOracle A (logHistoryStepQuery M ((T,((x,w),H)),i))) :
    (machineRun M A x w T).answer=some true := by
  obtain ⟨hLen,hFirst,hLast⟩:=(log_history_header_iff M _).mp hHeader
  have hStates : ∀ i,i ≤ T → (logHistoryEntry M H i).1=logMachineRun M A x w i := by
    intro i
    induction i with
    | zero=>
      intro _
      exact hFirst
    | succ i ih=>
      intro hiT
      have hi : i < T:=by omega
      have hPrev:=ih (Nat.le_of_lt hi)
      have hChecked:=((log_history_step_query_iff M A (T,((x,w),H)) i).mp (hSteps i hi)).2 hi
      have hPositions : ConfigPositionsBounded M (decodeLogConfig M (logHistoryEntry M H i).1)
          (x.length+w.length+i) := by
        rw [hPrev]
        exact log_machine_run_positions_bounded M A x w i
      have hNext:=log_step_verification_sound M A
        (logHistoryQueryBound M (T,((x,w),H)),
          ((logHistoryEntry M H i).1,((logHistoryEntry M H i).2,(logHistoryEntry M H (i+1)).1)))
        (x.length+w.length+i) hPositions (by dsimp only [logHistoryQueryBound];omega) hChecked
      change (logHistoryEntry M H (i+1)).1=_
      rw [hPrev,←log_machine_run_succ] at hNext
      exact hNext
  have hEnd : (logHistoryEntry M H T).1=H.2:=by
    rw [log_history_entry_of_le M H T (by rw [hLen])]
  have hFinal : H.2=logMachineRun M A x w T:=hEnd.symm.trans (hStates T le_rfl)
  rw [←decode_log_machine_run M A x w T]
  change (logMachineRun M A x w T).2.2=some true
  rw [←hFinal]
  exact hLast
lemma canonical_log_history_complete (M : OracleMachine) (A : Language) (T : ℕ) (x w : Word)
    (hAccept : (machineRun M A x w T).answer=some true) :
    logHistoryHeader M (T,((x,w),canonicalLogHistory M A x w T))=true ∧
      ∀ i,i < T → taggedOracle A
        (logHistoryStepQuery M ((T,((x,w),canonicalLogHistory M A x w T)),i)) := by
  have hFirst : (logHistoryEntry M (canonicalLogHistory M A x w T) 0).1=logInitialConfig M x w:=
    canonical_log_history_state M A x w T 0 (Nat.zero_le T)
  have hLast : (canonicalLogHistory M A x w T).2.2.2=some true:=by
    change (decodeLogConfig M (logMachineRun M A x w T)).answer=some true
    rw [decode_log_machine_run]
    exact hAccept
  have hHeader : logHistoryHeader M (T,((x,w),canonicalLogHistory M A x w T))=true :=
    (log_history_header_iff M _).mpr ⟨canonical_log_history_length M A x w T,hFirst,hLast⟩
  refine ⟨hHeader,?_⟩
  intro i hi
  apply (log_history_step_query_iff M A _ i).mpr
  refine ⟨hHeader,fun _=>?_⟩
  have hCurrent:=canonical_log_history_state M A x w T i (Nat.le_of_lt hi)
  have hNext:=canonical_log_history_state M A x w T (i+1) (Nat.succ_le_of_lt hi)
  apply log_step_verification_complete M A _ (x.length+w.length+i)
  · change ConfigPositionsBounded M
      (decodeLogConfig M (logHistoryEntry M (canonicalLogHistory M A x w T) i).1) _
    rw [hCurrent]
    exact log_machine_run_positions_bounded M A x w i
  · dsimp only [logHistoryQueryBound]
    omega
  · change (logHistoryEntry M (canonicalLogHistory M A x w T) i).2=_
    rw [canonical_log_history_entry M A x w T i hi]
  · change (logHistoryEntry M (canonicalLogHistory M A x w T) (i+1)).1=
      logMachineStep M A (logHistoryEntry M (canonicalLogHistory M A x w T) i).1
    rw [hCurrent,hNext,log_machine_run_succ]
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def fixedFiniteEncodedBound (α : Type) [Fintype α] : ℕ :=
  Finset.univ.sup (fun x : α=>(encFixedFinite α x).length)
lemma fixed_finite_encoded_length_le (α : Type) [Fintype α] (x : α) :
    (encFixedFinite α x).length ≤ fixedFiniteEncodedBound α := by
  unfold fixedFiniteEncodedBound
  exact Finset.le_sup (f:=fun y : α=>(encFixedFinite α y).length) (Finset.mem_univ x)
lemma natural_bits_length_le_self (n : ℕ) : n.bits.length ≤ n := by
  have hPow : n < 2^n:=Nat.lt_two_pow_self
  simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hPow
lemma log_position_encoded_length (p : LogPosition) (N : ℕ) (hL : p.1 ≤ N) (hR : p.2 ≤ N) :
    (encPair encNat encNat p).length ≤ 3*N+4 := by
  have hLeft:=(natural_bits_length_le_self p.1).trans hL
  have hRight:=(natural_bits_length_le_self p.2).trans hR
  simp only [length_encPair,encNat_apply]
  omega
lemma encoded_list_length_upper {α : Type} (enc : α ↪ Word) (xs : List α) (K : ℕ)
    (h : ∀ x∈xs,(enc x).length ≤ K) :
    (encList enc xs).length ≤ xs.length*(2*K+1) := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hHead:=h x (by simp)
    have hTail:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    simp only [encList_cons,List.length_append,length_frame,List.length_cons]
    nlinarith
noncomputable def logTapeSizeCoefficient (a : ℕ) : ℕ :=
  70+4*fixedFiniteEncodedBound (TapeSymbol a)
lemma log_tape_encoded_length {a : ℕ} (t : LogTape a) (N : ℕ)
    (h : LogTapeCoordinatesBounded t N) :
    (encLogTape a t).length ≤ logTapeSizeCoefficient a*(N+1)^2 := by
  let S:=fixedFiniteEncodedBound (TapeSymbol a)
  have hCell : ∀ p∈t.1,
      (encPair (encPair encNat encNat) (encFixedFinite (TapeSymbol a)) p).length ≤ 6*N+9+S := by
    intro p hp
    have hPos:=log_position_encoded_length p.1 N (h.2.2.2 p hp).1 (h.2.2.2 p hp).2
    have hSymbol:=fixed_finite_encoded_length_le (TapeSymbol a) p.2
    simp only [length_encPair] at hPos ⊢
    change _ ≤ 6*N+9+S
    omega
  have hCells:=(encoded_list_length_upper _ t.1 (6*N+9+S) hCell).trans
    (Nat.mul_le_mul_right _ h.1)
  have hHead:=log_position_encoded_length t.2 N h.2.1 h.2.2.1
  simp only [length_encPair] at hHead
  have hActual : (encLogTape a t).length ≤ 24*N^2+(41+4*S)*N+5 := by
    simp only [encLogTape,length_encPair]
    nlinarith [hCells,hHead]
  have hSq : N^2 ≤ (N+1)^2:=Nat.pow_le_pow_left (Nat.le_succ N) 2
  have hN : N ≤ (N+1)^2:=by nlinarith
  have hOne : 1 ≤ (N+1)^2:=Nat.one_le_pow _ _ (by omega)
  have h0:=Nat.mul_le_mul_left 24 hSq
  have h1:=Nat.mul_le_mul_left (41+4*S) hN
  have h2:=Nat.mul_le_mul_left 5 hOne
  change _ ≤ (70+4*S)*(N+1)^2
  nlinarith
noncomputable def logConfigSizeCoefficient (M : OracleMachine) : ℕ :=
  4*M.tapes*logTapeSizeCoefficient M.alphabet+2*M.tapes+
    2*fixedFiniteEncodedBound (Fin M.states)+4
lemma log_config_encoded_length (M : OracleMachine) (c : LogConfig M) (N : ℕ)
    (h : LogConfigCoordinatesBounded M c N) :
    (encLogConfig M c).length ≤ logConfigSizeCoefficient M*(N+1)^2 := by
  let K:=logTapeSizeCoefficient M.alphabet*(N+1)^2
  have hTuple : (encFixedTuple M.tapes (encLogTape M.alphabet) c.2.1).length ≤ M.tapes*(2*K+1) := by
    change (encList (encLogTape M.alphabet) (List.ofFn c.2.1)).length ≤ _
    have hh:=encoded_list_length_upper (encLogTape M.alphabet) (List.ofFn c.2.1) K (by
      intro t ht
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ht
      exact log_tape_encoded_length _ N (h j))
    simpa only [List.length_ofFn] using hh
  have hAnswer : (encOption encBool c.2.2).length ≤ 2:=by
    cases c.2.2 <;> simp
  have hState:=fixed_finite_encoded_length_le (Fin M.states) c.1
  have hActual : (encLogConfig M c).length ≤
      4*M.tapes*K+2*M.tapes+2*fixedFiniteEncodedBound (Fin M.states)+4 := by
    simp only [encLogConfig,length_encPair]
    nlinarith [hTuple,hAnswer,hState]
  have hPow : 1 ≤ (N+1)^2:=Nat.one_le_pow _ _ (by omega)
  have hConst:=Nat.mul_le_mul_left
    (2*M.tapes+2*fixedFiniteEncodedBound (Fin M.states)+4) hPow
  unfold logConfigSizeCoefficient
  dsimp only [K] at hActual
  nlinarith
lemma log_machine_run_encoded_length (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    (encLogConfig M (logMachineRun M A x w t)).length ≤
      logConfigSizeCoefficient M*(x.length+w.length+t+1)^2 :=
  log_config_encoded_length M _ _ (log_machine_run_coordinates_bounded M A x w t)
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def logHistorySizeCoefficient (M : OracleMachine) : ℕ :=
  9*logConfigSizeCoefficient M+11
lemma canonical_log_history_encoded_length (M : OracleMachine) (A : Language) (x w : Word) (T : ℕ) :
    (encLogHistory M (canonicalLogHistory M A x w T)).length ≤
      logHistorySizeCoefficient M*(x.length+w.length+T+1)^3 := by
  let N:=x.length+w.length+T
  let C:=logConfigSizeCoefficient M
  have hEntries : ∀ p∈(canonicalLogHistory M A x w T).1,
      (encPair (encLogConfig M) encBool p).length ≤ 2*C*(N+1)^2+2 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
    have hI : i < T:=List.mem_range.mp hi
    have hEnc:=log_machine_run_encoded_length M A x w i
    have hMono : (x.length+w.length+i+1)^2 ≤ (N+1)^2:=
      Nat.pow_le_pow_left (by dsimp only [N];omega) 2
    have hBound:=hEnc.trans (Nat.mul_le_mul_left C hMono)
    simp only [length_encPair,encBool_apply,List.length_cons,List.length_nil]
    nlinarith [hBound]
  have hBefore:=encoded_list_length_upper (encPair (encLogConfig M) encBool)
    (canonicalLogHistory M A x w T).1 (2*C*(N+1)^2+2) hEntries
  rw [canonical_log_history_length] at hBefore
  have hFinal : (encLogConfig M (canonicalLogHistory M A x w T).2).length ≤ C*(N+1)^2:=
    log_machine_run_encoded_length M A x w T
  have hActual : (encLogHistory M (canonicalLogHistory M A x w T)).length ≤
      (8*T+1)*C*(N+1)^2+10*T+1 := by
    simp only [encLogHistory,length_encPair]
    nlinarith [hBefore,hFinal]
  have hLead : 8*T+1 ≤ 9*(N+1):=by dsimp only [N];omega
  have hLeading:=Nat.mul_le_mul_right (C*(N+1)^2) hLead
  have hPow : N+1 ≤ (N+1)^3:=by
    calc
      N+1=(N+1)^1:=by simp
      _ ≤ (N+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  have hConstant:=Nat.mul_le_mul_left 11 hPow
  change _ ≤ (9*C+11)*(N+1)^3
  nlinarith
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev BoundedMachineInput:=ℕ × (Word × Word)
def encBoundedMachineInput : BoundedMachineInput ↪ Word:=encPair encUnary (encPair encBits encBits)
def boundedMachineInputDecoder : Decoder encBoundedMachineInput:=
  Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)
def boundedMachineInputData (u : Word) : BoundedMachineInput:=boundedMachineInputDecoder.decode u
lemma bounded_machine_input_data_encode (p : BoundedMachineInput) :
    boundedMachineInputData (encBoundedMachineInput p)=p :=
  boundedMachineInputDecoder.decode_enc p
lemma native_bounded_machine_input_data :
    ComputableTidilyInPolyTime boundedMachineInputData encBits encBoundedMachineInput :=
  boundedMachineInputDecoder.computableInPolyTime.tidy
lemma bounded_machine_input_size (u : Word) :
    (boundedMachineInputData u).1+(boundedMachineInputData u).2.1.length+
      (boundedMachineInputData u).2.2.length ≤ u.length := by
  change (unframe u).length+(unframe (dropFrame u)).length+(dropFrame (dropFrame u)).length ≤ u.length
  have h0:=length_unframe_add_dropFrame_le u
  have h1:=length_unframe_add_dropFrame_le (dropFrame u)
  omega
noncomputable def decodeLogHistoryCertificate (M : OracleMachine) (cert : Word) : LogHistory M :=
  (logHistoryDecoder M).decode (unframe cert)
lemma decode_log_history_certificate_frame (M : OracleMachine) (H : LogHistory M) (padding : Word) :
    decodeLogHistoryCertificate M (frame (encLogHistory M H)++padding)=H := by
  unfold decodeLogHistoryCertificate
  rw [unframe_frame_append,(logHistoryDecoder M).decode_enc]
lemma native_decode_log_history_certificate (M : OracleMachine) :
    ComputableTidilyInPolyTime (decodeLogHistoryCertificate M) encBits (encLogHistory M) :=
  (logHistoryDecoder M).computableInPolyTime.tidy.comp ComputableTidilyInPolyTime.unframe
noncomputable def boundedHistoryInput (M : OracleMachine) (s : Word) : LogHistoryInput M :=
  let p:=boundedMachineInputData (unframe s)
  (p.1,(p.2,decodeLogHistoryCertificate M (dropFrame s)))
lemma native_bounded_history_input (M : OracleMachine) :
    ComputableTidilyInPolyTime (boundedHistoryInput M) encBits (encLogHistoryInput M) := by
  have hInput:=native_bounded_machine_input_data.comp ComputableTidilyInPolyTime.unframe
  have hCertificate:=(native_decode_log_history_certificate M).comp ComputableTidilyInPolyTime.dropFrame
  have hResult:=hInput.fst'.prod (hInput.snd'.prod hCertificate)
  apply hResult.of_enc_eq
  intro s
  simp only [boundedHistoryInput,Function.comp_apply]
  rfl
noncomputable def boundedHistoryIndexQuery (M : OracleMachine) (z : Word) : Word :=
  logHistoryStepQuery M (boundedHistoryInput M (unframe z),ofBits (dropFrame z))
lemma native_bounded_history_index_query (M : OracleMachine) :
    ComputableTidilyInPolyTime (boundedHistoryIndexQuery M) encBits encBits := by
  have hInput:=(native_bounded_history_input M).comp ComputableTidilyInPolyTime.unframe
  have hIndex:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hResult:=(native_log_history_step_query M).comp (hInput.prod hIndex)
  apply hResult.of_enc_eq
  intro z
  simp only [boundedHistoryIndexQuery,Function.comp_apply]
lemma bounded_history_input_pair (M : OracleMachine) (u cert : Word) :
    boundedHistoryInput M (pairWord u cert)=
      ((boundedMachineInputData u).1,
        ((boundedMachineInputData u).2,decodeLogHistoryCertificate M cert)) := by
  simp only [boundedHistoryInput,unframe_pairWord,dropFrame_pairWord]
lemma bounded_history_index_query_pair (M : OracleMachine) (u cert idx : Word) :
    boundedHistoryIndexQuery M (pairWord (pairWord u cert) idx)=
      logHistoryStepQuery M
        (((boundedMachineInputData u).1,((boundedMachineInputData u).2,decodeLogHistoryCertificate M cert)),ofBits idx) := by
  simp only [boundedHistoryIndexQuery,unframe_pairWord,dropFrame_pairWord,bounded_history_input_pair]
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w < t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w < t}=
      lowBits s '' {n : ℕ | n < t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n < t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n < t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w < 2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t ≤ ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w < t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t ≤ ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t ≤ 2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w < t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w < 2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
noncomputable def boundedMachineAcceptance (M : OracleMachine) (A : Language) : Language :=
  fun u=>(machineRun M A (boundedMachineInputData u).2.1
    (boundedMachineInputData u).2.2 (boundedMachineInputData u).1).answer=some true
lemma bounded_history_all_indices_iff (M : OracleMachine) (A : Language) (u cert : Word) (W : ℕ)
    (hT : (boundedMachineInputData u).1 < 2^W) :
    (∀ idx : Word,idx.length=W →
      taggedOracle A (boundedHistoryIndexQuery M (pairWord (pairWord u cert) idx))) ↔
      logHistoryHeader M ((boundedMachineInputData u).1,
        ((boundedMachineInputData u).2,decodeLogHistoryCertificate M cert))=true ∧
      ∀ i,i < (boundedMachineInputData u).1 →
        taggedOracle A (logHistoryStepQuery M
          (((boundedMachineInputData u).1,((boundedMachineInputData u).2,decodeLogHistoryCertificate M cert)),i)) := by
  constructor
  · intro hAll
    have hZero:=hAll (lowBits W 0) (length_lowBits W 0)
    rw [bounded_history_index_query_pair] at hZero
    refine ⟨((log_history_step_query_iff M A _ _).mp hZero).1,?_⟩
    intro i hi
    have hValue : ofBits (lowBits W i)=i:=by
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hi.trans hT)]
    have hI:=hAll (lowBits W i) (length_lowBits W i)
    rw [bounded_history_index_query_pair,hValue] at hI
    exact hI
  · rintro ⟨hHeader,hSteps⟩ idx _
    rw [bounded_history_index_query_pair]
    by_cases hi : ofBits idx < (boundedMachineInputData u).1
    · exact hSteps _ hi
    · exact (log_history_step_query_iff M A _ _).mpr ⟨hHeader,fun hFalse=>False.elim (hi hFalse)⟩
lemma bounded_machine_acceptance_certificate_iff (M : OracleMachine) (A : Language)
    (u : Word) (H W : ℕ)
    (hH : 2*logHistorySizeCoefficient M*(u.length+1)^3+1 ≤ H)
    (hW : (boundedMachineInputData u).1 < 2^W) :
    boundedMachineAcceptance M A u ↔
      ∃ cert : Word,cert.length=H ∧ ∀ idx : Word,idx.length=W →
        taggedOracle A (boundedHistoryIndexQuery M (pairWord (pairWord u cert) idx)) := by
  constructor
  · intro hAccept
    let p:=boundedMachineInputData u
    let hist:=canonicalLogHistory M A p.2.1 p.2.2 p.1
    have hSize:=bounded_machine_input_size u
    have hEncoded : (encLogHistory M hist).length ≤ logHistorySizeCoefficient M*(u.length+1)^3 :=
      (canonical_log_history_encoded_length M A p.2.1 p.2.2 p.1).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [p];omega) 3))
    have hFrame : (frame (encLogHistory M hist)).length ≤ H:=by
      rw [length_frame]
      nlinarith [hEncoded]
    let cert : Word:=frame (encLogHistory M hist)++
      List.replicate (H-(frame (encLogHistory M hist)).length) false
    have hLength : cert.length=H:=by
      simp only [cert,List.length_append,List.length_replicate]
      omega
    have hDecoded : decodeLogHistoryCertificate M cert=hist:=
      decode_log_history_certificate_frame M hist _
    refine ⟨cert,hLength,?_⟩
    apply (bounded_history_all_indices_iff M A u cert W hW).mpr
    rw [hDecoded]
    exact canonical_log_history_complete M A p.1 p.2.1 p.2.2 hAccept
  · rintro ⟨cert,_,hAll⟩
    obtain ⟨hHeader,hSteps⟩:=(bounded_history_all_indices_iff M A u cert W hW).mp hAll
    exact log_history_sound M A _ _ _ _ hHeader hSteps
end APSCounting893.Main
end Component_31

section Component_32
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
end Component_32

section Component_33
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
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma bounded_machine_acceptance_at_ch {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (M : OracleMachine) :
    AtCHLevel (j+4) (boundedMachineAcceptance M A) := by
  let C:=2*logHistorySizeCoefficient M+1
  let H:=fun u : Word=>polyBound C 3 u.length
  let F : Language:=fun s=>∀ idx : Word,idx.length=polyBound 1 1 s.length →
    taggedOracle A (boundedHistoryIndexQuery M (pairWord s idx))
  have hF : AtCHLevel (j+3) F:=hA.native_tagged_forall
    (boundedHistoryIndexQuery M) (native_bounded_history_index_query M).computableInPolyTime 1 1 (by decide)
  have hEx : AtCHLevel (j+4) (fun u=>∃ cert : Word,cert.length=H u ∧ F (pairWord u cert)) :=
    ⟨F,hF,(bounded_quantification_oracle_pp F C 3 (by dsimp only [C];omega)).1⟩
  have hLanguage : boundedMachineAcceptance M A=
      (fun u=>∃ cert : Word,cert.length=H u ∧ F (pairWord u cert)) := by
    funext u
    apply propext
    let W:=2*u.length+H u+2
    have hSize:=bounded_machine_input_size u
    have hW : (boundedMachineInputData u).1 < 2^W := by
      have hT : (boundedMachineInputData u).1 ≤ W:=by dsimp only [W];omega
      have hPow : (boundedMachineInputData u).1 < 2^((boundedMachineInputData u).1):=Nat.lt_two_pow_self
      exact hPow.trans_le (Nat.pow_le_pow_right (by decide) hT)
    have hH : 2*logHistorySizeCoefficient M*(u.length+1)^3+1 ≤ H u := by
      have hPow : 1 ≤ (u.length+1)^3:=Nat.one_le_pow _ _ (by omega)
      dsimp only [H,C,polyBound]
      nlinarith
    have hClock (cert : Word) (hLen : cert.length=H u) :
        polyBound 1 1 (pairWord u cert).length=W := by
      simp only [polyBound,pow_one,one_mul]
      change ((frame u++cert).length+1)=W
      simp only [List.length_append,length_frame,hLen]
      dsimp only [W]
      omega
    constructor
    · intro hAccept
      obtain ⟨cert,hLen,hAll⟩:=(bounded_machine_acceptance_certificate_iff M A u (H u) W hH hW).mp hAccept
      refine ⟨cert,hLen,?_⟩
      change ∀ idx : Word,idx.length=polyBound 1 1 (pairWord u cert).length → _
      rw [hClock cert hLen]
      exact hAll
    · rintro ⟨cert,hLen,hAll⟩
      apply (bounded_machine_acceptance_certificate_iff M A u (H u) W hH hW).mpr
      refine ⟨cert,hLen,?_⟩
      change ∀ idx : Word,idx.length=polyBound 1 1 (pairWord u cert).length → _ at hAll
      rw [hClock cert hLen] at hAll
      exact hAll
  rw [hLanguage]
  exact hEx
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def prefixedTaggedQuery (p : Bool × Word) : Word :=
  if 2 ≤ p.2.length then
    if p.2.headD false then [true,p.2.getD 1 false] else false::p.2.getD 1 false::p.1::p.2.drop 2
  else [true,false]
lemma native_prefixed_tagged_query :
    ComputableTidilyInPolyTime prefixedTaggedQuery (encPair encBool encBits) encBits := by
  have hb:=fst encBool encBits
  have hq:=snd encBool encBits
  have h0:=(headD (encA:=encBool) (encL:=encBits) false).comp hq
  have h1:=bitsGetDWithInput hq (const 1) false
  have hConstant:=bitsCons (const true) (bitsCons h1 (const (encMid:=encBits) []))
  have hOracle:=bitsCons (const false) (bitsCons h1 (bitsCons hb (bitsDropWithInput hq (const 2))))
  exact ite_decide (unary_le' (const 2) (length_bits.comp hq))
    (h0.cond hConstant hOracle) (const [true,false])
lemma prefixed_tagged_query_iff (A J : Language) (b : Bool)
    (hJ : ∀ q : Word,J (b::q) ↔ A q) (q : Word) :
    taggedOracle J (prefixedTaggedQuery (b,q)) ↔ taggedOracle A q := by
  cases q with
  | nil=>simp [prefixedTaggedQuery,taggedOracle]
  | cons s q=>
    cases q with
    | nil=>cases s <;> simp [prefixedTaggedQuery,taggedOracle]
    | cons t q=>
      cases s <;> cases t <;> simp [prefixedTaggedQuery,taggedOracle,List.getD,hJ]
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def selectedBoundedAcceptance (M0 M1 : OracleMachine) (J : Language) : Language :=
  fun u=>if u.headD false then boundedMachineAcceptance M0 (fun q=>J (true::q)) u.tail else
    boundedMachineAcceptance M1 (fun q=>J (false::q)) u.tail
def eraseBoundedHistorySelector (z : Word) : Word :=
  pairWord (pairWord (unframe (unframe z)).tail (dropFrame (unframe z))) (dropFrame z)
lemma native_erase_bounded_history_selector :
    ComputableTidilyInPolyTime eraseBoundedHistorySelector encBits encBits := by
  have hs:=ComputableTidilyInPolyTime.unframe
  have hu:=ComputableTidilyInPolyTime.unframe.comp hs
  have hPayload:=bitsDropWithInput hu (const 1)
  have hCert:=ComputableTidilyInPolyTime.dropFrame.comp hs
  have hInner:=bitsAppend ((bitsFrame encBits).comp hPayload) hCert
  have hResult:=bitsAppend ((bitsFrame encBits).comp hInner) ComputableTidilyInPolyTime.dropFrame
  apply hResult.of_enc_eq
  intro z
  simp only [eraseBoundedHistorySelector,Function.comp_apply,encBits_apply,List.drop_one]
  rfl
noncomputable def selectedBoundedHistoryQuery (M0 M1 : OracleMachine) (z : Word) : Word :=
  prefixedTaggedQuery ((unframe (unframe z)).headD false,
    if (unframe (unframe z)).headD false then boundedHistoryIndexQuery M0 (eraseBoundedHistorySelector z)
      else boundedHistoryIndexQuery M1 (eraseBoundedHistorySelector z))
lemma native_selected_bounded_history_query (M0 M1 : OracleMachine) :
    ComputableTidilyInPolyTime (selectedBoundedHistoryQuery M0 M1) encBits encBits := by
  have hBase:=ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hMode:=(headD (encA:=encBool) (encL:=encBits) false).comp hBase
  have hQ0:=(native_bounded_history_index_query M0).comp native_erase_bounded_history_selector
  have hQ1:=(native_bounded_history_index_query M1).comp native_erase_bounded_history_selector
  have hResult:=native_prefixed_tagged_query.comp (hMode.prod (hMode.cond hQ0 hQ1))
  apply hResult.of_enc_eq
  intro z
  simp only [selectedBoundedHistoryQuery,Function.comp_apply]
lemma erase_bounded_history_selector_pair (u cert idx : Word) :
    eraseBoundedHistorySelector (pairWord (pairWord u cert) idx)=pairWord (pairWord u.tail cert) idx := by
  simp only [eraseBoundedHistorySelector,unframe_pairWord,dropFrame_pairWord]
lemma selected_bounded_history_query_pair (M0 M1 : OracleMachine) (J : Language)
    (u cert idx : Word) :
    taggedOracle J (selectedBoundedHistoryQuery M0 M1 (pairWord (pairWord u cert) idx)) ↔
      if u.headD false then
        taggedOracle (fun q=>J (true::q)) (boundedHistoryIndexQuery M0 (pairWord (pairWord u.tail cert) idx))
      else
        taggedOracle (fun q=>J (false::q)) (boundedHistoryIndexQuery M1 (pairWord (pairWord u.tail cert) idx)) := by
  simp only [selectedBoundedHistoryQuery,unframe_pairWord,erase_bounded_history_selector_pair]
  cases hm : u.headD false
  · simpa only [hm,Bool.false_eq_true,if_false] using
      prefixed_tagged_query_iff (fun q=>J (false::q)) J false (fun _=>Iff.rfl)
        (boundedHistoryIndexQuery M1 (pairWord (pairWord u.tail cert) idx))
  · simpa only [hm,if_true] using
      prefixed_tagged_query_iff (fun q=>J (true::q)) J true (fun _=>Iff.rfl)
        (boundedHistoryIndexQuery M0 (pairWord (pairWord u.tail cert) idx))
lemma selected_bounded_certificate_iff (M0 M1 : OracleMachine) (J : Language) (u : Word) (H W : ℕ)
    (hH0 : 2*logHistorySizeCoefficient M0*(u.tail.length+1)^3+1 ≤ H)
    (hH1 : 2*logHistorySizeCoefficient M1*(u.tail.length+1)^3+1 ≤ H)
    (hW : (boundedMachineInputData u.tail).1 < 2^W) :
    selectedBoundedAcceptance M0 M1 J u ↔
      ∃ cert : Word,cert.length=H ∧ ∀ idx : Word,idx.length=W →
        taggedOracle J (selectedBoundedHistoryQuery M0 M1 (pairWord (pairWord u cert) idx)) := by
  unfold selectedBoundedAcceptance
  cases hm : u.headD false
  · simpa only [hm,Bool.false_eq_true,if_false,selected_bounded_history_query_pair] using
      bounded_machine_acceptance_certificate_iff M1 (fun q=>J (false::q)) u.tail H W hH1 hW
  · simpa only [hm,if_true,selected_bounded_history_query_pair] using
      bounded_machine_acceptance_certificate_iff M0 (fun q=>J (true::q)) u.tail H W hH0 hW
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma selected_bounded_acceptance_at_ch {J : Language} {j : ℕ} (hJ : AtCHLevel j J)
    (M0 M1 : OracleMachine) : AtCHLevel (j+4) (selectedBoundedAcceptance M0 M1 J) := by
  let C:=2*(logHistorySizeCoefficient M0+logHistorySizeCoefficient M1)+1
  let H:=fun u : Word=>polyBound C 3 u.length
  let F : Language:=fun s=>∀ idx : Word,idx.length=polyBound 1 1 s.length →
    taggedOracle J (selectedBoundedHistoryQuery M0 M1 (pairWord s idx))
  have hF : AtCHLevel (j+3) F:=hJ.native_tagged_forall
    (selectedBoundedHistoryQuery M0 M1)
    (native_selected_bounded_history_query M0 M1).computableInPolyTime 1 1 (by decide)
  have hEx : AtCHLevel (j+4) (fun u=>∃ cert : Word,cert.length=H u ∧ F (pairWord u cert)) :=
    ⟨F,hF,(bounded_quantification_oracle_pp F C 3 (by dsimp only [C];omega)).1⟩
  have hLanguage : selectedBoundedAcceptance M0 M1 J=
      (fun u=>∃ cert : Word,cert.length=H u ∧ F (pairWord u cert)) := by
    funext u
    apply propext
    let W:=2*u.length+H u+2
    have hInputSize:=bounded_machine_input_size u.tail
    have hTail : u.tail.length ≤ u.length:=by simp only [List.length_tail];omega
    have hW : (boundedMachineInputData u.tail).1 < 2^W := by
      have hT : (boundedMachineInputData u.tail).1 ≤ W:=by dsimp only [W];omega
      have hPow : (boundedMachineInputData u.tail).1 < 2^((boundedMachineInputData u.tail).1):=Nat.lt_two_pow_self
      exact hPow.trans_le (Nat.pow_le_pow_right (by decide) hT)
    have hC0 : 2*logHistorySizeCoefficient M0 ≤
        2*(logHistorySizeCoefficient M0+logHistorySizeCoefficient M1):=by omega
    have hC1 : 2*logHistorySizeCoefficient M1 ≤
        2*(logHistorySizeCoefficient M0+logHistorySizeCoefficient M1):=by omega
    have hPow : (u.tail.length+1)^3 ≤ (u.length+1)^3 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hTail 1) 3
    have hOne : 1 ≤ (u.length+1)^3:=Nat.one_le_pow _ _ (by omega)
    have hH0 : 2*logHistorySizeCoefficient M0*(u.tail.length+1)^3+1 ≤ H u:=by
      have hh:=Nat.mul_le_mul hC0 hPow
      dsimp only [H,C,polyBound]
      nlinarith
    have hH1 : 2*logHistorySizeCoefficient M1*(u.tail.length+1)^3+1 ≤ H u:=by
      have hh:=Nat.mul_le_mul hC1 hPow
      dsimp only [H,C,polyBound]
      nlinarith
    have hClock (cert : Word) (hLen : cert.length=H u) :
        polyBound 1 1 (pairWord u cert).length=W := by
      simp only [polyBound,pow_one,one_mul]
      change ((frame u++cert).length+1)=W
      simp only [List.length_append,length_frame,hLen]
      dsimp only [W]
      omega
    constructor
    · intro hAccept
      obtain ⟨cert,hLen,hAll⟩:=(selected_bounded_certificate_iff M0 M1 J u (H u) W hH0 hH1 hW).mp hAccept
      refine ⟨cert,hLen,?_⟩
      change ∀ idx : Word,idx.length=polyBound 1 1 (pairWord u cert).length → _
      rw [hClock cert hLen]
      exact hAll
    · rintro ⟨cert,hLen,hAll⟩
      apply (selected_bounded_certificate_iff M0 M1 J u (H u) W hH0 hH1 hW).mpr
      refine ⟨cert,hLen,?_⟩
      change ∀ idx : Word,idx.length=polyBound 1 1 (pairWord u cert).length → _ at hAll
      rw [hClock cert hLen] at hAll
      exact hAll
  rw [hLanguage]
  exact hEx
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def dominatingPolynomialClock (a b c d : ℕ) (n : ℕ) : ℕ :=
  polyBound (a+c+1) (b+d+1) n
lemma dominating_clock_left (a b c d k n : ℕ) (h : k ≤ n) :
    polyBound a b k ≤ dominatingPolynomialClock a b c d n := by
  have hBase : (k+1)^b ≤ (n+1)^b:=Nat.pow_le_pow_left (Nat.add_le_add_right h 1) b
  have hExp : (n+1)^b ≤ (n+1)^(b+d+1):=Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul (by omega : a ≤ a+c+1) (hBase.trans hExp)
lemma dominating_clock_right (a b c d k n : ℕ) (h : k ≤ n) :
    polyBound c d k ≤ dominatingPolynomialClock a b c d n := by
  have hBase : (k+1)^d ≤ (n+1)^d:=Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d
  have hExp : (n+1)^d ≤ (n+1)^(b+d+1):=Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul (by omega : c ≤ a+c+1) (hBase.trans hExp)
def jointPPSeedCount (a0 b0 a1 b1 : ℕ) (w : Word) : ℕ :=
  if w.headD false then polyBound a0 b0 w.tail.length else polyBound a1 b1 w.tail.length
def jointPPPreprocess (c0 d0 c1 d1 a0 b0 a1 b1 : ℕ) (z : Word) : Word :=
  let w:=unframe z
  w.headD false :: encBoundedMachineInput
    (dominatingPolynomialClock c0 d0 c1 d1 w.length,
      (w.tail,(dropFrame z).take (jointPPSeedCount a0 b0 a1 b1 w)))
lemma native_joint_pp_preprocess (c0 d0 c1 d1 a0 b0 a1 b1 : ℕ) :
    ComputableTidilyInPolyTime (jointPPPreprocess c0 d0 c1 d1 a0 b0 a1 b1) encBits encBits := by
  have hBase:=ComputableTidilyInPolyTime.unframe
  have hX:=bitsDropWithInput hBase (const 1)
  have hMode:=(headD (encA:=encBool) (encL:=encBits) false).comp hBase
  have hTime:=(native_polyBound_unary (c0+c1+1) (d0+d1+1)).comp (length_bits.comp hBase)
  have hR0:=(native_polyBound_unary a0 b0).comp (length_bits.comp hX)
  have hR1:=(native_polyBound_unary a1 b1).comp (length_bits.comp hX)
  have hSeed:=bitsTakeWithInput ComputableTidilyInPolyTime.dropFrame (hMode.cond hR0 hR1)
  have hInput:=hTime.prod (hX.prod hSeed)
  have hResult:=bitsCons hMode hInput.encoded
  apply hResult.of_enc_eq
  intro z
  simp only [jointPPPreprocess,dominatingPolynomialClock,jointPPSeedCount,Function.comp_apply,
    List.drop_one,encBits_apply]
  rfl
lemma joint_pp_preprocess_pair (c0 d0 c1 d1 a0 b0 a1 b1 : ℕ) (w r : Word) :
    jointPPPreprocess c0 d0 c1 d1 a0 b0 a1 b1 (pairWord w r)=
      w.headD false::encBoundedMachineInput
        (dominatingPolynomialClock c0 d0 c1 d1 w.length,
          (w.tail,r.take (jointPPSeedCount a0 b0 a1 b1 w))) := by
  simp only [jointPPPreprocess,unframe_pairWord,dropFrame_pairWord]
lemma joint_pp_preprocess_acceptance (M0 M1 : OracleMachine) (J : Language)
    (c0 d0 c1 d1 a0 b0 a1 b1 : ℕ) (w r : Word) :
    selectedBoundedAcceptance M0 M1 J (jointPPPreprocess c0 d0 c1 d1 a0 b0 a1 b1 (pairWord w r)) ↔
      if w.headD false then
        (machineRun M0 (fun q=>J (true::q)) w.tail (r.take (polyBound a0 b0 w.tail.length))
          (dominatingPolynomialClock c0 d0 c1 d1 w.length)).answer=some true
      else
        (machineRun M1 (fun q=>J (false::q)) w.tail (r.take (polyBound a1 b1 w.tail.length))
          (dominatingPolynomialClock c0 d0 c1 d1 w.length)).answer=some true := by
  rw [joint_pp_preprocess_pair]
  simp only [selectedBoundedAcceptance,List.headD_cons,List.tail_cons,
    boundedMachineAcceptance,bounded_machine_input_data_encode]
  cases hm : w.headD false <;> simp only [jointPPSeedCount,hm,Bool.false_eq_true,if_false,if_true]
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
namespace APSCounting893.Main
lemma prefix_word_count (r s : ℕ) (P : Word → Prop) :
    Set.ncard {w : Word | w.length=r+s ∧ P (w.take r)}=
      Set.ncard {u : Word | u.length=r ∧ P u}*2^s := by
  classical
  let S : Set Word:={u | u.length=r ∧ P u}
  let U : Set Word:={v | v.length=s}
  let append : Word × Word → Word:=fun p=>p.1++p.2
  have hTake (p : Word × Word) (hp : p∈S ×ˢ U) : (append p).take r=p.1:=by
    have hh : (p.1++p.2).take p.1.length=p.1:=List.take_left
    simpa only [hp.1.1] using hh
  have hDrop (p : Word × Word) (hp : p∈S ×ˢ U) : (append p).drop r=p.2:=by
    have hh : (p.1++p.2).drop p.1.length=p.2:=List.drop_left
    simpa only [hp.1.1] using hh
  have hInj : Set.InjOn append (S ×ˢ U):=by
    intro p hp q hq he
    apply Prod.ext
    · have ht:=congrArg (List.take r) he
      rw [hTake p hp,hTake q hq] at ht
      exact ht
    · have ht:=congrArg (List.drop r) he
      rw [hDrop p hp,hDrop q hq] at ht
      exact ht
  have hImage : {w : Word | w.length=r+s ∧ P (w.take r)}=append '' (S ×ˢ U):=by
    ext w
    constructor
    · rintro ⟨hLen,hP⟩
      refine ⟨(w.take r,w.drop r),⟨⟨?_,hP⟩,?_⟩,List.take_append_drop r w⟩
      · simp only [List.length_take,hLen]
        omega
      · change (w.drop r).length=s
        simp only [List.length_drop,hLen]
        omega
    · rintro ⟨p,hp,rfl⟩
      refine ⟨?_,?_⟩
      · have hSecond : p.2.length=s:=hp.2
        simp only [append,List.length_append,hp.1.1,hSecond]
      · rw [hTake p hp]
        exact hp.1.2
  rw [hImage,hInj.ncard_image,Set.ncard_prod]
  exact congrArg (fun n=>Set.ncard S*n) (words_fixed_length_ncard s)
lemma prefix_word_majority_iff (r R : ℕ) (P : Word → Prop) (h : r ≤ R) :
    (2^R < 2*Set.ncard {w : Word | w.length=R ∧ P (w.take r)}) ↔
      2^r < 2*Set.ncard {u : Word | u.length=r ∧ P u} := by
  have hR : R=r+(R-r):=by omega
  rw [hR,prefix_word_count,pow_add]
  rw [show 2*(Set.ncard {u : Word | u.length=r ∧ P u}*2^(R-r))=
    (2*Set.ncard {u : Word | u.length=r ∧ P u})*2^(R-r) by ring]
  exact Nat.mul_lt_mul_right (by positivity)
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
namespace APSCounting893.Main
lemma padded_oracle_pp_majority_iff (M : OracleMachine) (A L : Language) (c d a b : ℕ)
    (hRuns : RunsInTime M A c d a b)
    (hCorrect : ∀ x : Word,L x ↔ 2^polyBound a b x.length <
      2*Set.ncard {r : Word | r.length=polyBound a b x.length ∧
        (machineRun M A x r (polyBound c d x.length)).answer=some true})
    (x : Word) (R T : ℕ) (hR : polyBound a b x.length ≤ R) (hT : polyBound c d x.length ≤ T) :
    (2^R < 2*Set.ncard {r : Word | r.length=R ∧
      (machineRun M A x (r.take (polyBound a b x.length)) T).answer=some true}) ↔ L x := by
  have hSet : {r : Word | r.length=R ∧
      (machineRun M A x (r.take (polyBound a b x.length)) T).answer=some true}=
      {r : Word | r.length=R ∧
        (machineRun M A x (r.take (polyBound a b x.length)) (polyBound c d x.length)).answer=some true} := by
    ext r
    by_cases hLength : r.length=R
    · simp only [Set.mem_setOf_eq,hLength,true_and]
      have hPrefix : (r.take (polyBound a b x.length)).length=polyBound a b x.length:=by
        simp only [List.length_take,hLength,min_eq_left hR]
      have hHalt:=hRuns x (r.take (polyBound a b x.length)) hPrefix
      have hPersist:=machineRun_halted_persistent M A x (r.take (polyBound a b x.length))
        (polyBound c d x.length) (T-polyBound c d x.length) hHalt
      rw [Nat.add_sub_of_le hT] at hPersist
      rw [hPersist]
    · simp only [Set.mem_setOf_eq,hLength,false_and]
  rw [hSet]
  have hPadding:=prefix_word_majority_iff (polyBound a b x.length) R
    (fun r=>(machineRun M A x r (polyBound c d x.length)).answer=some true) hR
  exact hPadding.trans (hCorrect x).symm
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
namespace APSCounting893.Main
lemma oracle_pp_binary_join {J A B : Language} (hJ : InCountingHierarchy J)
    (hA : InOraclePP (fun q=>J (true::q)) A) (hB : InOraclePP (fun q=>J (false::q)) B) :
    InCountingHierarchy (fun w : Word=>if w.headD false then A w.tail else B w.tail) := by
  obtain ⟨j,hLevel⟩:=hJ
  obtain ⟨M0,c0,d0,a0,b0,hRuns0,hCorrect0⟩:=hA
  obtain ⟨M1,c1,d1,a1,b1,hRuns1,hCorrect1⟩:=hB
  let Q : Language:=fun z=>selectedBoundedAcceptance M0 M1 J
    (jointPPPreprocess c0 d0 c1 d1 a0 b0 a1 b1 z)
  let R:=fun w : Word=>dominatingPolynomialClock a0 b0 a1 b1 w.length
  let T:=fun w : Word=>dominatingPolynomialClock c0 d0 c1 d1 w.length
  let G : Language:=fun w=>2^R w < 2*Set.ncard {r : Word | r.length=R w ∧ Q (pairWord w r)}
  have hSelected:=selected_bounded_acceptance_at_ch hLevel M0 M1
  have hQ : AtCHLevel (j+5) Q :=
    ⟨selectedBoundedAcceptance M0 M1 J,hSelected,
      (native_polynomial_oracle_preimage
        (jointPPPreprocess c0 d0 c1 d1 a0 b0 a1 b1)
        (native_joint_pp_preprocess c0 d0 c1 d1 a0 b0 a1 b1).computableInPolyTime
        (selectedBoundedAcceptance M0 M1 J)).inOraclePP⟩
  have hG : AtCHLevel (j+6) G :=
    ⟨Q,hQ,bounded_majority_oracle_pp Q (a0+a1+1) (b0+b1+1)⟩
  have hLanguage : G=(fun w : Word=>if w.headD false then A w.tail else B w.tail) := by
    funext w
    apply propext
    have hTail : w.tail.length ≤ w.length:=by simp only [List.length_tail];omega
    by_cases hm : w.headD false=true
    · have hEval (r : Word) : Q (pairWord w r) ↔
          (machineRun M0 (fun q=>J (true::q)) w.tail
            (r.take (polyBound a0 b0 w.tail.length)) (T w)).answer=some true:=by
        simpa only [hm,if_true] using
          joint_pp_preprocess_acceptance M0 M1 J c0 d0 c1 d1 a0 b0 a1 b1 w r
      have hSet : {r : Word | r.length=R w ∧ Q (pairWord w r)}=
          {r : Word | r.length=R w ∧
            (machineRun M0 (fun q=>J (true::q)) w.tail
              (r.take (polyBound a0 b0 w.tail.length)) (T w)).answer=some true} := by
        ext r
        simp only [Set.mem_setOf_eq,hEval]
      change (2^R w < 2*Set.ncard {r : Word | r.length=R w ∧ Q (pairWord w r)}) ↔ _
      rw [hSet]
      simp only [hm,if_true]
      exact padded_oracle_pp_majority_iff M0 (fun q=>J (true::q)) A c0 d0 a0 b0 hRuns0 hCorrect0
        w.tail (R w) (T w)
        (dominating_clock_left a0 b0 a1 b1 _ _ hTail)
        (dominating_clock_left c0 d0 c1 d1 _ _ hTail)
    · have hEval (r : Word) : Q (pairWord w r) ↔
          (machineRun M1 (fun q=>J (false::q)) w.tail
            (r.take (polyBound a1 b1 w.tail.length)) (T w)).answer=some true:=by
        simpa only [hm,Bool.false_eq_true,if_false] using
          joint_pp_preprocess_acceptance M0 M1 J c0 d0 c1 d1 a0 b0 a1 b1 w r
      have hSet : {r : Word | r.length=R w ∧ Q (pairWord w r)}=
          {r : Word | r.length=R w ∧
            (machineRun M1 (fun q=>J (false::q)) w.tail
              (r.take (polyBound a1 b1 w.tail.length)) (T w)).answer=some true} := by
        ext r
        simp only [Set.mem_setOf_eq,hEval]
      change (2^R w < 2*Set.ncard {r : Word | r.length=R w ∧ Q (pairWord w r)}) ↔ _
      rw [hSet]
      simp only [hm,Bool.false_eq_true,if_false]
      exact padded_oracle_pp_majority_iff M1 (fun q=>J (false::q)) B c1 d1 a1 b1 hRuns1 hCorrect1
        w.tail (R w) (T w)
        (dominating_clock_right a0 b0 a1 b1 _ _ hTail)
        (dominating_clock_right c0 d0 c1 d1 _ _ hTail)
  refine ⟨j+6,?_⟩
  rw [←hLanguage]
  exact hG
end APSCounting893.Main
end Component_42

section Component_43

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

@[reducible] noncomputable def oracleIdentityMachine : OracleMachine where
  states := 4
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun q s =>
    if q = 0 then .step 1 s (fun j => if j = 0 ∨ j = 2 then .right else .stay)
    else if q = 1 then match s 0 with
      | .bit b => .step 1 (fun j => if j = 2 then .bit b else s j)
          (fun j => if j = 0 ∨ j = 2 then .right else .stay)
      | _ => .query 2 3
    else .halt (q = 2)

structure CopyInvariant (x : Word) (i : ℕ) (cfg : MachineConfig oracleIdentityMachine) : Prop where
  state : cfg.state = 1
  answer : cfg.answer = none
  inputHead : (cfg.tapes 0).head = (i + 1 : ℕ)
  queryHead : (cfg.tapes 2).head = (i + 1 : ℕ)
  inputRead : ∀ j : ℤ, (cfg.tapes 0).read j = (Tape.input x).read j
  queryRead : ∀ j : ℕ, (cfg.tapes 2).read (j + 1) =
    if h : j < i then .bit (x[j]?.getD false) else .blank

lemma oracleIdentity_initial (A : Language) (x : Word) :
    CopyInvariant x 0 (machineRun oracleIdentityMachine A x [] 1) := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · intro j
    change ((Tape.input x).step ((Tape.input x).read 0) .right).read j = _
    exact tape_step_same_reads ..
  · intro j
    change ((Tape.mk [] 0 : Tape 0).step .blank .right).read (j + 1) = _
    rw [tape_step_read_ne]
    · rfl
    · change (j : ℤ) + 1 ≠ 0
      omega

lemma oracleIdentity_copy_step (A : Language) (x : Word) (i : ℕ) (hi : i < x.length)
    (cfg : MachineConfig oracleIdentityMachine) (hcfg : CopyInvariant x i cfg) :
    CopyInvariant x (i + 1) (machineStep oracleIdentityMachine A cfg) := by
  have hin : (cfg.tapes 0).read (cfg.tapes 0).head = .bit x[i] := by
    rw [hcfg.inputHead, hcfg.inputRead]
    simpa only [Nat.cast_add, Nat.cast_one, tape_input_read, dif_pos hi]
  have hstep : machineStep oracleIdentityMachine A cfg =
      { cfg with state := 1, tapes := fun j => ((cfg.tapes j).step
        (if j = 2 then .bit x[i] else (cfg.tapes j).read (cfg.tapes j).head)
        (if j = 0 ∨ j = 2 then .right else .stay)) } := by
    simp [machineStep, oracleIdentityMachine, hcfg.state, hcfg.answer, hin]
  rw [hstep]
  constructor
  · rfl
  · exact hcfg.answer
  · simpa [Tape.step, hcfg.inputHead] using (show ((i + 1 : ℕ) : ℤ) + 1 = ((i + 1 + 1 : ℕ) : ℤ) by omega)
  · simpa [Tape.step, hcfg.queryHead] using (show ((i + 1 : ℕ) : ℤ) + 1 = ((i + 1 + 1 : ℕ) : ℤ) by omega)
  · intro j
    simpa using (tape_step_same_reads (cfg.tapes 0) .right j).trans (hcfg.inputRead j)
  · intro j
    change ((cfg.tapes 2).step (.bit x[i]) .right).read (j + 1) = _
    by_cases hji : j = i
    · subst j
      rw [show (i : ℤ) + 1 = (cfg.tapes 2).head by simpa using hcfg.queryHead.symm,
        tape_step_read_self]
      simp [List.getElem?_eq_getElem hi]
    · rw [tape_step_read_ne]
      · rw [hcfg.queryRead]
        by_cases hj : j < i
        · have hj' : j < i + 1 := by omega
          simp [hj, hj']
        · have hj' : ¬ j < i + 1 := by omega
          simp [hj, hj']
      · rw [hcfg.queryHead]
        exact_mod_cast (show j + 1 ≠ i + 1 by omega)

lemma oracleIdentity_copy_run (A : Language) (x : Word) (i : ℕ) (hi : i ≤ x.length) :
    CopyInvariant x i (machineRun oracleIdentityMachine A x [] (i + 1)) := by
  induction i with
  | zero => exact oracleIdentity_initial A x
  | succ i ih =>
      rw [machineRun_succ]
      exact oracleIdentity_copy_step A x i (by omega) _ (ih (by omega))

lemma oracleIdentity_answer (A : Language) (x : Word) :
    (machineRun oracleIdentityMachine A x [] (x.length + 3)).answer = some (@decide (A x) (Classical.propDecidable (A x))) := by
  classical
  let cfg := machineRun oracleIdentityMachine A x [] (x.length + 1)
  have hc : CopyInvariant x x.length cfg := oracleIdentity_copy_run A x x.length le_rfl
  have hin : (cfg.tapes 0).read (cfg.tapes 0).head = .blank := by
    rw [hc.inputHead, hc.inputRead]
    simpa only [Nat.cast_add, Nat.cast_one, tape_input_read, dif_neg (by omega : ¬ x.length < x.length)]
  have hword : (cfg.tapes 2).word = x := by
    apply tape_word_of_reads
    intro i
    rw [hc.queryRead]
    split_ifs with hi
    · rw [List.getElem?_eq_getElem hi]
      rfl
    · rfl
  rw [show x.length + 3 = (x.length + 1) + 1 + 1 by omega,
    machineRun_succ, machineRun_succ]
  change (machineStep oracleIdentityMachine A (machineStep oracleIdentityMachine A cfg)).answer = _
  by_cases hx : A x <;>
    simp [machineStep, oracleIdentityMachine, hc.state, hc.answer, hin, hword, hx]

lemma oracle_inOracleP (A : Language) : InOracleP A A := by
  classical
  refine ⟨oracleIdentityMachine, 4, 1, ?_⟩
  intro x
  refine ⟨decide (A x), ?_, by simp⟩
  have hle : x.length + 3 ≤ polyBound 4 1 x.length := by simp [polyBound]; omega
  have hhalt : (machineRun oracleIdentityMachine A x [] (x.length + 3)).answer.isSome := by
    rw [oracleIdentity_answer]
    rfl
  have heq := machineRun_halted_persistent oracleIdentityMachine A x [] (x.length + 3)
    (polyBound 4 1 x.length - (x.length + 3)) hhalt
  rw [Nat.add_sub_of_le hle] at heq
  rw [heq, oracleIdentity_answer]

lemma AtCHLevel.succ {A : Language} {j : ℕ} (hA : AtCHLevel j A) : AtCHLevel (j + 1) A :=
  ⟨A, hA, (oracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
namespace APSCounting893.Main
lemma AtCHLevel.mono_level {A : Language} {j k : ℕ} (hA : AtCHLevel j A) (h : j ≤ k) :
    AtCHLevel k A := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction s with
  | zero=>exact hA
  | succ s ih=>
    simpa only [Nat.add_succ] using ih.succ
lemma same_level_binary_join (j : ℕ) (A B : Language)
    (hA : AtCHLevel j A) (hB : AtCHLevel j B) :
    InCountingHierarchy (fun w : Word=>if w.headD false then A w.tail else B w.tail) := by
  induction j generalizing A B with
  | zero=>
    have hPA : InOracleP (fun _=>False) A:=hA
    have hPB : InOracleP (fun _=>False) B:=hB
    have hFalse : InCountingHierarchy (fun _ : Word=>False):=by
      simpa only [Bool.false_eq_true] using constant_inCountingHierarchy false
    exact oracle_pp_binary_join hFalse hPA.inOraclePP hPB.inOraclePP
  | succ j ih=>
    obtain ⟨A0,hA0,hPP0⟩:=hA
    obtain ⟨B0,hB0,hPP1⟩:=hB
    let J : Language:=fun q=>if q.headD false then A0 q.tail else B0 q.tail
    have hJ : InCountingHierarchy J:=ih A0 B0 hA0 hB0
    have hOracle0 : (fun q=>J (true::q))=A0:=by
      funext q
      simp only [J,List.headD_cons,List.tail_cons,if_true]
    have hOracle1 : (fun q=>J (false::q))=B0:=by
      funext q
      simp only [J,List.headD_cons,List.tail_cons,Bool.false_eq_true,if_false]
    have hP0 : InOraclePP (fun q=>J (true::q)) A:=by
      rw [hOracle0]
      exact hPP0
    have hP1 : InOraclePP (fun q=>J (false::q)) B:=by
      rw [hOracle1]
      exact hPP1
    exact oracle_pp_binary_join hJ hP0 hP1
lemma counting_hierarchy_binary_join (A B : Language)
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun w : Word=>if w.headD false then A w.tail else B w.tail) := by
  obtain ⟨j,hj⟩:=hA
  obtain ⟨k,hk⟩:=hB
  exact same_level_binary_join (max j k) A B
    (hj.mono_level (Nat.le_max_left j k)) (hk.mono_level (Nat.le_max_right j k))
end APSCounting893.Main
end Component_44

section Component_45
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
end Component_45

section Component_46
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
end Component_46

section Component_47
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
end Component_47

section Component_48
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma counting_hierarchy_intersection_proof (A B : Language)
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x : Word=>A x ∧ B x) := by
  let J : Language:=fun w=>if w.headD false then A w.tail else B w.tail
  obtain ⟨j,hJ⟩:InCountingHierarchy J:=counting_hierarchy_binary_join A B hA hB
  have hCond : ComputableTidilyInPolyTime (fun x : Word=>[false,false,true]++x) encBits encBits:=
    bitsAppend (const [false,false,true]) (id' (encIn:=encBits))
  have hLeft : ComputableTidilyInPolyTime (fun x : Word=>[false,false,false]++x) encBits encBits:=
    bitsAppend (const [false,false,false]) (id' (encIn:=encBits))
  have hAnd:=hJ.tagged.native_mux_preimages
    (fun x=>[false,false,true]++x) (fun x=>[false,false,false]++x) (fun _=>[true,false])
    hCond hLeft (const [true,false])
  have hLanguage :
      (fun x=>(taggedOracle J ([false,false,true]++x) ∧ taggedOracle J ([false,false,false]++x)) ∨
        (¬taggedOracle J ([false,false,true]++x) ∧ taggedOracle J [true,false]))=
      (fun x : Word=>A x ∧ B x) := by
    funext x
    apply propext
    simp only [taggedOracle,List.cons_append,List.nil_append,J,List.headD_cons,List.tail_cons,
      Bool.false_eq_true,if_false,if_true,and_false,or_false]
  rw [hLanguage] at hAnd
  exact ⟨(j+1)+4,hAnd⟩
end APSCounting893.Main
end Component_48

open APSCounting893.Main
theorem solution (A B : Language)
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x : Word=>A x ∧ B x) := by
  exact counting_hierarchy_intersection_proof A B hA hB
