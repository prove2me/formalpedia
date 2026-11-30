-- Prove2me | solution 1 for APSCounting893.Main.uniform_new_prime_base_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:38:43.836978+00:00
-- url     : https://prove2.me/submissions/9ebf5780-cac8-4696-8bb1-f4dcc275d0a8

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_72.hex_c8.Def_APSCounting893_Main_CRTExtensionCandidates
import Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_08.hex_80.Def_APSCounting893_Main_ExtendedCRTPrimeProducts
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import Theorems.hex_33.hex_ab.Thm_APSCounting893_Main_bounded_least_witness_graph_in_ch
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_40.hex_9a.Thm_APSCounting893_Main_uniform_extended_crt_comparison
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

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
end Component_0

section Component_1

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
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def crtCertRoot (q : Word) : Word := Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe q)
def crtCertData (q : Word) : Word := (crtCertRoot q).tail
def crtCertValue (q : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe q))
def crtCertWidth (u v : ℕ) (q : Word) : ℕ := polyBound u v (crtCertRoot q).length
def crtCertA (u v : ℕ) (q : Word) : ℕ := crtPackA (crtCertWidth u v q) (crtCertValue q)
def crtCertU (u v : ℕ) (q : Word) : ℕ := crtPackC (crtCertWidth u v q) (crtCertValue q)
def crtCertInv (u v : ℕ) (q : Word) : ℕ := crtPackH (crtCertWidth u v q) (crtCertValue q)

def crtCertGuard (u v : ℕ) (P : Word → ℕ) (check : Word × (ℕ × (ℕ × ℕ)) → Bool) (q : Word) : Bool :=
  let x := crtCertData q
  let p := P x
  decide (crtCertA u v q < p) &&
    (decide (crtCertU u v q < p) &&
      (decide (crtCertInv u v q < p) && check (x,(crtCertA u v q,(crtCertU u v q,crtCertInv u v q)))))

def crtCertQuery (u v : ℕ) (P : Word → ℕ) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) (q : Word) : Word :=
  if (crtCertRoot q).headD false then
    [false,false]++Turing.MultiTapeTM.frame (crtCertData q)++(crtCertValue q).bits
  else if crtCertGuard u v P check q then
    let sel := ofBits (Turing.MultiTapeTM.dropFrame q)
    if sel=0 then queryA (crtCertData q,crtCertA u v q)
    else if sel=1 then queryU (crtCertData q,crtCertU u v q)
    else if sel=2 then queryActive (crtCertData q) else [true,true]
  else [true,false]

def crtCertLanguage (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) : Language := fun root =>
  ∀ sel : Word,sel.length=2 →
    taggedOracle (NaturalGraphLanguage H)
      (crtCertQuery u v P check queryA queryU queryActive (pairWord root sel))

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crtCertQuery_carry (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (x : Word) (n : ℕ) (sel : Word) :
    taggedOracle (NaturalGraphLanguage H) (crtCertQuery u v P check queryA queryU queryActive
      (pairWord (Turing.MultiTapeTM.frame (true::x)++n.bits) sel)) ↔ H x=n := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [crtCertQuery,crtCertRoot,crtCertData,crtCertValue,unframe_pairWord,dropFrame_pairWord,
    unframe_frame_append,dropFrame_frame_append,List.headD_cons,List.tail_cons,ite_true,
    List.append_assoc,List.cons_append,List.nil_append,taggedOracle,NaturalGraphLanguage,hbits]

lemma crt_tagged_select (A : Language) (g : Bool) (s : ℕ) (qA qU qP : Word) :
    taggedOracle A (if g then if s=0 then qA else if s=1 then qU else if s=2 then qP
      else [true,true] else [true,false]) ↔
      g=true ∧ (if s=0 then taggedOracle A qA else if s=1 then taggedOracle A qU
        else if s=2 then taggedOracle A qP else True) := by
  cases g <;> by_cases h0 : s=0 <;> by_cases h1 : s=1 <;> by_cases h2 : s=2 <;>
    simp [h0,h1,h2,taggedOracle]

lemma crtCertQuery_compute_word (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (x : Word) (n : ℕ) (sel : Word) :
    let W := polyBound u v (false::x).length
    let a := crtPackA W n
    let c := crtPackC W n
    let h := crtPackH W n
    crtCertQuery u v P check queryA queryU queryActive
      (pairWord (Turing.MultiTapeTM.frame (false::x)++n.bits) sel)=
      if decide (a < P x) && (decide (c < P x) && (decide (h < P x) && check (x,(a,(c,h)))))
      then if ofBits sel=0 then queryA (x,a)
        else if ofBits sel=1 then queryU (x,c) else if ofBits sel=2 then queryActive x else [true,true]
      else [true,false] := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [crtCertQuery,crtCertGuard,crtCertA,crtCertU,crtCertInv,crtCertWidth,crtCertRoot,
    crtCertData,crtCertValue,unframe_pairWord,dropFrame_pairWord,unframe_frame_append,
    dropFrame_frame_append,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,hbits]

lemma crtCertQuery_compute (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (x : Word) (n : ℕ) (sel : Word) :
    let W := polyBound u v (false::x).length
    let a := crtPackA W n
    let c := crtPackC W n
    let h := crtPackH W n
    taggedOracle (NaturalGraphLanguage H) (crtCertQuery u v P check queryA queryU queryActive
      (pairWord (Turing.MultiTapeTM.frame (false::x)++n.bits) sel)) ↔
      (a < P x ∧ c < P x ∧ h < P x ∧ check (x,(a,(c,h)))=true) ∧
      (if ofBits sel=0 then taggedOracle (NaturalGraphLanguage H) (queryA (x,a))
       else if ofBits sel=1 then taggedOracle (NaturalGraphLanguage H) (queryU (x,c))
       else if ofBits sel=2 then taggedOracle (NaturalGraphLanguage H) (queryActive x) else True) := by
  dsimp only
  rw [crtCertQuery_compute_word,crt_tagged_select]
  simp only [Bool.and_eq_true,decide_eq_true_eq]

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crt_forall_two_bits (P : Word → Prop) :
    (∀ w : Word,w.length=2 → P w) ↔
      P [false,false] ∧ P [true,false] ∧ P [false,true] ∧ P [true,true] := by
  constructor
  · intro h
    exact ⟨h _ rfl,h _ rfl,h _ rfl,h _ rfl⟩
  · rintro ⟨h00,h10,h01,h11⟩ w hw
    rcases w with _|⟨a,w⟩
    · simp at hw
    rcases w with _|⟨b,w⟩
    · simp at hw
    rcases w with _|⟨c,w⟩
    · cases a <;> cases b <;> assumption
    · simp at hw

lemma crtCertLanguage_carry (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) (x : Word) (n : ℕ) :
    crtCertLanguage H u v P check queryA queryU queryActive
      (Turing.MultiTapeTM.frame (true::x)++n.bits) ↔ H x=n := by
  unfold crtCertLanguage
  constructor
  · intro hall
    exact (crtCertQuery_carry H u v P check queryA queryU queryActive x n [false,false]).mp
      (hall _ rfl)
  · intro he sel _
    exact (crtCertQuery_carry H u v P check queryA queryU queryActive x n sel).mpr he

lemma crtCertLanguage_compute (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) (x : Word) (n : ℕ) :
    let W := polyBound u v (false::x).length
    let a := crtPackA W n
    let c := crtPackC W n
    let h := crtPackH W n
    crtCertLanguage H u v P check queryA queryU queryActive
      (Turing.MultiTapeTM.frame (false::x)++n.bits) ↔
      (a < P x ∧ c < P x ∧ h < P x ∧ check (x,(a,(c,h)))=true) ∧
        taggedOracle (NaturalGraphLanguage H) (queryA (x,a)) ∧
        taggedOracle (NaturalGraphLanguage H) (queryU (x,c)) ∧
        taggedOracle (NaturalGraphLanguage H) (queryActive x) := by
  dsimp only
  unfold crtCertLanguage
  rw [crt_forall_two_bits]
  simp only [crtCertQuery_compute]
  norm_num [ofBits]
  tauto

end APSCounting893.Main
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def naturalLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let witnessWord := Turing.MultiTapeTM.dropFrame z
  if ofBits (Turing.MultiTapeTM.dropFrame whole)<ofBits witnessWord then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe whole)++witnessWord
  else [true,false]

lemma native_naturalLessQuery : ComputableTidilyInPolyTime naturalLessQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have ht := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hv := bitsToNat.comp hw
  have hcmp := binary_lt' ht hv
  have hdomain := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hyes := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hdomain) hw)
  have hh := ite_decide hcmp hyes (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalLessQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalGraphLanguage F) (naturalLessQuery (pairWord z w)) ↔
      ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w ∧
        F (Turing.MultiTapeTM.unframe z)=ofBits w := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalLessQuery,unframe_frame_append,dropFrame_frame_append]
  by_cases h : ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w
  · simp [h,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp [h,taggedOracle]

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

def smallSumQuery (a b c d : ℕ) (z : Word) : Word :=
  let countInput := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe countInput
  let w := Turing.MultiTapeTM.dropFrame z
  let r := polyBound a b x.length
  let s := polyBound c d x.length
  if r+s≤w.length ∧ (w.drop (r+s)).all (!·)=true then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.frame x++w.take r)++
      (w.drop r).take s
  else [true,false]

lemma native_smallSumQuery (a b c d : ℕ) : ComputableTidilyInPolyTime
    (smallSumQuery a b c d) encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have hn := length_bits.comp hx
  have hr := (native_polyBound_unary a b).comp hn
  have hs := (native_polyBound_unary c d).comp hn
  have htotal := unary_add.comp (hr.prod hs)
  have hlength := length_bits.comp hw
  have hlengthok := unary_le' htotal hlength
  have hpad := bitsDropWithInput hw htotal
  have hbitsok := allWithEncoding (encA:=encBool) (encL:=encBits)
    (bool_not.comp (snd encBits encBool)) (id' (encIn:=encBits)) hpad
  have hguard := decide_and hlengthok (decide_eq' hbitsok (const true))
  have hindex := bitsTakeWithInput hw hr
  have hvalue := bitsTakeWithInput (bitsDropWithInput hw hr) hs
  have hterm := bitsAppend ((bitsFrame encBits).comp hx) hindex
  have hquery := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hterm) hvalue)
  have hh := ite_decide hguard hquery (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_crtPackA {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackA (W x) (v x)) encA encNat :=
  (binary_mod' hv (binary_two_pow.comp hW)).of_enc_eq
    (fun x => by unfold crtPackA;rfl)

lemma native_crtPackC {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackC (W x) (v x)) encA encNat := by
  have hU := binary_two_pow.comp hW
  exact (binary_mod' (binary_div' hv hU) hU).of_enc_eq
    (fun x => by unfold crtPackC;rfl)

lemma native_crtPackH {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackH (W x) (v x)) encA encNat := by
  have hU := binary_two_pow.comp hW
  exact (binary_div' hv (binary_mul' hU hU)).of_enc_eq
    (fun x => by unfold crtPackH;rfl)

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] crtCertRoot crtCertData crtCertValue crtCertWidth crtCertA crtCertU crtCertInv

lemma native_crtCertRoot : ComputableTidilyInPolyTime crtCertRoot encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe).of_enc_eq
    (fun q => by unfold crtCertRoot;rfl)

lemma native_crtCertData : ComputableTidilyInPolyTime crtCertData encBits encBits :=
  (bitsTail.comp native_crtCertRoot).of_enc_eq (fun q => by unfold crtCertData;rfl)

lemma native_crtCertValue : ComputableTidilyInPolyTime crtCertValue encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    ComputableTidilyInPolyTime.unframe)).of_enc_eq (fun q => by unfold crtCertValue;rfl)

lemma native_crtCertWidth (u v : ℕ) :
    ComputableTidilyInPolyTime (crtCertWidth u v) encBits encUnary :=
  ((native_polyBound_unary u v).comp (length_bits.comp native_crtCertRoot)).of_enc_eq
    (fun q => by unfold crtCertWidth;rfl)

lemma native_crtCertA (u v : ℕ) : ComputableTidilyInPolyTime (crtCertA u v) encBits encNat :=
  (native_crtPackA (native_crtCertWidth u v) native_crtCertValue).of_enc_eq
    (fun q => by unfold crtCertA;rfl)

lemma native_crtCertU (u v : ℕ) : ComputableTidilyInPolyTime (crtCertU u v) encBits encNat :=
  (native_crtPackC (native_crtCertWidth u v) native_crtCertValue).of_enc_eq
    (fun q => by unfold crtCertU;rfl)

lemma native_crtCertInv (u v : ℕ) : ComputableTidilyInPolyTime (crtCertInv u v) encBits encNat :=
  (native_crtPackH (native_crtCertWidth u v) native_crtCertValue).of_enc_eq
    (fun q => by unfold crtCertInv;rfl)

lemma native_crtCertGuard (u v : ℕ) (P : Word → ℕ)
    (hP : ComputableTidilyInPolyTime P encBits encNat) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool) :
    ComputableTidilyInPolyTime (crtCertGuard u v P check) encBits encBool := by
  have hp := hP.comp native_crtCertData
  have ha := native_crtCertA u v
  have hu := native_crtCertU u v
  have hh := native_crtCertInv u v
  have hc := hcheck.comp (native_crtCertData.prod (ha.prod (hu.prod hh)))
  exact (bool_and' (binary_lt' ha hp)
    (bool_and' (binary_lt' hu hp) (bool_and' (binary_lt' hh hp) hc))).of_enc_eq
      (fun q => by unfold crtCertGuard;rfl)

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] crtCertRoot crtCertData crtCertValue crtCertGuard crtCertQuery
  crtCertA crtCertU crtCertInv crtCertWidth

lemma native_crtCertQuery (u v : ℕ) (P : Word → ℕ)
    (hP : ComputableTidilyInPolyTime P encBits encNat) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hActive : ComputableTidilyInPolyTime queryActive encBits encBits) :
    ComputableTidilyInPolyTime (crtCertQuery u v P check queryA queryU queryActive) encBits encBits := by
  have hx := native_crtCertData
  have ha := native_crtCertA u v
  have hu := native_crtCertU u v
  have hsel := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hbody := ite_decide (decide_eq' hsel (const 0)) (hA.comp (hx.prod ha))
    (ite_decide (decide_eq' hsel (const 1)) (hU.comp (hx.prod hu))
      (ite_decide (decide_eq' hsel (const 2)) (hActive.comp hx) (const [true,true])))
  have hcarry := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp native_crtCertValue))
  have hmode := (headD (encA:=encBool) (encL:=encBits) false).comp native_crtCertRoot
  exact (hmode.cond hcarry ((native_crtCertGuard u v P hP check hcheck).cond hbody
    (const [true,false]))).of_enc_eq (fun q => by unfold crtCertQuery;rfl)

lemma AtCHLevel.crt_certificate_language {H : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (u v : ℕ) (P : Word → ℕ)
    (hP : ComputableTidilyInPolyTime P encBits encNat) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hActive : ComputableTidilyInPolyTime queryActive encBits encBits) :
    AtCHLevel (j+3) (crtCertLanguage H u v P check queryA queryU queryActive) := by
  have hh := hG.native_tagged_forall (crtCertQuery u v P check queryA queryU queryActive)
    (native_crtCertQuery u v P hP check hcheck queryA queryU queryActive hA hU hActive).computableInPolyTime
    2 0 (by decide)
  unfold crtCertLanguage
  simpa only [polyBound,pow_zero,mul_one] using hh

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPack_decode (W a c h : ℕ) (ha : a < 2^W) (hc : c < 2^W) :
    crtPackA W (crtPack W a c h)=a ∧
      crtPackC W (crtPack W a c h)=c ∧ crtPackH W (crtPack W a c h)=h := by
  have hu : 0 < 2^W := by positivity
  have hd : crtPack W a c h/2^W=c+2^W*h := by
    unfold crtPack
    rw [Nat.add_mul_div_left a (c+2^W*h) hu,Nat.div_eq_of_lt ha,zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [crtPackA,crtPack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · rw [crtPackC,hd]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  · rw [crtPackH,←Nat.div_div_eq_div_mul,hd,
      Nat.add_mul_div_left c h hu,Nat.div_eq_of_lt hc,zero_add]

lemma crtPack_reconstruct (W v : ℕ) :
    crtPack W (crtPackA W v) (crtPackC W v) (crtPackH W v)=v := by
  unfold crtPack crtPackA crtPackC crtPackH
  rw [←Nat.div_div_eq_div_mul,Nat.mod_add_div,Nat.mod_add_div]

lemma crtPack_fields_injective (W v w : ℕ)
    (ha : crtPackA W v=crtPackA W w) (hc : crtPackC W v=crtPackC W w)
    (hh : crtPackH W v=crtPackH W w) : v=w := by
  rw [←crtPack_reconstruct W v,←crtPack_reconstruct W w,ha,hc,hh]

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPack_lt (W a c h : ℕ) (ha : a < 2^W) (hc : c < 2^W) (hh : h < 2^W) :
    crtPack W a c h < 2^(3*W) := by
  let U := 2^W
  have hU : 0 < U := by dsimp [U];positivity
  have hm1 : U*(h+1) ≤ U*U := Nat.mul_le_mul_left U (Nat.succ_le_of_lt hh)
  have hi : c+U*h < U^2 := by dsimp only [U] at *;nlinarith
  have hm2 : U*((c+U*h)+1) ≤ U*U^2 :=
    Nat.mul_le_mul_left U (Nat.succ_le_of_lt hi)
  have ho : a+U*(c+U*h) < U^3 := by dsimp only [U] at *;nlinarith
  have he : U^3=2^(3*W) := by
    dsimp only [U]
    rw [←pow_mul,Nat.mul_comm W 3]
  exact ho.trans_eq he

lemma crtPack_bits_bound (W a c h : ℕ) (ha : a < 2^W) (hc : c < 2^W) (hh : h < 2^W) :
    (crtPack W a c h).bits.length ≤ 3*W := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (crtPack_lt W a c h ha hc hh)

lemma crtPack_pos_of_inverse (W a c h p : ℕ) (hi : (c*h)%p=1) :
    0 < crtPack W a c h := by
  have hh : 0 < h := by
    by_contra hn
    have he : h=0 := by omega
    rw [he,Nat.mul_zero,Nat.zero_mod] at hi
    omega
  unfold crtPack
  positivity

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crt_boundedLeast_lt (A : Language) (a b : ℕ) (x : Word) :
    boundedLeastValue A a b x < 2^polyBound a b x.length := by
  classical
  unfold boundedLeastValue
  split_ifs with h
  · exact (Nat.find_spec h).1
  · positivity

lemma crt_boundedLeast_unique (A : Language) (a b : ℕ) (x : Word) (v : ℕ)
    (hv : v < 2^polyBound a b x.length)
    (hA : A (Turing.MultiTapeTM.frame x++v.bits))
    (huniq : ∀ n : ℕ,A (Turing.MultiTapeTM.frame x++n.bits) → n=v) :
    boundedLeastValue A a b x=v := by
  classical
  have hex : ∃ n : ℕ,n < 2^polyBound a b x.length ∧
      A (Turing.MultiTapeTM.frame x++n.bits) := ⟨v,hv,hA⟩
  unfold boundedLeastValue
  rw [dif_pos hex]
  exact huniq _ (Nat.find_spec hex).2

lemma crt_boundedLeast_empty (A : Language) (a b : ℕ) (x : Word)
    (hA : ∀ n : ℕ,¬A (Turing.MultiTapeTM.frame x++n.bits)) :
    boundedLeastValue A a b x=0 := by
  classical
  have hn : ¬∃ n : ℕ,n < 2^polyBound a b x.length ∧
      A (Turing.MultiTapeTM.frame x++n.bits) := by
    rintro ⟨n,_,hn⟩
    exact hA n hn
  unfold boundedLeastValue
  rw [dif_neg hn]

lemma crt_selection_search_bound (e f u v n : ℕ) :
    polyBound e f n ≤ polyBound (e+3*u) (max f v) n ∧
    3*polyBound u v n ≤ polyBound (e+3*u) (max f v) n := by
  constructor
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (le_max_left f v))
  · simp only [polyBound]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (le_max_right f v))

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crt_certificate_selection_on_promises (H A U P : Word → ℕ) (Active Valid : Word → Prop)
    (u v e f j : ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hP : ComputableTidilyInPolyTime P encBits encNat)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool)
    (hQA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hQU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hQP : ComputableTidilyInPolyTime queryActive encBits encBits)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hWidth : ∀ x,P x < 2^polyBound u v (false::x).length)
    (hA : ∀ x a,taggedOracle (NaturalGraphLanguage H) (queryA (x,a)) ↔ A x=a)
    (hU : ∀ x c,taggedOracle (NaturalGraphLanguage H) (queryU (x,c)) ↔ U x=c)
    (hActive : ∀ x,taggedOracle (NaturalGraphLanguage H) (queryActive x) ↔ Active x)
    (hex : ∀ x,Valid x → Active x → A x < P x ∧ U x < P x ∧
      ∃ h,h < P x ∧ check (x,(A x,(U x,h)))=true)
    (hunique : ∀ x,Valid x → Active x → ∀ h₁ h₂,h₁ < P x → h₂ < P x →
      check (x,(A x,(U x,h₁)))=true → check (x,(A x,(U x,h₂)))=true → h₁=h₂) :
    ∃ K : Word → ℕ,
      AtCHLevel (j+11) (NaturalGraphLanguage K) ∧
      (∀ x,(K x).bits.length ≤ polyBound (e+3*u) (max f v) x.length) ∧
      (∀ x,K (true::x)=H x) ∧
      (∀ x,Valid x → Active x → ∃ h,h < P x ∧ check (x,(A x,(U x,h)))=true ∧
        K (false::x)=crtPack (polyBound u v (false::x).length) (A x) (U x) h) ∧
      (∀ x,¬Active x → K (false::x)=0) := by
  let Lang := crtCertLanguage H u v P check queryA queryU queryActive
  let a := e+3*u
  let b := max f v
  let K := boundedLeastValue Lang a b
  have hLang : AtCHLevel (j+3) Lang :=
    hG.crt_certificate_language u v P hP check hcheck queryA queryU queryActive hQA hQU hQP
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using bounded_least_witness_graph_in_ch Lang (j+3) a b hLang
  · intro x
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (crt_boundedLeast_lt Lang a b x)
  · intro x
    apply crt_boundedLeast_unique Lang a b (true::x) (H x)
    · apply Nat.size_le.mp
      rw [←Nat.size_eq_bits_len]
      apply (hH x).trans
      apply (Nat.mul_le_mul_left e (Nat.pow_le_pow_left (by simp : x.length+1 ≤ (true::x).length+1) f)).trans
      exact (crt_selection_search_bound e f u v (true::x).length).1
    · exact (crtCertLanguage_carry H u v P check queryA queryU queryActive x (H x)).mpr rfl
    · intro n hn
      exact ((crtCertLanguage_carry H u v P check queryA queryU queryActive x n).mp hn).symm
  · intro x hv hx
    obtain ⟨ha,hc,h,hh,hi⟩ := hex x hv hx
    let W := polyBound u v (false::x).length
    let z := crtPack W (A x) (U x) h
    have hAW : A x < 2^W := ha.trans (hWidth x)
    have hUW : U x < 2^W := hc.trans (hWidth x)
    have hhW : h < 2^W := hh.trans (hWidth x)
    have hdec := crtPack_decode W (A x) (U x) h hAW hUW
    refine ⟨h,hh,hi,?_⟩
    apply crt_boundedLeast_unique Lang a b (false::x) z
    · exact (crtPack_lt W (A x) (U x) h hAW hUW hhW).trans_le
        (Nat.pow_le_pow_right (by decide) (crt_selection_search_bound e f u v (false::x).length).2)
    · apply (crtCertLanguage_compute H u v P check queryA queryU queryActive x z).mpr
      change (crtPackA W z < P x ∧ crtPackC W z < P x ∧ crtPackH W z < P x ∧
        check (x,(crtPackA W z,(crtPackC W z,crtPackH W z)))=true) ∧ _
      change crtPackA W z=A x ∧ _ at hdec
      rw [hdec.1,hdec.2.1,hdec.2.2]
      exact ⟨⟨ha,hc,hh,hi⟩,(hA x _).mpr rfl,(hU x _).mpr rfl,(hActive x).mpr hx⟩
    · intro n hn
      have hn' := (crtCertLanguage_compute H u v P check queryA queryU queryActive x n).mp hn
      have hna : crtPackA W n=A x := ((hA x _).mp hn'.2.1).symm
      have hnu : crtPackC W n=U x := ((hU x _).mp hn'.2.2.1).symm
      have hnc := hn'.1.2.2.2
      rw [hna,hnu] at hnc
      have hnh : crtPackH W n=h := hunique x hv hx _ h hn'.1.2.2.1 hh hnc hi
      rw [←crtPack_reconstruct W n,hna,hnu,hnh]
  · intro x hx
    apply crt_boundedLeast_empty Lang a b (false::x)
    intro n hn
    exact hx ((hActive x).mp
      ((crtCertLanguage_compute H u v P check queryA queryU queryActive x n).mp hn).2.2.2)

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def extendedCRTWord (z : Word) : Word := Turing.MultiTapeTM.unframe z
def extendedCRTBound (z : Word) : ℕ := ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame z))
def extendedCRTExtra (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame z)))
def extendedCRTModulus (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame z)))
def extendedCRTRawExclude (z : Word) : ℕ :=
  if extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z then 0 else extendedCRTModulus z
def extendedCRTFactor (z : Word) : ℕ :=
  if extendedCRTExtra z=0 ∨ extendedCRTModulus z=extendedCRTExtra z then 1 else extendedCRTExtra z

def extendedCRTRawCofactorWord (z : Word) : Word :=
  true::pairWord (true::false::pairWord (extendedCRTBound z).bits (extendedCRTRawExclude z).bits)
    (extendedCRTModulus z).bits

def extendedCRTQueryU (q : Word × ℕ) : Word :=
  [false,false]++Turing.MultiTapeTM.frame (extendedCRTRawCofactorWord q.1)++q.2.bits

def extendedCRTQueryActive (deltaP : ℕ × ℕ → Word) (z : Word) : Word :=
  if extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z then
    if extendedCRTModulus z=2 then [true,true]
    else [false,false]++Turing.MultiTapeTM.frame (deltaP (extendedCRTModulus z,extendedCRTModulus z))++(1 : ℕ).bits
  else [false,false]++Turing.MultiTapeTM.frame (deltaP (extendedCRTBound z,extendedCRTModulus z))++(1 : ℕ).bits

def extendedCRTInverseCheck (q : Word × (ℕ × (ℕ × ℕ))) : Bool :=
  decide ((((q.2.2.1*extendedCRTFactor q.1)%extendedCRTModulus q.1)*q.2.2.2)%extendedCRTModulus q.1=1)

lemma extendedCRT_decode (w : Word) (B q p : ℕ) :
    let z := pairWord w (pairWord B.bits (pairWord q.bits p.bits))
    extendedCRTWord z=w ∧ extendedCRTBound z=B ∧ extendedCRTExtra z=q ∧ extendedCRTModulus z=p := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [extendedCRTWord,extendedCRTBound,extendedCRTExtra,extendedCRTModulus,
    unframe_pairWord,dropFrame_pairWord,hbits,and_self]

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] extendedCRTWord extendedCRTBound extendedCRTExtra extendedCRTModulus
  extendedCRTRawExclude extendedCRTFactor extendedCRTRawCofactorWord extendedCRTQueryU extendedCRTQueryActive extendedCRTInverseCheck

lemma native_extendedCRTWord : ComputableTidilyInPolyTime extendedCRTWord encBits encBits :=
  ComputableTidilyInPolyTime.unframe.of_enc_eq (fun _ => by unfold extendedCRTWord;rfl)
lemma native_extendedCRTBound : ComputableTidilyInPolyTime extendedCRTBound encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.dropFrame)).of_enc_eq
    (fun _ => by unfold extendedCRTBound;rfl)
lemma native_extendedCRTExtra : ComputableTidilyInPolyTime extendedCRTExtra encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp (ComputableTidilyInPolyTime.dropFrame.comp
    ComputableTidilyInPolyTime.dropFrame))).of_enc_eq (fun _ => by unfold extendedCRTExtra;rfl)
lemma native_extendedCRTModulus : ComputableTidilyInPolyTime extendedCRTModulus encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp (ComputableTidilyInPolyTime.dropFrame.comp
    ComputableTidilyInPolyTime.dropFrame))).of_enc_eq (fun _ => by unfold extendedCRTModulus;rfl)

lemma native_extendedCRTRawExclude : ComputableTidilyInPolyTime extendedCRTRawExclude encBits encNat := by
  have hnonzero : ComputableTidilyInPolyTime (fun z => decide (extendedCRTExtra z≠0)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 0))
  exact (ite_decide (decide_and hnonzero (decide_eq' native_extendedCRTModulus native_extendedCRTExtra))
    (const 0) native_extendedCRTModulus).of_enc_eq (fun _ => by unfold extendedCRTRawExclude;rfl)

lemma native_extendedCRTFactor : ComputableTidilyInPolyTime extendedCRTFactor encBits encNat :=
  (ite_decide (decide_or (decide_eq' native_extendedCRTExtra (const 0))
    (decide_eq' native_extendedCRTModulus native_extendedCRTExtra)) (const 1) native_extendedCRTExtra).of_enc_eq
      (fun _ => by unfold extendedCRTFactor;rfl)

lemma native_extendedCRTRawCofactorWord : ComputableTidilyInPolyTime extendedCRTRawCofactorWord encBits encBits := by
  have hb := natBits.comp native_extendedCRTBound
  have he := natBits.comp native_extendedCRTRawExclude
  have hp := natBits.comp native_extendedCRTModulus
  have hpair := bitsAppend ((bitsFrame encBits).comp hb) he
  have htag := bitsCons (const true) (bitsCons (const false) hpair)
  exact (bitsCons (const true) (bitsAppend ((bitsFrame encBits).comp htag) hp)).of_enc_eq
    (fun _ => by unfold extendedCRTRawCofactorWord;rfl)

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] extendedCRTQueryU extendedCRTQueryActive extendedCRTInverseCheck

lemma native_extendedCRTQueryU : ComputableTidilyInPolyTime extendedCRTQueryU (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hc := native_extendedCRTRawCofactorWord.comp hi.fst'
  exact (bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hc)
    (natBits.comp hi.snd'))).of_enc_eq (fun _ => by unfold extendedCRTQueryU;rfl)

lemma native_extendedCRTQueryActive (deltaP : ℕ × ℕ → Word)
    (hP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits) :
    ComputableTidilyInPolyTime (extendedCRTQueryActive deltaP) encBits encBits := by
  have hnonzero : ComputableTidilyInPolyTime (fun z => decide (extendedCRTExtra z≠0)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 0))
  have hguard := decide_and hnonzero (decide_eq' native_extendedCRTModulus native_extendedCRTExtra)
  have hbase := hP.comp (native_extendedCRTBound.prod native_extendedCRTModulus)
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hbase) (const (1 : ℕ).bits))
  have hnewbase := hP.comp (native_extendedCRTModulus.prod native_extendedCRTModulus)
  have hnewquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hnewbase) (const (1 : ℕ).bits))
  have hnew := ite_decide (decide_eq' native_extendedCRTModulus (const 2)) (const [true,true]) hnewquery
  exact (ite_decide hguard hnew hquery).of_enc_eq
    (fun _ => by unfold extendedCRTQueryActive;rfl)

lemma native_extendedCRTInverseCheck : ComputableTidilyInPolyTime extendedCRTInverseCheck
    (encPair encBits (encPair encNat (encPair encNat encNat))) encBool := by
  have hi := id' (encIn:=encPair encBits (encPair encNat (encPair encNat encNat)))
  have hx := hi.fst'
  have hu := hi.snd'.snd'.fst'
  have hh := hi.snd'.snd'.snd'
  have hp := native_extendedCRTModulus.comp hx
  have hf := native_extendedCRTFactor.comp hx
  have hc := binary_mod' (binary_mul' hu hf) hp
  exact (decide_eq' (binary_mod' (binary_mul' hc hh) hp) (const 1)).of_enc_eq
    (fun _ => by unfold extendedCRTInverseCheck;rfl)

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma crtOddPrimeModuli_mem {B p : ℕ} :
    p ∈ crtOddPrimeModuli B ↔ p ≤ B ∧ p.Prime ∧ p≠2 := by
  simp only [crtOddPrimeModuli,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

lemma crtOddPrimeCofactor_zero (B : ℕ) : crtOddPrimeCofactor B 0=crtOddPrimeProduct B := by
  unfold crtOddPrimeCofactor crtOddPrimeProduct
  rw [Finset.erase_eq_of_notMem]
  intro h
  exact (show ¬Nat.Prime 0 by decide) (crtOddPrimeModuli_mem.mp h).2.1

lemma crtOddPrimeCofactor_identity {B p : ℕ} (hp : p ∈ crtOddPrimeModuli B) :
    p*crtOddPrimeCofactor B p=crtOddPrimeProduct B :=
  Finset.mul_prod_erase (crtOddPrimeModuli B) (fun q => q) hp

lemma crtOddPrimeCofactor_coprime (B p : ℕ) (hp : p.Prime) :
    p.Coprime (crtOddPrimeCofactor B p) := by
  unfold crtOddPrimeCofactor
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
  have hqp := (crtOddPrimeModuli_mem.mp hmem).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have he : p=q := (hqp.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
  exact hne he.symm

lemma crtOddPrimeProduct_large (H : ℕ) :
    2^H ≤ crtOddPrimeProduct (crtPrimeGrid H) := by
  have hc : H ≤ (crtOddPrimeModuli (crtPrimeGrid H)).card := by
    simpa only [crtOddPrimeModuli,crtPrimeGrid,oddPrimeCount] using polynomial_odd_prime_supply H
  apply (Nat.pow_le_pow_right (by decide) hc).trans
  unfold crtOddPrimeProduct
  have hh := Finset.prod_le_prod' (s:=crtOddPrimeModuli (crtPrimeGrid H))
    (f:=fun _ => (2 : ℕ)) (g:=fun p => p)
    (fun p hp => (crtOddPrimeModuli_mem.mp hp).2.1.two_le)
  simpa only [Finset.prod_const] using hh

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtPrecision (B : ℕ) : ℕ := 4*(B+2)^2

lemma crtOddPrimeModuli_card_le (B : ℕ) : (crtOddPrimeModuli B).card ≤ B+1 := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

lemma crtOddPrimeProduct_pos (B : ℕ) : 0 < crtOddPrimeProduct B := by
  unfold crtOddPrimeProduct
  apply Finset.prod_pos
  intro p hp
  exact (crtOddPrimeModuli_mem.mp hp).2.1.pos

lemma crtOddPrimeProduct_upper (B : ℕ) : crtOddPrimeProduct B ≤ 2^((B+1)^2) := by
  have hb : ∀ p ∈ crtOddPrimeModuli B,p ≤ 2^(B+1) := by
    intro p hp
    exact ((crtOddPrimeModuli_mem.mp hp).1.trans (Nat.le_succ B)).trans Nat.lt_two_pow_self.le
  have hh := Finset.prod_le_pow_card (crtOddPrimeModuli B) (fun p => p) (2^(B+1)) hb
  apply hh.trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  simpa only [pow_two] using Nat.mul_le_mul_left (B+1) (crtOddPrimeModuli_card_le B)

lemma crtPrecision_sufficient (B : ℕ) :
    2*crtOddPrimeProduct B*((crtOddPrimeModuli B).card+1) < 2^crtPrecision B := by
  have hc : (crtOddPrimeModuli B).card+1 ≤ 2^(B+2) :=
    (Nat.add_le_add_right (crtOddPrimeModuli_card_le B) 1).trans Nat.lt_two_pow_self.le
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (crtOddPrimeProduct_upper B)) hc
  have he : 2*2^((B+1)^2)*2^(B+2)=2^((B+1)^2+B+3) := by
    change (2 : ℕ)^1*2^((B+1)^2)*2^(B+2)=_
    rw [←pow_add,←pow_add]
    congr 1
    omega
  rw [he] at hh
  apply hh.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  unfold crtPrecision
  nlinarith

lemma native_crtPrecision : ComputableTidilyInPolyTime crtPrecision encNat encNat := by
  have ht := binary_add' (id' (encIn:=encNat)) (const 2)
  exact (binary_mul' (const 4) (binary_mul' ht ht)).of_enc_eq
    (fun B => by unfold crtPrecision;congr 1;ring)

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma extendedCRTPrimeModuli_mem (B q p : ℕ) :
    p ∈ extendedCRTPrimeModuli B q ↔ (q≠0 ∧ p=q) ∨ p ∈ crtOddPrimeModuli B := by
  unfold extendedCRTPrimeModuli
  by_cases hq : q=0 <;> simp [hq,eq_comm]

lemma extendedCRTPrimeModuli_prime (B q : ℕ) (hq : ValidExtendedCRTPrime B q)
    (p : ℕ) (hp : p ∈ extendedCRTPrimeModuli B q) : p.Prime := by
  rcases (extendedCRTPrimeModuli_mem B q p).mp hp with ⟨hq0,rfl⟩|hp
  · exact (hq.resolve_left hq0).1
  · exact (crtOddPrimeModuli_mem.mp hp).2.1

lemma extendedCRTPrimeProduct_formula (B q : ℕ) (hq : ValidExtendedCRTPrime B q) :
    extendedCRTPrimeProduct B q=if q=0 then crtOddPrimeProduct B else q*crtOddPrimeProduct B := by
  unfold extendedCRTPrimeProduct extendedCRTPrimeModuli
  by_cases h0 : q=0
  · simp only [if_pos h0]
    rfl
  · have hn : q ∉ crtOddPrimeModuli B := (hq.resolve_left h0).2
    rw [if_neg h0,if_neg h0,Finset.prod_insert hn]
    rfl

lemma extendedCRTPrimeCofactor_formula (B q p : ℕ) (hq : ValidExtendedCRTPrime B q) :
    extendedCRTPrimeCofactor B q p=
      if q=0 then crtOddPrimeCofactor B p else
        if p=q then crtOddPrimeProduct B else q*crtOddPrimeCofactor B p := by
  unfold extendedCRTPrimeCofactor extendedCRTPrimeModuli
  by_cases h0 : q=0
  · simp only [if_pos h0]
    rfl
  · have hn : q ∉ crtOddPrimeModuli B := (hq.resolve_left h0).2
    rw [if_neg h0,if_neg h0]
    by_cases hpq : p=q
    · subst p
      rw [if_pos rfl,Finset.erase_insert hn]
      rfl
    · rw [if_neg hpq,Finset.erase_insert_of_ne (Ne.symm hpq)]
      rw [Finset.prod_insert (by exact fun h => hn (Finset.mem_of_mem_erase h))]
      rfl

lemma extendedCRTPrimeCofactor_coprime (B q p : ℕ) (hq : ValidExtendedCRTPrime B q)
    (hp : p ∈ extendedCRTPrimeModuli B q) : Nat.Coprime p (extendedCRTPrimeCofactor B q p) := by
  have hpp := extendedCRTPrimeModuli_prime B q hq p hp
  unfold extendedCRTPrimeCofactor
  apply Nat.Coprime.prod_right
  intro r hr
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
  have hrp := extendedCRTPrimeModuli_prime B q hq r hr
  apply hpp.coprime_iff_not_dvd.mpr
  intro hd
  have he : p=r := (hrp.eq_one_or_self_of_dvd p hd).resolve_left hpp.ne_one
  exact hne he.symm

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma modEq_finset_product {ι : Type} [DecidableEq ι] (p : ι → ℕ) (T : Finset ι)
    (hco : ∀ i ∈ T,∀ j ∈ T,i≠j → Nat.Coprime (p i) (p j)) (a b : ℕ) :
    Nat.ModEq (∏ i ∈ T,p i) a b ↔ ∀ i ∈ T,Nat.ModEq (p i) a b := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i T hi ih =>
    have hc : Nat.Coprime (p i) (∏ j ∈ T,p j) := Nat.Coprime.prod_right (fun j hj =>
      hco i (by simp) j (by simp [hj]) (fun he => hi (by simpa only [he] using hj)))
    have ht : ∀ k ∈ T,∀ j ∈ T,k≠j → Nat.Coprime (p k) (p j) :=
      fun k hk j hj hkj => hco k (by simp [hk]) j (by simp [hj]) hkj
    rw [Finset.prod_insert hi,←Nat.modEq_and_modEq_iff_modEq_mul hc,ih ht]
    simp

lemma chinese_remainder_reconstruction {ι : Type} [Fintype ι] [DecidableEq ι]
    (p h : ι → ℕ) (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (X : ℕ) (hX : X < ∏ i,p i)
    (hinv : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i)) :
    (∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j))%(∏ i,p i)=X := by
  let S := ∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j)
  have hs (i : ι) : Nat.ModEq (p i) S X := by
    have hz : (S : ZMod (p i))=(X : ZMod (p i)) := by
      dsimp only [S]
      rw [Nat.cast_sum,Finset.sum_eq_single i]
      · have hi : ((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))=1 := by
          have hh := (ZMod.natCast_eq_natCast_iff' _ _ (p i)).mpr (hinv i)
          simpa only [Nat.cast_mul,Nat.cast_one] using hh
        simp only [Nat.cast_mul,ZMod.natCast_mod]
        calc
          _ = (X : ZMod (p i))*(((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))) := by ring
          _ = _ := by rw [hi,mul_one]
      · intro j hj hji
        have hd : p i ∣ ∏ k ∈ Finset.univ.erase j,p k := Finset.dvd_prod_of_mem _
          (by simp only [Finset.mem_erase,Finset.mem_univ,and_true];exact hji.symm)
        have hz : ((∏ k ∈ Finset.univ.erase j,p k : ℕ) : ZMod (p i))=0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hd
        simp only [Nat.cast_mul,hz,mul_zero]
      · simp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  have hh := (modEq_finset_product p Finset.univ (fun i _ j _ hij => hco hij) S X).mpr (fun i _ => hs i)
  change S%(∏ i,p i)=X%(∏ i,p i) at hh
  exact hh.trans (Nat.mod_eq_of_lt hX)

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma crt_extension_candidate_below_old_modulus (M p X Y : ℕ) (hc : Nat.Coprime M p)
    (hX : X < M) (hY : Y < M*p) (hYM : Y%M=X) :
    Y<M ↔ Y%p=X%p := by
  constructor
  · intro h
    have he : Y=X := by simpa only [Nat.mod_eq_of_lt h] using hYM
    exact congrArg (fun n => n%p) he
  · intro h
    have hM : Nat.ModEq M Y X := by change Y%M=X%M;simpa only [Nat.mod_eq_of_lt hX] using hYM
    have hp : Nat.ModEq p Y X := h
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hM,hp⟩
    have hp0 : 0 < p := by nlinarith
    have hx' : X < M*p := lt_of_lt_of_le hX (Nat.le_mul_of_pos_right _ hp0)
    change Y%(M*p)=X%(M*p) at hh
    rw [Nat.mod_eq_of_lt hY,Nat.mod_eq_of_lt hx'] at hh
    simpa only [hh] using hX

lemma quotient_by_basis_product_residue (X B p : ℕ) (bInv : ZMod p)
    (hinv : (B : ZMod p)*bInv=1) :
    ((X/B : ℕ) : ZMod p)=bInv*((X : ZMod p)-((X%B : ℕ) : ZMod p)) := by
  have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.mod_add_div X B)
  simp only [Nat.cast_add,Nat.cast_mul] at he
  calc
    _ = ((B : ZMod p)*bInv)*((X/B : ℕ) : ZMod p) := by rw [hinv,one_mul]
    _ = bInv*((B : ZMod p)*((X/B : ℕ) : ZMod p)) := by ring
    _ = _ := by rw [←he];ring

lemma quotient_by_basis_product_bound (B P X : ℕ) (hB : 0 < B) (hX : X < B*P) : X/B<P :=
  (Nat.div_lt_iff_lt_mul hB).mpr (by simpa only [Nat.mul_comm] using hX)

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPrimeProduct_coprime_new (B q : ℕ) (hv : ValidExtendedCRTPrime B q) (hq : q≠0) :
    Nat.Coprime (crtOddPrimeProduct B) q := by
  have hm : q ∈ extendedCRTPrimeModuli B q := (extendedCRTPrimeModuli_mem B q q).mpr (Or.inl ⟨hq,rfl⟩)
  have hc := extendedCRTPrimeCofactor_coprime B q q hv hm
  rw [extendedCRTPrimeCofactor_formula B q q hv,if_neg hq,if_pos rfl] at hc
  exact hc.symm

lemma crtExtensionCandidate_zero (B X i : ℕ) : crtExtensionCandidate B 0 X i=X := by
  simp only [crtExtensionCandidate,ite_true]

lemma crtExtensionCandidate_new (B q X i : ℕ) (hv : ValidExtendedCRTPrime B q) (hq : q≠0) :
    crtExtensionCandidate B q X i=(Nat.chineseRemainder (crtPrimeProduct_coprime_new B q hv hq) X i).val := by
  unfold crtExtensionCandidate
  rw [if_neg hq,dif_pos (crtPrimeProduct_coprime_new B q hv hq)]

lemma crtExtensionCandidate_lt (B q X i : ℕ) (hv : ValidExtendedCRTPrime B q) (hq : q≠0) :
    crtExtensionCandidate B q X i < crtOddPrimeProduct B*q := by
  rw [crtExtensionCandidate_new B q X i hv hq]
  exact Nat.chineseRemainder_lt_mul _ _ _ (crtOddPrimeProduct_pos B).ne' hq

lemma crtExtensionCandidate_mod_old (B q X i : ℕ) (hv : ValidExtendedCRTPrime B q) (hq : q≠0) :
    crtExtensionCandidate B q X i%crtOddPrimeProduct B=X%crtOddPrimeProduct B := by
  rw [crtExtensionCandidate_new B q X i hv hq]
  exact (Nat.chineseRemainder (crtPrimeProduct_coprime_new B q hv hq) X i).prop.1

lemma crtExtensionCandidate_mod_new (B q X i : ℕ) (hv : ValidExtendedCRTPrime B q) (hq : q≠0) :
    crtExtensionCandidate B q X i%q=i%q := by
  rw [crtExtensionCandidate_new B q X i hv hq]
  exact (Nat.chineseRemainder (crtPrimeProduct_coprime_new B q hv hq) X i).prop.2

lemma crtExtensionCandidate_below_old (B q X i : ℕ) (hv : ValidExtendedCRTPrime B q)
    (hq : q≠0) (hX : X < crtOddPrimeProduct B) (hi : i < q) :
    crtExtensionCandidate B q X i < crtOddPrimeProduct B ↔ i=X%q := by
  have hh := crt_extension_candidate_below_old_modulus (crtOddPrimeProduct B) q X
    (crtExtensionCandidate B q X i) (crtPrimeProduct_coprime_new B q hv hq) hX
    (crtExtensionCandidate_lt B q X i hv hq)
    (by rw [crtExtensionCandidate_mod_old B q X i hv hq,Nat.mod_eq_of_lt hX])
  simpa only [crtExtensionCandidate_mod_new B q X i hv hq,Nat.mod_eq_of_lt hi] using hh

lemma unique_crt_extension_index (B q X : ℕ) (hq : q.Prime) (hfresh : q ∉ crtOddPrimeModuli B)
    (hX : X < crtOddPrimeProduct B) :
    ∃! i : ℕ,i < q ∧ crtExtensionCandidate B q X i < crtOddPrimeProduct B := by
  have hv : ValidExtendedCRTPrime B q := Or.inr ⟨hq,hfresh⟩
  have hi : X%q < q := Nat.mod_lt _ hq.pos
  refine ⟨X%q,⟨hi,(crtExtensionCandidate_below_old B q X _ hv hq.ne_zero hX hi).mpr rfl⟩,?_⟩
  intro i hi
  exact (crtExtensionCandidate_below_old B q X i hv hq.ne_zero hX hi.1).mp hi.2

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtExtensionCandidate_mod_prime (B q X i p : ℕ) (hv : ValidExtendedCRTPrime B q) (hq : q≠0)
    (hp : p ∈ crtOddPrimeModuli B) : crtExtensionCandidate B q X i%p=X%p := by
  have hd : p ∣ crtOddPrimeProduct B := Finset.dvd_prod_of_mem (fun n => n) hp
  have hc : Nat.ModEq (crtOddPrimeProduct B) (crtExtensionCandidate B q X i) X :=
    crtExtensionCandidate_mod_old B q X i hv hq
  exact hc.of_dvd hd

lemma old_modulus_lt_extended (B q : ℕ) (hq : q.Prime) (hfresh : q ∉ crtOddPrimeModuli B) :
    crtOddPrimeProduct B < extendedCRTPrimeProduct B q := by
  have hv : ValidExtendedCRTPrime B q := Or.inr ⟨hq,hfresh⟩
  rw [extendedCRTPrimeProduct_formula B q hv,if_neg hq.ne_zero]
  have hm := crtOddPrimeProduct_pos B
  nlinarith [hq.two_le]

lemma crtExtensionCandidate_lt_extended (B q X i : ℕ) (hq : q.Prime) (hfresh : q ∉ crtOddPrimeModuli B) :
    crtExtensionCandidate B q X i < extendedCRTPrimeProduct B q := by
  have hv : ValidExtendedCRTPrime B q := Or.inr ⟨hq,hfresh⟩
  rw [extendedCRTPrimeProduct_formula B q hv,if_neg hq.ne_zero,Nat.mul_comm q]
  exact crtExtensionCandidate_lt B q X i hv hq.ne_zero

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtTrialContext (z : Word) : Word := (extendedCRTWord z).tail
def crtTrialSide (z : Word) : Bool := (extendedCRTWord z).headD false
def crtTrialOriginal (z : Word) : Word := extendedCRTWord (crtTrialContext z)
def crtTrialIndex (z : Word) : ℕ := extendedCRTModulus (crtTrialContext z)
def crtTrialNewPrime (z : Word) : Bool := decide (extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z)
def crtTrialOldModulusWord (z : Word) : Word :=
  true::pairWord (true::false::pairWord (extendedCRTBound z).bits (0 : ℕ).bits) (extendedCRTModulus z).bits

def crtTrialResidue (H : Word → ℕ) (deltaR : Word × ℕ → Word) (z : Word) : ℕ :=
  if crtTrialSide z then
    if crtTrialNewPrime z then H (crtTrialOldModulusWord z) else 0
  else if crtTrialNewPrime z then crtTrialIndex z%extendedCRTModulus z
    else H (deltaR (pairWord (crtTrialOriginal z) (extendedCRTBound z).bits,extendedCRTModulus z))

def crtTrialResidueQuery (deltaR : Word × ℕ → Word) (x : Word × ℕ) : Word :=
  if crtTrialSide x.1 then
    if crtTrialNewPrime x.1 then [false,false]++frame (crtTrialOldModulusWord x.1)++x.2.bits
    else [true,decide (0=x.2)]
  else if crtTrialNewPrime x.1 then [true,decide (crtTrialIndex x.1%extendedCRTModulus x.1=x.2)]
    else [false,false]++frame (deltaR (pairWord (crtTrialOriginal x.1) (extendedCRTBound x.1).bits,extendedCRTModulus x.1))++x.2.bits

attribute [local irreducible] crtTrialContext crtTrialSide crtTrialOriginal crtTrialIndex crtTrialNewPrime crtTrialOldModulusWord crtTrialResidueQuery

lemma native_crtTrialContext : ComputableTidilyInPolyTime crtTrialContext encBits encBits :=
  (bitsTail.comp native_extendedCRTWord).of_enc_eq (fun _ => by unfold crtTrialContext;rfl)
lemma native_crtTrialSide : ComputableTidilyInPolyTime crtTrialSide encBits encBool :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp native_extendedCRTWord).of_enc_eq (fun _ => by unfold crtTrialSide;rfl)
lemma native_crtTrialOriginal : ComputableTidilyInPolyTime crtTrialOriginal encBits encBits :=
  (native_extendedCRTWord.comp native_crtTrialContext).of_enc_eq (fun _ => by unfold crtTrialOriginal;rfl)
lemma native_crtTrialIndex : ComputableTidilyInPolyTime crtTrialIndex encBits encNat :=
  (native_extendedCRTModulus.comp native_crtTrialContext).of_enc_eq (fun _ => by unfold crtTrialIndex;rfl)
lemma native_crtTrialNewPrime : ComputableTidilyInPolyTime crtTrialNewPrime encBits encBool := by
  have hn : ComputableTidilyInPolyTime (fun z => decide (extendedCRTExtra z≠0)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 0))
  apply (decide_and hn (decide_eq' native_extendedCRTModulus native_extendedCRTExtra)).of_enc_eq
  intro z
  unfold crtTrialNewPrime
  simp only [Function.comp_def,decide_not]
lemma native_crtTrialOldModulusWord : ComputableTidilyInPolyTime crtTrialOldModulusWord encBits encBits := by
  have hb := natBits.comp native_extendedCRTBound
  have hp := natBits.comp native_extendedCRTModulus
  have hpair := bitsAppend ((bitsFrame encBits).comp hb) (const (0 : ℕ).bits)
  have ht := bitsCons (const true) (bitsCons (const false) hpair)
  exact (bitsCons (const true) (bitsAppend ((bitsFrame encBits).comp ht) hp)).of_enc_eq
    (fun _ => by unfold crtTrialOldModulusWord;rfl)

lemma native_crtTrialResidueQuery (deltaR : Word × ℕ → Word)
    (hR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (crtTrialResidueQuery deltaR) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hz := hi.fst'
  have ha := hi.snd'
  have hpos (w : Word × ℕ → Word) (hw : ComputableTidilyInPolyTime w (encPair encBits encNat) encBits) :
      ComputableTidilyInPolyTime (fun x : Word × ℕ => [false,false]++frame (w x)++x.2.bits)
        (encPair encBits encNat) encBits :=
    (bitsAppend (bitsAppend (const [false,false]) ((bitsFrame encBits).comp hw)) (natBits.comp ha)).of_enc_eq (fun _ => rfl)
  have hm := hpos _ (native_crtTrialOldModulusWord.comp hz)
  have hsource := bitsAppend ((bitsFrame encBits).comp (native_crtTrialOriginal.comp hz))
    (natBits.comp (native_extendedCRTBound.comp hz))
  have hr := hpos _ (hR.comp (hsource.prod (native_extendedCRTModulus.comp hz)))
  have hc := bitsCons (const true) (bitsCons (decide_eq' (const 0) ha) (const []))
  have ht := bitsCons (const true) (bitsCons (decide_eq'
    (binary_mod' (native_crtTrialIndex.comp hz) (native_extendedCRTModulus.comp hz)) ha) (const []))
  exact ((native_crtTrialSide.comp hz).cond ((native_crtTrialNewPrime.comp hz).cond hm hc)
    ((native_crtTrialNewPrime.comp hz).cond ht hr)).of_enc_eq
    (fun _ => by unfold crtTrialResidueQuery;rfl)

lemma crtTrialResidueQuery_correct (H : Word → ℕ) (deltaR : Word × ℕ → Word) (z : Word) (a : ℕ) :
    taggedOracle (NaturalGraphLanguage H) (crtTrialResidueQuery deltaR (z,a)) ↔ crtTrialResidue H deltaR z=a := by
  unfold crtTrialResidueQuery crtTrialResidue
  split <;> split <;> simp [taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

def crtTrialValue (F : Word → ℕ) (w : Word) : ℕ :=
  let ctx := w.tail
  if w.headD false then crtOddPrimeProduct (extendedCRTBound ctx)
  else crtExtensionCandidate (extendedCRTBound ctx) (extendedCRTExtra ctx)
    (F (extendedCRTWord ctx)) (extendedCRTModulus ctx)

def CRTTrialGoodHeader (Good : Word → ℕ → Prop) (z : Word) : Prop :=
  extendedCRTBound z=extendedCRTBound (crtTrialContext z) ∧
  extendedCRTExtra z=extendedCRTExtra (crtTrialContext z) ∧ Good (crtTrialOriginal z) (extendedCRTBound z)

lemma crtTrialResidue_is_actual (H F : Word → ℕ) (Good : Word → ℕ → Prop) (deltaR : Word × ℕ → Word)
    (hR : ∀ B w p,Good w B → p ∈ crtOddPrimeModuli B → H (deltaR (pairWord w B.bits,p))=F w%p)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (z : Word) (hgood : CRTTrialGoodHeader Good z)
    (hv : ValidExtendedCRTPrime (extendedCRTBound z) (extendedCRTExtra z))
    (hp : extendedCRTModulus z ∈ extendedCRTPrimeModuli (extendedCRTBound z) (extendedCRTExtra z)) :
    crtTrialResidue H deltaR z=crtTrialValue F (extendedCRTWord z)%extendedCRTModulus z := by
  let B := extendedCRTBound z
  let q := extendedCRTExtra z
  let p := extendedCRTModulus z
  have hpp : p.Prime := extendedCRTPrimeModuli_prime B q hv p hp
  have hb := hgood.1
  have hq := hgood.2.1
  have hzero := crtOddPrimeCofactor_zero B
  change (if crtTrialSide z then (if crtTrialNewPrime z then H (crtTrialOldModulusWord z) else 0)
    else if crtTrialNewPrime z then crtTrialIndex z%p else H (deltaR (pairWord (crtTrialOriginal z) (extendedCRTBound z).bits,p)))=_
  have hvalue : crtTrialValue F (extendedCRTWord z)=
      if crtTrialSide z then crtOddPrimeProduct B
      else crtExtensionCandidate B q (F (crtTrialOriginal z)) (crtTrialIndex z) := by
    change (if crtTrialSide z then crtOddPrimeProduct (extendedCRTBound (crtTrialContext z))
      else crtExtensionCandidate (extendedCRTBound (crtTrialContext z)) (extendedCRTExtra (crtTrialContext z))
        (F (crtTrialOriginal z)) (crtTrialIndex z))=_
    rw [←hb,←hq]
  rw [hvalue]
  by_cases hs : crtTrialSide z=true
  · rw [if_pos hs,if_pos hs]
    by_cases hn : crtTrialNewPrime z=true
    · rw [if_pos hn]
      change H (true::pairWord (true::false::pairWord B.bits (0 : ℕ).bits) p.bits)=_
      rw [hco B 0 p hpp,hzero]
    · rw [if_neg hn]
      have hm : p ∈ crtOddPrimeModuli B := by
        rcases (extendedCRTPrimeModuli_mem B q p).mp hp with h|h
        · exact False.elim (hn (by simpa only [crtTrialNewPrime,decide_eq_true_eq] using h))
        · exact h
      exact (Nat.mod_eq_zero_of_dvd (Finset.dvd_prod_of_mem (fun n => n) hm)).symm
  · rw [if_neg hs,if_neg hs]
    by_cases hn : crtTrialNewPrime z=true
    · rw [if_pos hn]
      have hh : q≠0 ∧ p=q := by simpa only [crtTrialNewPrime,decide_eq_true_eq] using hn
      change crtTrialIndex z%p=crtExtensionCandidate B q (F (crtTrialOriginal z)) (crtTrialIndex z)%p
      rw [hh.2,crtExtensionCandidate_mod_new B q _ _ hv hh.1]
    · rw [if_neg hn]
      have hm : p ∈ crtOddPrimeModuli B := by
        rcases (extendedCRTPrimeModuli_mem B q p).mp hp with h|h
        · exact False.elim (hn (by simpa only [crtTrialNewPrime,decide_eq_true_eq] using h))
        · exact h
      rw [hR B _ p hgood.2.2 hm]
      by_cases hq0 : q=0
      · rw [hq0,crtExtensionCandidate_zero]
      · have hm : p ∈ crtOddPrimeModuli B := by
          rcases (extendedCRTPrimeModuli_mem B q p).mp hp with h|h
          · exact False.elim (hn (by simpa only [crtTrialNewPrime,decide_eq_true_eq] using h))
          · exact h
        exact (crtExtensionCandidate_mod_prime B q _ _ p hv hq0 hm).symm

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def ValidCRTTrial (F : Word → ℕ) (Good : Word → ℕ → Prop) (x : Word) : Prop :=
  (extendedCRTExtra x).Prime ∧ extendedCRTExtra x ∉ crtOddPrimeModuli (extendedCRTBound x) ∧
  F (extendedCRTWord x) < crtOddPrimeProduct (extendedCRTBound x) ∧ Good (extendedCRTWord x) (extendedCRTBound x)

lemma uniform_crt_trial_comparison (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtOddPrimeModuli B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ L : Language,AtCHLevel (j+94) L ∧
      (∀ x,ValidCRTTrial F Good x →
        (L (false::x) ↔ crtExtensionCandidate (extendedCRTBound x) (extendedCRTExtra x)
          (F (extendedCRTWord x)) (extendedCRTModulus x) < crtOddPrimeProduct (extendedCRTBound x))) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true) := by
  let left := fun x : Word => false::x
  let right := fun x : Word => true::x
  have hleft : ComputableTidilyInPolyTime left encBits encBits := bitsCons (const false) (id' (encIn:=encBits))
  have hright : ComputableTidilyInPolyTime right encBits encBits := bitsCons (const true) (id' (encIn:=encBits))
  have hvalid : ∀ x,ValidCRTTrial F Good x → ValidExtendedCRTPrime (extendedCRTBound x) (extendedCRTExtra x) :=
    fun _ h => Or.inr ⟨h.1,h.2.1⟩
  have hgood : ∀ x,ValidCRTTrial F Good x → ∀ p ∈ extendedCRTPrimeModuli (extendedCRTBound x) (extendedCRTExtra x),
      CRTTrialGoodHeader Good (extendedQueryDataWord (left x) (extendedCRTBound x) (extendedCRTExtra x) p) ∧
      CRTTrialGoodHeader Good (extendedQueryDataWord (right x) (extendedCRTBound x) (extendedCRTExtra x) p) := by
    intro x hx p hp
    have hg (b : Bool) : CRTTrialGoodHeader Good (extendedQueryDataWord (b::x) (extendedCRTBound x) (extendedCRTExtra x) p) := by
      have hd := extendedCRT_decode (b::x) (extendedCRTBound x) (extendedCRTExtra x) p
      change CRTTrialGoodHeader Good (pairWord (b::x) (pairWord (extendedCRTBound x).bits (pairWord (extendedCRTExtra x).bits p.bits)))
      unfold CRTTrialGoodHeader crtTrialOriginal crtTrialContext
      rw [hd.1,hd.2.1,hd.2.2.1,List.tail_cons]
      exact ⟨rfl,rfl,hx.2.2.2⟩
    exact ⟨hg false,hg true⟩
  have hX : ∀ x,ValidCRTTrial F Good x → crtTrialValue F (left x)<extendedCRTPrimeProduct (extendedCRTBound x) (extendedCRTExtra x) := by
    intro x hx
    change crtExtensionCandidate (extendedCRTBound x) (extendedCRTExtra x) (F (extendedCRTWord x))
      (extendedCRTModulus x)<_
    exact crtExtensionCandidate_lt_extended _ _ _ _ hx.1 hx.2.1
  have hY : ∀ x,ValidCRTTrial F Good x → crtTrialValue F (right x)<extendedCRTPrimeProduct (extendedCRTBound x) (extendedCRTExtra x) := by
    intro x hx
    change crtOddPrimeProduct (extendedCRTBound x)<_
    exact old_modulus_lt_extended _ _ hx.1 hx.2.1
  obtain ⟨L,hLG,hcmp,hcarry⟩ := uniform_extended_crt_comparison H (crtTrialResidue H deltaR)
    (crtTrialValue F) (CRTTrialGoodHeader Good) (ValidCRTTrial F Good) j e f hG hshort hco deltaP hdP hPrime
    (crtTrialResidueQuery deltaR) (native_crtTrialResidueQuery deltaR hdR)
    (crtTrialResidueQuery_correct H deltaR) (crtTrialResidue_is_actual H F Good deltaR hR hco)
    left right extendedCRTBound extendedCRTExtra hleft hright native_extendedCRTBound native_extendedCRTExtra
    hvalid hgood (fun _ _ => rfl) hX hY
  refine ⟨L,hLG,?_,hcarry⟩
  intro x hx
  exact hcmp x hx

end APSCounting893.Main
end Component_33

section Component_34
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
end Component_34

section Component_35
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
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturals_equal_iff_bounded_word_bits (a b p : ℕ)
    (ha : a.bits.length ≤ p) (hb : b.bits.length ≤ p) :
    a=b ↔ ∀ w : Word,w.length=p → a.testBit (ofBits w)=b.testBit (ofBits w) := by
  constructor
  · intro h;rw [h];simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q<2^p
    · have hw := h (Cslib.BitString.lowBits p q) (Cslib.BitString.length_lowBits _ _)
      simpa only [ofBits_eq_lsbValue,Cslib.BitString.lsbValue_lowBits hq] using hw
    · have hpq : p≤q := by
        have hpp : p≤2^p := Nat.lt_two_pow_self.le
        omega
      have haa : a<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using ha.trans hpq))
      have hbb : b<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb.trans hpq))
      rw [Nat.testBit_eq_false_of_lt haa,Nat.testBit_eq_false_of_lt hbb]

lemma graph_bit_clock_bounds (F : Word → ℕ) (a b : ℕ)
    (hF : ∀ x,(F x).bits.length≤polyBound a b x.length) (z : Word) :
    (F (Turing.MultiTapeTM.unframe z)).bits.length≤polyBound (a+1) (b+1) z.length ∧
      (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤polyBound (a+1) (b+1) z.length := by
  have hlen := length_unframe_add_dropFrame_le z
  have hword := Nat.foldr_bit_lt (Turing.MultiTapeTM.dropFrame z)
  have hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤(Turing.MultiTapeTM.dropFrame z).length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hword
  have hp : z.length+1≤(z.length+1)^(b+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=z.length+1) (by omega) (show 1≤b+1 by omega)
  have hpow : ((Turing.MultiTapeTM.unframe z).length+1)^b≤(z.length+1)^(b+1) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  constructor
  · apply (hF _).trans
    change a*((Turing.MultiTapeTM.unframe z).length+1)^b≤(a+1)*(z.length+1)^(b+1)
    exact Nat.mul_le_mul (Nat.le_succ a) hpow
  · apply hv.trans
    change _≤(a+1)*(z.length+1)^(b+1)
    nlinarith

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtTrialReplaceIndex (x : Word) (i : ℕ) : Word :=
  pairWord (extendedCRTWord x) (pairWord (extendedCRTBound x).bits (pairWord (extendedCRTExtra x).bits i.bits))

def crtTrialSearchQuery (z : Word) : Word :=
  let root := unframe z
  let x := unframe root
  let n := ofBits (dropFrame root)
  let k := ofBits (dropFrame z)
  if x.headD false then
    false::(!(n.testBit k))::true::naturalBitQuery (true::true::true::true::true::true::x.tail) k
  else if n < extendedCRTExtra x.tail then
    [false,false,false]++crtTrialReplaceIndex x.tail n
  else [true,false]

def crtTrialSearchLanguage (L : Language) (e f : ℕ) : Language :=
  fun root => ∀ w : Word,w.length=polyBound (e+1) (f+1) root.length →
    taggedOracle L (crtTrialSearchQuery (pairWord root w))

lemma native_crtTrialReplaceIndex : ComputableTidilyInPolyTime
    (fun x : Word × ℕ => crtTrialReplaceIndex x.1 x.2) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hz := hi.fst'
  have hn := natBits.comp hi.snd'
  have hq := natBits.comp (native_extendedCRTExtra.comp hz)
  have hb := natBits.comp (native_extendedCRTBound.comp hz)
  have hw := native_extendedCRTWord.comp hz
  exact (bitsAppend ((bitsFrame encBits).comp hw)
    (bitsAppend ((bitsFrame encBits).comp hb) (bitsAppend ((bitsFrame encBits).comp hq) hn))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] crtTrialReplaceIndex crtTrialSearchQuery
lemma native_crtTrialSearchQuery : ComputableTidilyInPolyTime crtTrialSearchQuery encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have hn := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hk := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have ht := bitsTail.comp hx
  have hbit := native_binary_bit_read.comp (hn.prod hk)
  have hpref := bitsAppend (const [true,true,true,true,true,true]) ht
  have hq := bitsAppend ((bitsFrame encBits).comp hpref) (native_graph_encodeNat.comp hk)
  have hc := bitsCons (const false) (bitsCons (bool_not.comp hbit) (bitsCons (const true) hq))
  have htrial := native_crtTrialReplaceIndex.comp (ht.prod hn)
  have hcmp := bitsAppend (const [false,false,false]) htrial
  have hmode := (headD (encA:=encBool) (encL:=encBits) false).comp hx
  exact (hmode.cond hc (ite_decide (binary_lt' hn (native_extendedCRTExtra.comp ht)) hcmp (const [true,false]))).of_enc_eq
    (fun _ => by unfold crtTrialSearchQuery;rfl)

lemma AtCHLevel.crt_trial_search_language {L : Language} {j : ℕ} (hL : AtCHLevel j L) (e f : ℕ) :
    AtCHLevel (j+3) (crtTrialSearchLanguage L e f) := by
  exact hL.native_tagged_forall crtTrialSearchQuery native_crtTrialSearchQuery.computableInPolyTime (e+1) (f+1) (by omega)

lemma crtTrialSearchQuery_code (L : Language) (H : Word → ℕ)
    (hcarry : ∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true)
    (root w : Word) :
    taggedOracle L (crtTrialSearchQuery (pairWord root w)) ↔
      if (unframe root).headD false then
        (H (unframe root).tail).testBit (ofBits w)=(ofBits (dropFrame root)).testBit (ofBits w)
      else ofBits (dropFrame root)<extendedCRTExtra (unframe root).tail ∧
        L (false::crtTrialReplaceIndex (unframe root).tail (ofBits (dropFrame root))) := by
  unfold crtTrialSearchQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  by_cases hm : (unframe root).headD false=true
  · rw [if_pos hm,if_pos hm]
    cases hb : (ofBits (dropFrame root)).testBit (ofBits w) <;>
      simp [hb,taggedOracle,hcarry]
  · rw [if_neg hm,if_neg hm]
    by_cases hn : ofBits (dropFrame root)<extendedCRTExtra (unframe root).tail <;>
      simp [hn,taggedOracle]

lemma crtTrialSearchLanguage_code (L : Language) (H : Word → ℕ) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hcarry : ∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true)
    (root : Word) : crtTrialSearchLanguage L e f root ↔
      if (unframe root).headD false then H (unframe root).tail=ofBits (dropFrame root)
      else ofBits (dropFrame root)<extendedCRTExtra (unframe root).tail ∧
        L (false::crtTrialReplaceIndex (unframe root).tail (ofBits (dropFrame root))) := by
  unfold crtTrialSearchLanguage
  simp only [crtTrialSearchQuery_code L H hcarry]
  by_cases hm : (unframe root).headD false=true
  · simp only [hm,ite_true]
    have ht : ∀ x : Word,(H x.tail).bits.length ≤ polyBound e f x.length := by
      intro x
      apply (hH x.tail).trans
      exact Nat.mul_le_mul_left e (Nat.pow_le_pow_left (by simp) f)
    have hb := graph_bit_clock_bounds (fun x => H x.tail) e f ht root
    exact (naturals_equal_iff_bounded_word_bits _ _ _ hb.1 hb.2).symm
  · simp only [hm,ite_false]
    constructor
    · intro h
      exact h (List.replicate (polyBound (e+1) (f+1) root.length) false) (by simp)
    · intro h w hw
      exact h

end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crtTrialReplaceIndex_decode (x : Word) (i : ℕ) :
    extendedCRTWord (crtTrialReplaceIndex x i)=extendedCRTWord x ∧
    extendedCRTBound (crtTrialReplaceIndex x i)=extendedCRTBound x ∧
    extendedCRTExtra (crtTrialReplaceIndex x i)=extendedCRTExtra x ∧
    extendedCRTModulus (crtTrialReplaceIndex x i)=i :=
  extendedCRT_decode _ _ _ _

lemma crt_new_prime_base_extension_from_comparison (H F : Word → ℕ) (Good : Word → ℕ → Prop) (L : Language) (j e f : ℕ)
    (hL : AtCHLevel j L) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hcmp : ∀ x,ValidCRTTrial F Good x →
      (L (false::x) ↔ crtExtensionCandidate (extendedCRTBound x) (extendedCRTExtra x)
        (F (extendedCRTWord x)) (extendedCRTModulus x)<crtOddPrimeProduct (extendedCRTBound x)))
    (hcarry : ∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true) :
    ∃ (R : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+11) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,R (true::x)=H x) ∧
      (∀ x,ValidCRTTrial F Good x → R (false::x)=F (extendedCRTWord x)%extendedCRTExtra x) := by
  obtain ⟨c,d,hlen⟩ := native_extendedCRTExtra.polyBounded_length.exists_le
  have hqBits : ∀ x,(extendedCRTExtra x).bits.length ≤ polyBound c d x.length := by
    simpa only [encBits_apply,encNat_apply,polyBound] using hlen
  let a := e+c+1
  let b := max f d
  let A := crtTrialSearchLanguage L e f
  let R := boundedLeastValue A a b
  have hAG : AtCHLevel (j+3) A := hL.crt_trial_search_language e f
  have hRG : AtCHLevel (j+11) (NaturalGraphLanguage R) := by
    simpa only [Nat.add_assoc] using bounded_least_witness_graph_in_ch A (j+3) a b hAG
  have hcode (x : Word) (n : ℕ) : A (frame x++n.bits) ↔
      if x.headD false then H x.tail=n else n<extendedCRTExtra x.tail ∧ L (false::crtTrialReplaceIndex x.tail n) := by
    have hh := crtTrialSearchLanguage_code L H e f hH hcarry (frame x++n.bits)
    simpa only [unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] using hh
  have hdom (u v : ℕ) (hu : u≤a) (hv : v≤b) (x : Word) (bit : Bool) :
      polyBound u v x.length ≤ polyBound a b (bit::x).length := by
    exact Nat.mul_le_mul hu ((Nat.pow_le_pow_left (by simp) v).trans (Nat.pow_le_pow_right (by omega) hv))
  refine ⟨R,a,b,hRG,?_,?_,?_⟩
  · intro x
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (crt_boundedLeast_lt A a b x)
  · intro x
    apply crt_boundedLeast_unique A a b (true::x) (H x)
    · apply Nat.size_le.mp
      rw [←Nat.size_eq_bits_len]
      exact (hH x).trans (hdom e f (by dsimp [a];omega) (le_max_left f d) x true)
    · exact (hcode (true::x) (H x)).mpr (by simp)
    · intro n hn
      have hh := (hcode (true::x) n).mp hn
      simpa only [List.headD_cons,List.tail_cons,ite_true,eq_comm] using hh
  · intro x hx
    let B := extendedCRTBound x
    let q := extendedCRTExtra x
    let X := F (extendedCRTWord x)
    have hq : q.Prime := hx.1
    have hfresh : q ∉ crtOddPrimeModuli B := hx.2.1
    have hX : X<crtOddPrimeProduct B := hx.2.2.1
    have hv : ValidExtendedCRTPrime B q := Or.inr ⟨hq,hfresh⟩
    have hi : X%q<q := Nat.mod_lt _ hq.pos
    have htrial (n : ℕ) : L (false::crtTrialReplaceIndex x n) ↔ crtExtensionCandidate B q X n<crtOddPrimeProduct B := by
      have hd := crtTrialReplaceIndex_decode x n
      have hv' : ValidCRTTrial F Good (crtTrialReplaceIndex x n) := by
        unfold ValidCRTTrial
        rw [hd.1,hd.2.1,hd.2.2.1]
        exact hx
      have hh := hcmp (crtTrialReplaceIndex x n) hv'
      simpa only [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2] using hh
    apply crt_boundedLeast_unique A a b (false::x) (X%q)
    · apply hi.trans
      apply (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hqBits x)).trans_le
      exact Nat.pow_le_pow_right (by decide) (hdom c d (by dsimp [a];omega) (le_max_right f d) x false)
    · apply (hcode (false::x) (X%q)).mpr
      change X%q<q ∧ L (false::crtTrialReplaceIndex x (X%q))
      exact ⟨hi,(htrial _).mpr ((crtExtensionCandidate_below_old B q X _ hv hq.ne_zero hX hi).mpr rfl)⟩
    · intro n hn
      have hh := (hcode (false::x) n).mp hn
      change n<q ∧ L (false::crtTrialReplaceIndex x n) at hh
      exact (crtExtensionCandidate_below_old B q X n hv hq.ne_zero hX hh.1).mp ((htrial n).mp hh.2)

lemma uniform_new_prime_base_extension_proof (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtOddPrimeModuli B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ (R : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+105) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,R (true::x)=H x) ∧
      (∀ x,ValidCRTTrial F Good x → R (false::x)=F (extendedCRTWord x)%extendedCRTExtra x) := by
  obtain ⟨L,hL,hcmp,hcarry⟩ := uniform_crt_trial_comparison H F Good j e f hG hshort hco deltaP hdP hPrime deltaR hdR hR
  obtain ⟨R,a,b,hRG,hRbits,hkeep,hnew⟩ := crt_new_prime_base_extension_from_comparison H F Good L (j+94) e f hL hshort hcmp hcarry
  exact ⟨R,a,b,by simpa only [Nat.add_assoc] using hRG,hRbits,hkeep,hnew⟩

end APSCounting893.Main
end Component_38

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtOddPrimeModuli B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ (R : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+105) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,R (true::x)=H x) ∧
      (∀ x,((extendedQueryExtra x).Prime ∧ extendedQueryExtra x ∉ crtOddPrimeModuli (extendedQueryBound x) ∧
        F (extendedQueryWord x)<crtOddPrimeProduct (extendedQueryBound x) ∧ Good (extendedQueryWord x) (extendedQueryBound x)) → R (false::x)=F (extendedQueryWord x)%extendedQueryExtra x) := by
  exact uniform_new_prime_base_extension_proof H F Good j e f hG hshort hco deltaP hdP hPrime deltaR hdR hR
