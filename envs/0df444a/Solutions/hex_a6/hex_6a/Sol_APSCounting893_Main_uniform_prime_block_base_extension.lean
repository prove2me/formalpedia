-- Prove2me | solution 1 for APSCounting893.Main.uniform_prime_block_base_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:57:12.006684+00:00
-- url     : https://prove2.me/submissions/58060a52-fb16-462b-98f4-5cfdc297d7b0

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_72.hex_c8.Def_APSCounting893_Main_CRTExtensionCandidates
import Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
import Definitions.hex_06.hex_ad.Def_APSCounting893_Main_CRTPrimeBlockTrials
import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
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
import Theorems.hex_1a.hex_6e.Thm_APSCounting893_Main_extended_prime_block_cofactor_graph
import Theorems.hex_3d.hex_ae.Thm_APSCounting893_Main_interval_crt_cofactor_residue_oracle
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_40.hex_9a.Thm_APSCounting893_Main_uniform_extended_crt_comparison
import Theorems.hex_17.hex_35.Thm_APSCounting893_Main_uniform_selected_crt_comparison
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
open scoped BigOperators

lemma crtOddPrimeModuli_mono {A B : ℕ} (h : A≤B) : crtOddPrimeModuli A ⊆ crtOddPrimeModuli B := by
  intro p hp
  obtain ⟨ha,hp,h2⟩ := crtOddPrimeModuli_mem.mp hp
  exact crtOddPrimeModuli_mem.mpr ⟨ha.trans h,hp,h2⟩

lemma crtInterval_product_identity (A B : ℕ) (hAB : A≤B) :
    crtOddPrimeProduct A*(∏ p ∈ crtOddPrimeModuli B \ crtOddPrimeModuli A,p)=crtOddPrimeProduct B := by
  simpa only [crtOddPrimeProduct,Nat.mul_comm] using Finset.prod_sdiff (f:=fun p : ℕ => p) (crtOddPrimeModuli_mono hAB)

lemma crtInterval_cofactor_identity (A B p : ℕ) (hAB : A≤B) :
    crtOddPrimeCofactor A p*(∏ r ∈ (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p,r)=
      crtOddPrimeCofactor B p := by
  have hsub : (crtOddPrimeModuli A).erase p ⊆ (crtOddPrimeModuli B).erase p := by
    intro r hr
    obtain ⟨hrp,hr⟩ := Finset.mem_erase.mp hr
    exact Finset.mem_erase.mpr ⟨hrp,crtOddPrimeModuli_mono hAB hr⟩
  have he : (crtOddPrimeModuli B).erase p \ (crtOddPrimeModuli A).erase p=
      (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p := by
    ext r
    simp only [Finset.mem_sdiff,Finset.mem_erase]
    tauto
  have hh := Finset.prod_sdiff (f:=fun r : ℕ => r) hsub
  rw [he] at hh
  simpa only [crtOddPrimeCofactor,Nat.mul_comm] using hh

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open scoped BigOperators

lemma crtInterval_inverse_criterion (A B p t h : ℕ) (hAB : A≤B) (hp : p.Prime) :
    (((∏ r ∈ (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p,r)%p*t)*h)%p=1 ↔
      ((crtOddPrimeCofactor B p%p*t)*h)%p=crtOddPrimeCofactor A p%p := by
  let C := ∏ r ∈ (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p,r
  have hid : crtOddPrimeCofactor A p*C=crtOddPrimeCofactor B p := crtInterval_cofactor_identity A B p hAB
  have hp1 : 1%p=1 := Nat.mod_eq_of_lt hp.one_lt
  constructor
  · intro hh
    have hm : Nat.ModEq p (C*t*h) 1 := by
      change (C*t*h)%p=1%p
      simpa only [hp1,Nat.mul_mod,Nat.mod_mod,C] using hh
    have hc := hm.mul_left (crtOddPrimeCofactor A p)
    change (crtOddPrimeCofactor A p*(C*t*h))%p=(crtOddPrimeCofactor A p*1)%p at hc
    rw [←Nat.mul_assoc,←Nat.mul_assoc,hid,Nat.mul_one] at hc
    simpa only [Nat.mul_mod,Nat.mod_mod,C] using hc
  · intro hh
    have hm : Nat.ModEq p (crtOddPrimeCofactor A p*(C*t*h)) (crtOddPrimeCofactor A p*1) := by
      change (crtOddPrimeCofactor A p*(C*t*h))%p=(crtOddPrimeCofactor A p*1)%p
      rw [←Nat.mul_assoc,←Nat.mul_assoc,hid,Nat.mul_one]
      simpa only [Nat.mul_mod,Nat.mod_mod,C] using hh
    have hc : Nat.ModEq p (C*t*h) 1 := Nat.ModEq.cancel_left_of_coprime (crtOddPrimeCofactor_coprime A p hp) hm
    change (C*t*h)%p=1%p at hc
    simpa only [hp1,Nat.mul_mod,Nat.mod_mod,C] using hc

end APSCounting893.Main
end Component_26

section Component_27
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
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortGraphPostQuery (phi : Word × ℕ → ℕ) (q : Word) : Word :=
  let root := Turing.MultiTapeTM.unframe q
  let x := Turing.MultiTapeTM.unframe root
  let v := ofBits (Turing.MultiTapeTM.dropFrame q)
  let u := ofBits (Turing.MultiTapeTM.dropFrame root)
  if phi (x,v)=u then [false,false]++Turing.MultiTapeTM.frame x++v.bits
  else [true,false]

lemma native_shortGraphPostQuery (phi : Word × ℕ → ℕ)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (shortGraphPostQuery phi) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have hv := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hu := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hvalue := hphi.comp (hx.prod hv)
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp hv))
  exact (ite_decide (decide_eq' hvalue hu) hquery (const [true,false])).of_enc_eq (fun q => rfl)

lemma shortGraphPostQuery_semantics (F : Word → ℕ) (phi : Word × ℕ → ℕ)
    (root w : Word) :
    taggedOracle (NaturalGraphLanguage F) (shortGraphPostQuery phi (pairWord root w)) ↔
      phi (Turing.MultiTapeTM.unframe root,ofBits w)=ofBits (Turing.MultiTapeTM.dropFrame root) ∧
        F (Turing.MultiTapeTM.unframe root)=ofBits w := by
  simp only [shortGraphPostQuery,unframe_pairWord,dropFrame_pairWord]
  by_cases h : phi (Turing.MultiTapeTM.unframe root,ofBits w)=ofBits (Turing.MultiTapeTM.dropFrame root)
  · rw [if_pos h]
    simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
      NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
    constructor
    · intro he;exact ⟨h,he⟩
    · intro he;exact he.2
  · simp [h,taggedOracle]

lemma AtCHLevel.short_graph_postcomp {F : Word → ℕ} {j : ℕ}
    (hgraph : AtCHLevel j (NaturalGraphLanguage F)) (a b : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ polyBound a b x.length)
    (phi : Word × ℕ → ℕ)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat) :
    AtCHLevel (j+3) (NaturalGraphLanguage (fun x => phi (x,F x))) := by
  have hh := hgraph.native_tagged_exists (shortGraphPostQuery phi)
    (native_shortGraphPostQuery phi hphi).computableInPolyTime (a+1) (b+1) (by omega)
  have he : (fun z => ∃ w : Word,w.length=polyBound (a+1) (b+1) z.length ∧
      taggedOracle (NaturalGraphLanguage F) (shortGraphPostQuery phi (pairWord z w)))=
      NaturalGraphLanguage (fun x => phi (x,F x)) := by
    funext z
    apply propext
    simp only [shortGraphPostQuery_semantics,NaturalGraphLanguage]
    constructor
    · rintro ⟨w,hw,hp,hv⟩
      simpa only [←hv] using hp
    · intro hp
      have hb := (graph_bit_clock_bounds F a b hF z).1
      have hv : F (Turing.MultiTapeTM.unframe z)<2^polyBound (a+1) (b+1) z.length :=
        Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb)
      refine ⟨lowBits _ (F (Turing.MultiTapeTM.unframe z)),length_lowBits _ _,?_,?_⟩
      · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv] using hp
      · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open scoped BigOperators

def crtIntervalCofactor (A B p : ℕ) : ℕ := ∏ r ∈ (crtOddPrimeModuli B \ crtOddPrimeModuli A).erase p,r

def crtIntervalPrefixWord (upper : Bool) (z : Word) : Word :=
  let B := if upper then extendedCRTExtra z else extendedCRTBound z
  true::pairWord (true::false::pairWord B.bits (extendedCRTModulus z).bits) (extendedCRTModulus z).bits

def crtIntervalPrefixQuery (upper : Bool) (x : Word × ℕ) : Word :=
  [false,false]++frame (crtIntervalPrefixWord upper x.1)++x.2.bits

def crtIntervalPrimeQuery (deltaP : ℕ × ℕ → Word) (z : Word) : Word :=
  if extendedCRTModulus z=2 then [true,true]
  else [false,false]++frame (deltaP (extendedCRTModulus z,extendedCRTModulus z))++(1 : ℕ).bits

def crtIntervalCheck (x : Word × (ℕ × (ℕ × ℕ))) : Bool :=
  decide ((x.2.1*x.2.2.2)%extendedCRTModulus x.1=x.2.2.1)

attribute [local irreducible] crtIntervalPrefixWord crtIntervalPrefixQuery crtIntervalPrimeQuery crtIntervalCheck
lemma native_crtIntervalPrefixWord (upper : Bool) :
    ComputableTidilyInPolyTime (crtIntervalPrefixWord upper) encBits encBits := by
  have hB : ComputableTidilyInPolyTime (fun z => if upper then extendedCRTExtra z else extendedCRTBound z) encBits encNat :=
    (const upper).cond native_extendedCRTExtra native_extendedCRTBound
  have hb := natBits.comp hB
  have hp := natBits.comp native_extendedCRTModulus
  have ht := bitsCons (const true) (bitsCons (const false) (bitsAppend ((bitsFrame encBits).comp hb) hp))
  exact (bitsCons (const true) (bitsAppend ((bitsFrame encBits).comp ht) hp)).of_enc_eq
    (fun _ => by unfold crtIntervalPrefixWord;rfl)
lemma native_crtIntervalPrefixQuery (upper : Bool) :
    ComputableTidilyInPolyTime (crtIntervalPrefixQuery upper) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  exact (bitsAppend (bitsAppend (const [false,false]) ((bitsFrame encBits).comp ((native_crtIntervalPrefixWord upper).comp hi.fst')))
    (natBits.comp hi.snd')).of_enc_eq (fun _ => by unfold crtIntervalPrefixQuery;rfl)
lemma native_crtIntervalPrimeQuery (deltaP : ℕ × ℕ → Word)
    (hP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits) :
    ComputableTidilyInPolyTime (crtIntervalPrimeQuery deltaP) encBits encBits := by
  have hp := native_extendedCRTModulus
  have hq := hP.comp (hp.prod hp)
  have hcall := bitsAppend (bitsAppend (const [false,false]) ((bitsFrame encBits).comp hq)) (const (1 : ℕ).bits)
  exact (ite_decide (decide_eq' hp (const 2)) (const [true,true]) hcall).of_enc_eq
    (fun _ => by unfold crtIntervalPrimeQuery;rfl)
lemma native_crtIntervalCheck : ComputableTidilyInPolyTime crtIntervalCheck
    (encPair encBits (encPair encNat (encPair encNat encNat))) encBool := by
  have hi := id' (encIn:=encPair encBits (encPair encNat (encPair encNat encNat)))
  exact (decide_eq' (binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd'.snd')
    (native_extendedCRTModulus.comp hi.fst')) hi.snd'.snd'.fst').of_enc_eq
    (fun _ => by unfold crtIntervalCheck;rfl)

lemma crtIntervalPrefixQuery_correct (H : Word → ℕ) (upper : Bool) (z : Word) (a : ℕ) :
    taggedOracle (NaturalGraphLanguage H) (crtIntervalPrefixQuery upper (z,a)) ↔ H (crtIntervalPrefixWord upper z)=a := by
  simp [crtIntervalPrefixQuery,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma crtIntervalPrimeQuery_correct (H : Word → ℕ) (deltaP : ℕ × ℕ → Word)
    (hP : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0) (z : Word) :
    taggedOracle (NaturalGraphLanguage H) (crtIntervalPrimeQuery deltaP z) ↔ (extendedCRTModulus z).Prime := by
  by_cases h2 : extendedCRTModulus z=2
  · simp [crtIntervalPrimeQuery,h2,taggedOracle,Nat.prime_two]
  · simp [crtIntervalPrimeQuery,h2,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits,hP]

lemma crtIntervalCofactor_congruence (A B p : ℕ) (hAB : A≤B) :
    ((crtOddPrimeCofactor A p%p)*(crtIntervalCofactor A B p%p))%p=crtOddPrimeCofactor B p%p := by
  rw [←Nat.mul_mod]
  exact congrArg (fun n => n%p) (crtInterval_cofactor_identity A B p hAB)
lemma crtIntervalCofactor_unique (A B p h : ℕ) (hAB : A≤B) (hp : p.Prime) (hh : h<p)
    (he : ((crtOddPrimeCofactor A p%p)*h)%p=crtOddPrimeCofactor B p%p) : h=crtIntervalCofactor A B p%p := by
  have hi := crtIntervalCofactor_congruence A B p hAB
  have hm : Nat.ModEq p (crtOddPrimeCofactor A p*h) (crtOddPrimeCofactor A p*(crtIntervalCofactor A B p%p)) := by
    change _%p=_%p
    simpa only [Nat.mul_mod,Nat.mod_mod] using he.trans hi.symm
  have hc := Nat.ModEq.cancel_left_of_coprime (crtOddPrimeCofactor_coprime A p hp) hm
  change h%p=(crtIntervalCofactor A B p%p)%p at hc
  simpa only [Nat.mod_eq_of_lt hh,Nat.mod_mod] using hc

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma interval_crt_cofactor_residue_oracle_proof (H : Word → ℕ) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0) :
    ∃ (J : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+14) (NaturalGraphLanguage J) ∧
      (∀ x,(J x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,J (true::x)=H x) ∧
      (∀ z,¬(extendedCRTModulus z).Prime → J (false::z)=0) ∧
      (∀ z,extendedCRTBound z≤extendedCRTExtra z → (extendedCRTModulus z).Prime →
        J (false::z)=crtIntervalCofactor (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z) := by
  obtain ⟨c,d,hlen⟩ := native_extendedCRTModulus.polyBounded_length.exists_le
  have hpBits : ∀ z,(extendedCRTModulus z).bits.length ≤ polyBound c d z.length := by
    simpa only [encBits_apply,encNat_apply,polyBound] using hlen
  let u := c+1
  let v := d
  have hWidth : ∀ z,extendedCRTModulus z < 2^polyBound u v (false::z).length := by
    intro z
    apply (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hpBits z)).trans_le
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by dsimp [u];omega) (Nat.pow_le_pow_left (by simp) d))
  let A := fun z => H (crtIntervalPrefixWord false z)
  let U := fun z => H (crtIntervalPrefixWord true z)
  let P := extendedCRTModulus
  let Active := fun z => (extendedCRTModulus z).Prime
  let Valid := fun z => extendedCRTBound z≤extendedCRTExtra z
  have hA (z : Word) (hp : Active z) : A z=crtOddPrimeCofactor (extendedCRTBound z) (extendedCRTModulus z)%extendedCRTModulus z := by
    exact hco _ _ _ hp
  have hU (z : Word) (hp : Active z) : U z=crtOddPrimeCofactor (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z := by
    exact hco _ _ _ hp
  have hbounds (z : Word) (hp : Active z) : A z<P z ∧ U z<P z := by
    rw [hA z hp,hU z hp]
    exact ⟨Nat.mod_lt _ hp.pos,Nat.mod_lt _ hp.pos⟩
  have hcheck (z : Word) (hp : Active z) (h : ℕ) : crtIntervalCheck (z,(A z,(U z,h)))=true ↔
      ((crtOddPrimeCofactor (extendedCRTBound z) (extendedCRTModulus z)%extendedCRTModulus z)*h)%extendedCRTModulus z=
        crtOddPrimeCofactor (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z := by
    simp only [crtIntervalCheck,decide_eq_true_eq,hA z hp,hU z hp]
  have hex : ∀ z,Valid z → Active z → A z<P z ∧ U z<P z ∧ ∃ h,h<P z ∧ crtIntervalCheck (z,(A z,(U z,h)))=true := by
    intro z hv hp
    refine ⟨(hbounds z hp).1,(hbounds z hp).2,crtIntervalCofactor (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%P z,Nat.mod_lt _ hp.pos,?_⟩
    exact (hcheck z hp _).mpr (crtIntervalCofactor_congruence _ _ _ hv)
  have huniq : ∀ z,Valid z → Active z → ∀ h₁ h₂,h₁<P z → h₂<P z →
      crtIntervalCheck (z,(A z,(U z,h₁)))=true → crtIntervalCheck (z,(A z,(U z,h₂)))=true → h₁=h₂ := by
    intro z hv hp h₁ h₂ hb₁ hb₂ hc₁ hc₂
    exact (crtIntervalCofactor_unique _ _ _ _ hv hp hb₁ ((hcheck z hp h₁).mp hc₁)).trans
      (crtIntervalCofactor_unique _ _ _ _ hv hp hb₂ ((hcheck z hp h₂).mp hc₂)).symm
  obtain ⟨K,hKG,hKbits,hcarry,hcompute,hzero⟩ := crt_certificate_selection_on_promises H A U P Active Valid u v e f j
    crtIntervalCheck (crtIntervalPrefixQuery false) (crtIntervalPrefixQuery true) (crtIntervalPrimeQuery deltaP)
    native_extendedCRTModulus native_crtIntervalCheck (native_crtIntervalPrefixQuery false) (native_crtIntervalPrefixQuery true)
    (native_crtIntervalPrimeQuery deltaP hdP) hG hH hWidth
    (crtIntervalPrefixQuery_correct H false) (crtIntervalPrefixQuery_correct H true) (crtIntervalPrimeQuery_correct H deltaP hPrime) hex huniq
  let phi := fun x : Word × ℕ => if x.1.headD false then x.2 else crtPackH (polyBound u v x.1.length) x.2
  have hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat := by
    have hi := id' (encIn:=encPair encBits encNat)
    have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hi.fst'
    exact (hm.cond hi.snd' (native_crtPackH ((native_polyBound_unary u v).comp (length_bits.comp hi.fst')) hi.snd')).of_enc_eq (fun _ => rfl)
  let J := fun x => phi (x,K x)
  have hJG : AtCHLevel (j+14) (NaturalGraphLanguage J) := by
    simpa only [Nat.add_assoc] using hKG.short_graph_postcomp (e+3*u) (max f v) hKbits phi hphi
  refine ⟨J,e+3*u,max f v,hJG,?_,?_,?_,?_⟩
  · intro x
    have hle : J x≤K x := by
      dsimp only [J,phi]
      split_ifs
      · rfl
      · exact Nat.div_le_self _ _
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hle.trans_lt (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hKbits x)))
  · intro x
    exact hcarry x
  · intro z hp
    change crtPackH _ (K (false::z))=0
    rw [hzero z hp]
    exact Nat.zero_div _
  · intro z hv hp
    obtain ⟨h,hh,hc,hK⟩ := hcompute z hv hp
    have he : h=crtIntervalCofactor (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%P z := crtIntervalCofactor_unique _ _ _ _ hv hp hh ((hcheck z hp h).mp hc)
    have hd := crtPack_decode (polyBound u v (false::z).length) (A z) (U z) h
      ((hbounds z hp).1.trans (hWidth z)) ((hbounds z hp).2.trans (hWidth z))
    change crtPackH _ (K (false::z))=_
    rw [hK,hd.2.2]
    exact he

end APSCounting893.Main
end Component_30

section Component_31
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
end Component_31

section Component_32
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
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPrimeBlockModuli_mem (A B p : ℕ) : p ∈ crtPrimeBlockModuli A B ↔ A<p ∧ p≤B ∧ p.Prime ∧ p≠2 := by
  simp only [crtPrimeBlockModuli,Finset.mem_sdiff,crtOddPrimeModuli_mem]
  constructor
  · rintro ⟨⟨hB,hp,h2⟩,hA⟩
    have hnot : ¬p≤A := fun h => hA ⟨h,hp,h2⟩
    exact ⟨by omega,hB,hp,h2⟩
  · rintro ⟨hA,hB,hp,h2⟩
    exact ⟨⟨hB,hp,h2⟩,fun h => (by omega : ¬p≤A) h.1⟩

lemma crtPrimeBlockExtendedModuli_mem (A B q p : ℕ) :
    p ∈ crtPrimeBlockExtendedModuli A B q ↔ (q≠0 ∧ p=q) ∨ p ∈ crtPrimeBlockModuli A B := by
  unfold crtPrimeBlockExtendedModuli
  by_cases hq : q=0 <;> simp [hq,eq_comm]

lemma crtPrimeBlockExtendedModuli_prime (A B q : ℕ) (hv : ValidCRTPrimeBlockExtra A B q)
    (p : ℕ) (hp : p ∈ crtPrimeBlockExtendedModuli A B q) : p.Prime := by
  rcases (crtPrimeBlockExtendedModuli_mem A B q p).mp hp with ⟨hq,rfl⟩|hp
  · exact (hv.resolve_left hq).1
  · exact (crtPrimeBlockModuli_mem A B p).mp hp |>.2.2.1

lemma crtPrimeBlockExtendedModuli_subset (A B q : ℕ) :
    crtPrimeBlockExtendedModuli A B q ⊆ extendedCRTPrimeModuli B q := by
  intro p hp
  apply (extendedCRTPrimeModuli_mem B q p).mpr
  rcases (crtPrimeBlockExtendedModuli_mem A B q p).mp hp with h|hp
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mp hp).1

lemma crtPrimeBlockExtendedProduct_formula (A B q : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) :
    crtPrimeBlockExtendedProduct A B q=if q=0 then crtPrimeBlockProduct A B else q*crtPrimeBlockProduct A B := by
  unfold crtPrimeBlockExtendedProduct crtPrimeBlockExtendedModuli
  by_cases hq : q=0
  · rw [if_pos hq,if_pos hq]
    rfl
  · rw [if_neg hq,if_neg hq,Finset.prod_insert (hv.resolve_left hq).2]
    rfl

lemma crtPrimeBlockExtendedCofactor_formula (A B q p : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) :
    crtPrimeBlockExtendedCofactor A B q p=
      if q=0 ∨ p=q then crtPrimeBlockCofactor A B p else q*crtPrimeBlockCofactor A B p := by
  unfold crtPrimeBlockExtendedCofactor crtPrimeBlockExtendedModuli
  by_cases hq : q=0
  · rw [if_pos hq,if_pos (Or.inl hq)]
    rfl
  · rw [if_neg hq]
    have hn := (hv.resolve_left hq).2
    by_cases hpq : p=q
    · subst p
      rw [if_pos (Or.inr rfl),Finset.erase_insert hn]
      rw [crtPrimeBlockCofactor,Finset.erase_eq_of_notMem hn]
    · rw [if_neg (by tauto),Finset.erase_insert_of_ne (Ne.symm hpq)]
      rw [Finset.prod_insert (fun h => hn (Finset.mem_of_mem_erase h))]
      rfl

lemma crtPrimeBlockExtendedProduct_pos (A B q : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) :
    0<crtPrimeBlockExtendedProduct A B q := by
  apply Finset.prod_pos
  intro p hp
  exact (crtPrimeBlockExtendedModuli_prime A B q hv p hp).pos

end APSCounting893.Main
end Component_33

section Component_34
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
end Component_34

section Component_35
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
end Component_35

section Component_36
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
end Component_36

section Component_37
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
end Component_37

section Component_38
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
end Component_38

section Component_39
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
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortGraphBitBody (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if v.testBit z.2.2 then [false,false]++Turing.MultiTapeTM.frame z.2.1++v.bits
  else [true,false]

def shortGraphBitQuery (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortGraphBitBody shortGraphBitQuery

lemma native_shortGraphBitBody : ComputableTidilyInPolyTime shortGraphBitBody
    (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hk := hi.snd'.snd'
  have hx := hi.snd'.fst'
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp hv))
  exact ((native_binary_bit_read.comp (hv.prod hk)).cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortGraphBitBody;rfl)

lemma native_shortGraphBitQuery : ComputableTidilyInPolyTime shortGraphBitQuery encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := native_shortGraphBitBody.comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortGraphBitQuery;rfl)

lemma shortGraphBitQuery_code (F : Word → ℕ) (root w : Word) :
    taggedOracle (NaturalGraphLanguage F) (shortGraphBitQuery (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        (ofBits w).testBit k=true ∧ F x=ofBits w := by
  unfold shortGraphBitQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortGraphBitBody
    dsimp only
    by_cases hb : (ofBits w).testBit u.2=true
    · rw [if_pos hb]
      simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
        NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he
        exact ⟨u.1,u.2,rfl,hb,he⟩
      · rintro ⟨x,k,he,hb,hv⟩
        cases he
        exact hv
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff]
      rintro ⟨x,k,he,hbit,hv⟩
      cases he
      exact hb hbit

lemma AtCHLevel.short_graph_bits {F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage F)) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ polyBound c d x.length) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists shortGraphBitQuery native_shortGraphBitQuery.computableInPolyTime
    (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortGraphBitQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hb := (hF x)
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (F x).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply hb.trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : F x < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (F x),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    simpa only [hv] using hbit

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if B (z.2.1,(v,z.2.2)) then
    [false,false]++Turing.MultiTapeTM.frame (delta z.2.1)++v.bits
  else [true,false]

def shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool) (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortTransformBody shortTransformQuery

lemma native_shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformBody delta B)
      (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hx := hi.snd'.fst'
  have hk := hi.snd'.snd'
  have hb := hB.comp (hx.prod (hv.prod hk))
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (hd.comp hx)) (natBits.comp hv))
  exact (hb.cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortTransformBody;rfl)

lemma native_shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformQuery delta B) encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := (native_shortTransformBody delta B hd hB).comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortTransformQuery;rfl)

lemma shortTransformQuery_code (H : Word → ℕ) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool) (root w : Word) :
    taggedOracle (NaturalGraphLanguage H) (shortTransformQuery delta B (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        B (x,(ofBits w,k))=true ∧ H (delta x)=ofBits w := by
  unfold shortTransformQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortTransformBody
    dsimp only
    by_cases hb : B (u.1,(ofBits w,u.2))=true
    · rw [if_pos hb]
      simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
        NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he
        exact ⟨u.1,u.2,rfl,hb,he⟩
      · rintro ⟨x,k,he,hb,hv⟩
        cases he
        exact hv
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff]
      rintro ⟨x,k,he,hbit,hv⟩
      cases he
      exact hb hbit

lemma AtCHLevel.short_graph_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (c d : ℕ) (hH : ∀ x,(H (delta x)).bits.length ≤ polyBound c d x.length)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists (shortTransformQuery delta B)
    (native_shortTransformQuery delta B hd hB).computableInPolyTime (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortTransformQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (H (delta x)).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply (hH x).trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : H (delta x) < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (H (delta x)),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv,hbits] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    rw [←hv,hbits] at hbit
    exact hbit

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma short_graph_native_domain_bounds (H : Word → ℕ) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits) :
    ∃ a b : ℕ,∀ x,(H (delta x)).bits.length ≤ polyBound a b x.length := by
  obtain ⟨c,d,hlen⟩ := hd.polyBounded_length.exists_le
  have hdelta : ∀ x,(delta x).length ≤ polyBound c d x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨e*(c+1)^f,d*f,?_⟩
  intro x
  apply (hH (delta x)).trans
  simp only [polyBound]
  have hb : (delta x).length+1 ≤ (c+1)*(x.length+1)^d := by
    have hp : 1 ≤ (x.length+1)^d := Nat.one_le_pow _ _ (by omega)
    have hh := hdelta x
    simp only [polyBound] at hh
    nlinarith
  have hp := Nat.pow_le_pow_left hb f
  rw [mul_pow,←pow_mul] at hp
  nlinarith

lemma AtCHLevel.short_graph_native_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H e f hH delta hd
  exact hG.short_graph_bit_transform delta B hd hB a b hbound hbits

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma AtCHLevel.short_graph_precomp {H : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (delta : Word → Word)
    (hd : ComputableTidilyInPolyTime delta encBits encBits) :
    AtCHLevel (j+1) (NaturalGraphLanguage (fun x => H (delta x))) := by
  let query := fun z => pairWord (delta (unframe z)) (dropFrame z)
  have hquery : ComputableTidilyInPolyTime query encBits encBits :=
    (bitsAppend ((bitsFrame encBits).comp (hd.comp ComputableTidilyInPolyTime.unframe)) ComputableTidilyInPolyTime.dropFrame).of_enc_eq (fun _ => rfl)
  have hh : AtCHLevel (j+1) (fun z => NaturalGraphLanguage H (query z)) :=
    ⟨NaturalGraphLanguage H,hG,(native_polynomial_oracle_preimage query hquery.computableInPolyTime (NaturalGraphLanguage H)).inOraclePP⟩
  convert hh using 1
  funext z
  exact propext (by simp only [query,NaturalGraphLanguage,unframe_pairWord,dropFrame_pairWord])

lemma AtCHLevel.short_graph_prepostcomp {H : Word → ℕ} {j : ℕ} (hG : AtCHLevel j (NaturalGraphLanguage H))
    (e f : ℕ) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (phi : Word × ℕ → ℕ) (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encNat) :
    AtCHLevel (j+4) (NaturalGraphLanguage (fun x => phi (x,H (delta x)))) := by
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H e f hH delta hd
  have hh := (hG.short_graph_precomp delta hd).short_graph_postcomp a b hbound phi hphi
  simpa only [Nat.add_assoc] using hh

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtBlockLower (z : Word) : ℕ := ofBits (unframe (extendedCRTWord z))
def crtBlockRawHeader (z : Word) : Word :=
  pairWord [] (pairWord (crtBlockLower z).bits (pairWord (extendedCRTBound z).bits (extendedCRTModulus z).bits))
def crtBlockCofactorSource (x : Word) : Word :=
  if x.headD false then x.tail else false::crtBlockRawHeader x.tail

def crtBlockCofactorPost (x : Word × ℕ) : ℕ :=
  if x.1.headD false then x.2
  else if extendedCRTModulus x.1.tail=0 then 0
  else (x.2*extendedCRTFactor x.1.tail)%extendedCRTModulus x.1.tail

attribute [local irreducible] crtBlockLower crtBlockRawHeader crtBlockCofactorSource crtBlockCofactorPost
lemma native_crtBlockLower : ComputableTidilyInPolyTime crtBlockLower encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp native_extendedCRTWord)).of_enc_eq
    (fun _ => by unfold crtBlockLower;rfl)
lemma native_crtBlockRawHeader : ComputableTidilyInPolyTime crtBlockRawHeader encBits encBits := by
  have ha := natBits.comp native_crtBlockLower
  have hb := natBits.comp native_extendedCRTBound
  have hp := natBits.comp native_extendedCRTModulus
  exact (bitsAppend (const (frame ([] : Word)))
    (bitsAppend ((bitsFrame encBits).comp ha) (bitsAppend ((bitsFrame encBits).comp hb) hp))).of_enc_eq
    (fun _ => by unfold crtBlockRawHeader;rfl)
lemma native_crtBlockCofactorSource : ComputableTidilyInPolyTime crtBlockCofactorSource encBits encBits := by
  have hm := headD (encA:=encBool) (encL:=encBits) false
  exact (hm.cond bitsTail (bitsCons (const false) (native_crtBlockRawHeader.comp bitsTail))).of_enc_eq
    (fun _ => by unfold crtBlockCofactorSource;rfl)
lemma native_crtBlockCofactorPost : ComputableTidilyInPolyTime crtBlockCofactorPost (encPair encBits encNat) encNat := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hz := bitsTail.comp hi.fst'
  have hp := native_extendedCRTModulus.comp hz
  have hv := binary_mod' (binary_mul' hi.snd' (native_extendedCRTFactor.comp hz)) hp
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hi.fst'
  exact (hm.cond hi.snd' (ite_decide (decide_eq' hp (const 0)) (const 0) hv)).of_enc_eq
    (fun _ => by unfold crtBlockCofactorPost;rfl)

lemma crtBlockRawHeader_decode (z : Word) :
    extendedCRTBound (crtBlockRawHeader z)=crtBlockLower z ∧
    extendedCRTExtra (crtBlockRawHeader z)=extendedCRTBound z ∧
    extendedCRTModulus (crtBlockRawHeader z)=extendedCRTModulus z := by
  unfold crtBlockRawHeader
  exact (extendedCRT_decode [] (crtBlockLower z) (extendedCRTBound z) (extendedCRTModulus z)).2

lemma crt_prime_block_cofactor_transform (J : Word → ℕ) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage J))
    (hJ : ∀ x,(J x).bits.length ≤ polyBound e f x.length)
    (hval : ∀ z,extendedCRTBound z≤extendedCRTExtra z → (extendedCRTModulus z).Prime →
      J (false::z)=crtIntervalCofactor (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+4) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,R (true::x)=J x) ∧
      (∀ z,crtBlockLower z≤extendedCRTBound z → ValidCRTPrimeBlockExtra (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) →
        (extendedCRTModulus z).Prime → R (false::z)=
          crtPrimeBlockExtendedCofactor (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z) := by
  let R := fun x => crtBlockCofactorPost (x,J (crtBlockCofactorSource x))
  have hRG : AtCHLevel (j+4) (NaturalGraphLanguage R) :=
    hG.short_graph_prepostcomp e f hJ crtBlockCofactorSource native_crtBlockCofactorSource crtBlockCofactorPost native_crtBlockCofactorPost
  have hpNative := native_extendedCRTModulus.comp bitsTail
  obtain ⟨c,d,hlen⟩ := hpNative.polyBounded_length.exists_le
  have hpBits : ∀ x : Word,(extendedCRTModulus x.tail).bits.length ≤ polyBound c d x.length := by
    simpa only [encBits_apply,encNat_apply,Function.comp_def,polyBound] using hlen
  have hjoin (u v : ℕ) (hu : u≤e+c) (hv : v ≤ max f d) (x : Word) :
      polyBound u v x.length ≤ polyBound (e+c) (max f d) x.length :=
    Nat.mul_le_mul hu (Nat.pow_le_pow_right (by omega) hv)
  refine ⟨R,e+c,max f d,hRG,?_,?_,?_⟩
  · intro x
    by_cases hm : x.headD false=true
    · have he : R x=J x.tail := by simp only [R,crtBlockCofactorPost,crtBlockCofactorSource,hm,ite_true]
      rw [he]
      apply (hJ x.tail).trans
      exact (Nat.mul_le_mul_left e (Nat.pow_le_pow_left (by simp : x.tail.length+1≤x.length+1) f)).trans
        (hjoin e f (by omega) (le_max_left f d) x)
    · by_cases hp0 : extendedCRTModulus x.tail=0
      · have hz : R x=0 := by simp only [R,crtBlockCofactorPost,hm,ite_false,hp0,ite_true,Bool.false_eq_true]
        rw [hz]
        exact Nat.zero_le _
      · have hlt : R x<extendedCRTModulus x.tail := by
          simp only [R,crtBlockCofactorPost,hm,ite_false,hp0]
          exact Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)
        rw [Nat.size_eq_bits_len]
        apply Nat.size_le.mpr
        apply hlt.trans
        apply (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hpBits x)).trans_le
        exact Nat.pow_le_pow_right (by decide) (hjoin c d (by omega) (le_max_right f d) x)
  · intro x
    simp only [R,crtBlockCofactorPost,crtBlockCofactorSource,List.headD_cons,List.tail_cons,ite_true]
  · intro z hAB hv hp
    have hd := crtBlockRawHeader_decode z
    have hv' : extendedCRTBound (crtBlockRawHeader z)≤extendedCRTExtra (crtBlockRawHeader z) := by rw [hd.1,hd.2.1];exact hAB
    have hp' : (extendedCRTModulus (crtBlockRawHeader z)).Prime := by rw [hd.2.2];exact hp
    have hh := hval (crtBlockRawHeader z) hv' hp'
    rw [hd.1,hd.2.1,hd.2.2] at hh
    dsimp only [R,crtBlockCofactorSource,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false]
    simp only [crtBlockCofactorPost,crtBlockCofactorSource,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,hp.ne_zero,hh]
    change ((crtPrimeBlockCofactor (crtBlockLower z) (extendedCRTBound z) (extendedCRTModulus z)%extendedCRTModulus z)*extendedCRTFactor z)%extendedCRTModulus z=_
    rw [crtPrimeBlockExtendedCofactor_formula _ _ _ _ hv]
    unfold extendedCRTFactor
    by_cases hq : extendedCRTExtra z=0 ∨ extendedCRTModulus z=extendedCRTExtra z
    · simp only [if_pos hq,Nat.mul_one,Nat.mod_mod]
    · simp only [if_neg hq]
      simp only [Nat.mul_mod,Nat.mod_mod,Nat.mul_comm]

end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma extendedCRTQueryU_correct (H : Word → ℕ) (z : Word) (c : ℕ) :
    taggedOracle (NaturalGraphLanguage H) (extendedCRTQueryU (z,c)) ↔ H (extendedCRTRawCofactorWord z)=c := by
  simp only [extendedCRTQueryU,List.cons_append,List.nil_append,taggedOracle,NaturalGraphLanguage,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

lemma extendedCRTQueryActive_correct (H : Word → ℕ) (deltaP : ℕ × ℕ → Word)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0) (z : Word) :
    taggedOracle (NaturalGraphLanguage H) (extendedCRTQueryActive deltaP z) ↔
      (extendedCRTModulus z).Prime ∧
        extendedCRTModulus z ∈ extendedCRTPrimeModuli (extendedCRTBound z) (extendedCRTExtra z) := by
  have hflag (B p : ℕ) : taggedOracle (NaturalGraphLanguage H)
      ([false,false]++Turing.MultiTapeTM.frame (deltaP (B,p))++(1 : ℕ).bits) ↔ p.Prime ∧ p≠2 ∧ p≤B := by
    simp only [List.cons_append,List.nil_append,taggedOracle,NaturalGraphLanguage,
      unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,hPrime]
    by_cases h : p.Prime ∧ p≠2 ∧ p≤B <;> simp [h]
  unfold extendedCRTQueryActive
  rw [extendedCRTPrimeModuli_mem]
  by_cases hn : extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z
  · rw [if_pos hn]
    by_cases hp2 : extendedCRTModulus z=2
    · simp only [if_pos hp2,taggedOracle]
      exact iff_of_true trivial ⟨by simpa only [hp2] using Nat.prime_two,Or.inl hn⟩
    · rw [if_neg hp2,hflag]
      have hq2 : extendedCRTExtra z≠2 := fun he => hp2 (hn.2.trans he)
      simp [hp2,hn,hq2]
  · rw [if_neg hn,hflag,or_iff_right hn,crtOddPrimeModuli_mem]
    tauto

lemma extendedCRT_raw_cofactor_residue (H : Word → ℕ)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=
      crtOddPrimeCofactor B e%p) (z : Word)
    (hv : ValidExtendedCRTPrime (extendedCRTBound z) (extendedCRTExtra z))
    (hp : (extendedCRTModulus z).Prime) :
    (H (extendedCRTRawCofactorWord z)*extendedCRTFactor z)%extendedCRTModulus z=
      extendedCRTPrimeCofactor (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z := by
  unfold extendedCRTRawCofactorWord
  rw [hco _ _ _ hp,extendedCRTPrimeCofactor_formula _ _ _ hv]
  unfold extendedCRTRawExclude extendedCRTFactor
  by_cases h0 : extendedCRTExtra z=0
  · simp [h0]
  · by_cases heq : extendedCRTModulus z=extendedCRTExtra z
    · simp [h0,heq,crtOddPrimeCofactor_zero]
    · simp [h0,heq,Nat.mod_mul_mod,Nat.mul_comm]

end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtBlockActiveQuery (deltaP : ℕ × ℕ → Word) (z : Word) : Word :=
  if extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z then extendedCRTQueryActive deltaP z
  else if crtBlockLower z<extendedCRTModulus z then extendedCRTQueryActive deltaP z else [true,false]

lemma native_crtBlockActiveQuery (deltaP : ℕ × ℕ → Word)
    (hP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits) :
    ComputableTidilyInPolyTime (crtBlockActiveQuery deltaP) encBits encBits := by
  have hn : ComputableTidilyInPolyTime (fun z => decide (extendedCRTExtra z≠0)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 0))
  have hnew := decide_and hn (decide_eq' native_extendedCRTModulus native_extendedCRTExtra)
  have hactive := native_extendedCRTQueryActive deltaP hP
  exact (ite_decide hnew hactive (ite_decide (binary_lt' native_crtBlockLower native_extendedCRTModulus)
    hactive (const [true,false]))).of_enc_eq (fun _ => rfl)

lemma crtBlockActiveQuery_correct (H : Word → ℕ) (deltaP : ℕ × ℕ → Word)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0) (z : Word) :
    taggedOracle (NaturalGraphLanguage H) (crtBlockActiveQuery deltaP z) ↔
      (extendedCRTModulus z).Prime ∧ extendedCRTModulus z ∈ crtPrimeBlockExtendedModuli
        (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) := by
  unfold crtBlockActiveQuery
  rw [crtPrimeBlockExtendedModuli_mem]
  by_cases hn : extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z
  · rw [if_pos hn,extendedCRTQueryActive_correct H deltaP hPrime z,extendedCRTPrimeModuli_mem]
    tauto
  · rw [if_neg hn]
    by_cases hb : crtBlockLower z<extendedCRTModulus z
    · rw [if_pos hb,extendedCRTQueryActive_correct H deltaP hPrime z,extendedCRTPrimeModuli_mem,
        or_iff_right hn,or_iff_right hn,crtOddPrimeModuli_mem,crtPrimeBlockModuli_mem]
      tauto
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff,not_and,not_or]
      intro hp
      refine ⟨fun h₁ h₂ => hn ⟨h₁,h₂⟩,?_⟩
      rw [crtPrimeBlockModuli_mem]
      tauto

end APSCounting893.Main
end Component_46

section Component_47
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
end Component_47

section Component_48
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
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPrimeBlockProduct_pos (A B : ℕ) : 0<crtPrimeBlockProduct A B := by
  apply Finset.prod_pos
  intro p hp
  exact ((crtPrimeBlockModuli_mem A B p).mp hp).2.2.1.pos

lemma crtPrimeBlockProduct_coprime_new (A B q : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) (hq : q≠0) :
    Nat.Coprime (crtPrimeBlockProduct A B) q := by
  have hqp := (hv.resolve_left hq).1
  apply Nat.Coprime.prod_left
  intro p hp
  have hpp := ((crtPrimeBlockModuli_mem A B p).mp hp).2.2.1
  apply Nat.Coprime.symm
  apply hqp.coprime_iff_not_dvd.mpr
  intro hd
  have he : q=p := (hpp.eq_one_or_self_of_dvd q hd).resolve_left hqp.ne_one
  exact (hv.resolve_left hq).2 (he.symm ▸ hp)

lemma crtPrimeBlockTrial_new (A B q X i : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) (hq : q≠0) :
    crtPrimeBlockTrial A B q X i=(Nat.chineseRemainder (crtPrimeBlockProduct_coprime_new A B q hv hq) X i).val := by
  unfold crtPrimeBlockTrial
  rw [if_neg hq,dif_pos (crtPrimeBlockProduct_coprime_new A B q hv hq)]

lemma crtPrimeBlockTrial_lt (A B q X i : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) (hq : q≠0) :
    crtPrimeBlockTrial A B q X i<crtPrimeBlockProduct A B*q := by
  rw [crtPrimeBlockTrial_new A B q X i hv hq]
  exact Nat.chineseRemainder_lt_mul _ _ _ (crtPrimeBlockProduct_pos A B).ne' hq

lemma crtPrimeBlockTrial_mod_old (A B q X i : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) (hq : q≠0) :
    crtPrimeBlockTrial A B q X i%crtPrimeBlockProduct A B=X%crtPrimeBlockProduct A B := by
  rw [crtPrimeBlockTrial_new A B q X i hv hq]
  exact (Nat.chineseRemainder (crtPrimeBlockProduct_coprime_new A B q hv hq) X i).prop.1

lemma crtPrimeBlockTrial_mod_new (A B q X i : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) (hq : q≠0) :
    crtPrimeBlockTrial A B q X i%q=i%q := by
  rw [crtPrimeBlockTrial_new A B q X i hv hq]
  exact (Nat.chineseRemainder (crtPrimeBlockProduct_coprime_new A B q hv hq) X i).prop.2

lemma crtPrimeBlockTrial_mod_prime (A B q X i p : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) (hq : q≠0)
    (hp : p ∈ crtPrimeBlockModuli A B) : crtPrimeBlockTrial A B q X i%p=X%p := by
  have hd : p ∣ crtPrimeBlockProduct A B := Finset.dvd_prod_of_mem (fun n => n) hp
  have hc : Nat.ModEq (crtPrimeBlockProduct A B) (crtPrimeBlockTrial A B q X i) X := crtPrimeBlockTrial_mod_old A B q X i hv hq
  exact hc.of_dvd hd

lemma crtPrimeBlockTrial_below_old (A B q X i : ℕ) (hv : ValidCRTPrimeBlockExtra A B q) (hq : q≠0)
    (hX : X<crtPrimeBlockProduct A B) (hi : i<q) :
    crtPrimeBlockTrial A B q X i<crtPrimeBlockProduct A B ↔ i=X%q := by
  have hh := crt_extension_candidate_below_old_modulus (crtPrimeBlockProduct A B) q X (crtPrimeBlockTrial A B q X i)
    (crtPrimeBlockProduct_coprime_new A B q hv hq) hX (crtPrimeBlockTrial_lt A B q X i hv hq)
    (by rw [crtPrimeBlockTrial_mod_old A B q X i hv hq,Nat.mod_eq_of_lt hX])
  simpa only [crtPrimeBlockTrial_mod_new A B q X i hv hq,Nat.mod_eq_of_lt hi] using hh

end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtBlockTrialContext (z : Word) : Word := (dropFrame (extendedCRTWord z)).tail
def crtBlockTrialSide (z : Word) : Bool := (dropFrame (extendedCRTWord z)).headD false
def crtBlockTrialOriginal (z : Word) : Word := extendedCRTWord (crtBlockTrialContext z)
def crtBlockTrialIndex (z : Word) : ℕ := extendedCRTModulus (crtBlockTrialContext z)
def crtBlockTrialNew (z : Word) : Bool := decide (extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z)
def crtBlockTrialOldResidueWord (deltaR : Word × ℕ → Word) (z : Word) : Word :=
  true::true::deltaR (pairWord (crtBlockTrialOriginal z) (extendedCRTBound z).bits,extendedCRTModulus z)

def crtBlockTrialResidue (R : Word → ℕ) (deltaR : Word × ℕ → Word) (z : Word) : ℕ :=
  if crtBlockTrialSide z then if crtBlockTrialNew z then R (false::z) else 0
  else if crtBlockTrialNew z then crtBlockTrialIndex z%extendedCRTModulus z
  else R (crtBlockTrialOldResidueWord deltaR z)

def crtBlockTrialResidueQuery (deltaR : Word × ℕ → Word) (x : Word × ℕ) : Word :=
  if crtBlockTrialSide x.1 then
    if crtBlockTrialNew x.1 then [false,false]++frame (false::x.1)++x.2.bits else [true,decide (0=x.2)]
  else if crtBlockTrialNew x.1 then [true,decide (crtBlockTrialIndex x.1%extendedCRTModulus x.1=x.2)]
    else [false,false]++frame (crtBlockTrialOldResidueWord deltaR x.1)++x.2.bits

attribute [local irreducible] crtBlockTrialContext crtBlockTrialSide crtBlockTrialOriginal crtBlockTrialIndex
  crtBlockTrialNew crtBlockTrialOldResidueWord crtBlockTrialResidueQuery
lemma native_crtBlockTrialContext : ComputableTidilyInPolyTime crtBlockTrialContext encBits encBits :=
  (bitsTail.comp (ComputableTidilyInPolyTime.dropFrame.comp native_extendedCRTWord)).of_enc_eq
    (fun _ => by unfold crtBlockTrialContext;rfl)
lemma native_crtBlockTrialSide : ComputableTidilyInPolyTime crtBlockTrialSide encBits encBool :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp
    (ComputableTidilyInPolyTime.dropFrame.comp native_extendedCRTWord)).of_enc_eq
    (fun _ => by unfold crtBlockTrialSide;rfl)
lemma native_crtBlockTrialOriginal : ComputableTidilyInPolyTime crtBlockTrialOriginal encBits encBits :=
  (native_extendedCRTWord.comp native_crtBlockTrialContext).of_enc_eq (fun _ => by unfold crtBlockTrialOriginal;rfl)
lemma native_crtBlockTrialIndex : ComputableTidilyInPolyTime crtBlockTrialIndex encBits encNat :=
  (native_extendedCRTModulus.comp native_crtBlockTrialContext).of_enc_eq (fun _ => by unfold crtBlockTrialIndex;rfl)
lemma native_crtBlockTrialNew : ComputableTidilyInPolyTime crtBlockTrialNew encBits encBool := by
  have hn : ComputableTidilyInPolyTime (fun z => decide (extendedCRTExtra z≠0)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 0))
  exact (decide_and hn (decide_eq' native_extendedCRTModulus native_extendedCRTExtra)).of_enc_eq
    (fun _ => by unfold crtBlockTrialNew;rfl)
lemma native_crtBlockTrialOldResidueWord (deltaR : Word × ℕ → Word)
    (hR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (crtBlockTrialOldResidueWord deltaR) encBits encBits := by
  have hs := bitsAppend ((bitsFrame encBits).comp native_crtBlockTrialOriginal) (natBits.comp native_extendedCRTBound)
  exact (bitsCons (const true) (bitsCons (const true) (hR.comp (hs.prod native_extendedCRTModulus)))).of_enc_eq
    (fun _ => by unfold crtBlockTrialOldResidueWord;rfl)

lemma native_crtBlockTrialResidueQuery (deltaR : Word × ℕ → Word)
    (hR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (crtBlockTrialResidueQuery deltaR) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hz := hi.fst'
  have ha := hi.snd'
  have hpos (w : Word × ℕ → Word) (hw : ComputableTidilyInPolyTime w (encPair encBits encNat) encBits) :
      ComputableTidilyInPolyTime (fun x : Word × ℕ => [false,false]++frame (w x)++x.2.bits)
        (encPair encBits encNat) encBits :=
    (bitsAppend (bitsAppend (const [false,false]) ((bitsFrame encBits).comp hw)) (natBits.comp ha)).of_enc_eq (fun _ => rfl)
  have hm := hpos _ (bitsCons (const false) hz)
  have hr := hpos _ ((native_crtBlockTrialOldResidueWord deltaR hR).comp hz)
  have hc := bitsCons (const true) (bitsCons (decide_eq' (const 0) ha) (const []))
  have ht := bitsCons (const true) (bitsCons (decide_eq'
    (binary_mod' (native_crtBlockTrialIndex.comp hz) (native_extendedCRTModulus.comp hz)) ha) (const []))
  exact ((native_crtBlockTrialSide.comp hz).cond ((native_crtBlockTrialNew.comp hz).cond hm hc)
    ((native_crtBlockTrialNew.comp hz).cond ht hr)).of_enc_eq
    (fun _ => by unfold crtBlockTrialResidueQuery;rfl)

lemma crtBlockTrialResidueQuery_correct (R : Word → ℕ) (deltaR : Word × ℕ → Word) (z : Word) (a : ℕ) :
    taggedOracle (NaturalGraphLanguage R) (crtBlockTrialResidueQuery deltaR (z,a)) ↔ crtBlockTrialResidue R deltaR z=a := by
  unfold crtBlockTrialResidueQuery crtBlockTrialResidue
  split <;> split <;> simp only [List.cons_append,List.nil_append,List.append_assoc,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,decide_eq_true_eq]

end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

def crtBlockTrialValue (F : Word → ℕ) (w : Word) : ℕ :=
  let A := ofBits (unframe w)
  let ctx := (dropFrame w).tail
  if (dropFrame w).headD false then crtPrimeBlockProduct A (extendedCRTBound ctx)
  else crtPrimeBlockTrial A (extendedCRTBound ctx) (extendedCRTExtra ctx) (F (extendedCRTWord ctx)) (extendedCRTModulus ctx)

def CRTBlockTrialGoodHeader (Good : Word → ℕ → Prop) (z : Word) : Prop :=
  extendedCRTBound z=extendedCRTBound (crtBlockTrialContext z) ∧
  extendedCRTExtra z=extendedCRTExtra (crtBlockTrialContext z) ∧
  crtBlockLower z=ofBits (unframe (crtBlockTrialOriginal z)) ∧
  crtBlockLower z≤extendedCRTBound z ∧
  ((extendedCRTExtra z).Prime ∧ extendedCRTExtra z ∉ crtPrimeBlockModuli (crtBlockLower z) (extendedCRTBound z)) ∧
  Good (crtBlockTrialOriginal z) (extendedCRTBound z)

lemma crtBlockTrialResidue_is_actual (R H F : Word → ℕ) (Good : Word → ℕ → Prop) (deltaR : Word × ℕ → Word)
    (hcarry : ∀ x,R (true::true::x)=H x)
    (hR : ∀ B w p,Good w B → p ∈ crtPrimeBlockModuli (ofBits (unframe w)) B → H (deltaR (pairWord w B.bits,p))=F w%p)
    (hco : ∀ z,crtBlockLower z≤extendedCRTBound z → ValidCRTPrimeBlockExtra (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) →
      (extendedCRTModulus z).Prime → R (false::z)=crtPrimeBlockExtendedCofactor
        (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z)
    (z : Word) (hg : CRTBlockTrialGoodHeader Good z)
    (hp : extendedCRTModulus z ∈ crtPrimeBlockExtendedModuli (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z)) :
    crtBlockTrialResidue R deltaR z=crtBlockTrialValue F (extendedCRTWord z)%extendedCRTModulus z := by
  rcases hg with ⟨hB,hq,hA,hAB,hfresh,hGood⟩
  let A := crtBlockLower z
  let B := extendedCRTBound z
  let q := extendedCRTExtra z
  let p := extendedCRTModulus z
  have hv : ValidCRTPrimeBlockExtra A B q := Or.inr hfresh
  have hpp : p.Prime := crtPrimeBlockExtendedModuli_prime A B q hv p hp
  have hvalue : crtBlockTrialValue F (extendedCRTWord z)=
      if crtBlockTrialSide z then crtPrimeBlockProduct A B
      else crtPrimeBlockTrial A B q (F (crtBlockTrialOriginal z)) (crtBlockTrialIndex z) := by
    change (if crtBlockTrialSide z then crtPrimeBlockProduct A (extendedCRTBound (crtBlockTrialContext z))
      else crtPrimeBlockTrial A (extendedCRTBound (crtBlockTrialContext z)) (extendedCRTExtra (crtBlockTrialContext z))
        (F (crtBlockTrialOriginal z)) (crtBlockTrialIndex z))=_
    rw [←hB,←hq]
  rw [hvalue]
  unfold crtBlockTrialResidue
  by_cases hs : crtBlockTrialSide z=true
  · rw [if_pos hs,if_pos hs]
    by_cases hn : crtBlockTrialNew z=true
    · rw [if_pos hn,hco z hAB hv hpp,crtPrimeBlockExtendedCofactor_formula A B q p hv]
      have hh : q≠0 ∧ p=q := by simpa only [crtBlockTrialNew,decide_eq_true_eq] using hn
      rw [if_pos (Or.inr hh.2)]
      have hnot : p ∉ crtPrimeBlockModuli A B := by rw [hh.2];exact hfresh.2
      unfold crtPrimeBlockCofactor
      rw [Finset.erase_eq_of_notMem hnot]
      rfl
    · rw [if_neg hn]
      have hm : p ∈ crtPrimeBlockModuli A B := by
        rcases (crtPrimeBlockExtendedModuli_mem A B q p).mp hp with h|h
        · exact False.elim (hn (by simpa only [crtBlockTrialNew,decide_eq_true_eq] using h))
        · exact h
      exact (Nat.mod_eq_zero_of_dvd (Finset.dvd_prod_of_mem (fun n => n) hm)).symm
  · rw [if_neg hs,if_neg hs]
    by_cases hn : crtBlockTrialNew z=true
    · rw [if_pos hn]
      have hh : q≠0 ∧ p=q := by simpa only [crtBlockTrialNew,decide_eq_true_eq] using hn
      change crtBlockTrialIndex z%p=crtPrimeBlockTrial A B q (F (crtBlockTrialOriginal z)) (crtBlockTrialIndex z)%p
      rw [hh.2,crtPrimeBlockTrial_mod_new A B q _ _ hv hh.1]
    · rw [if_neg hn]
      have hm : p ∈ crtPrimeBlockModuli A B := by
        rcases (crtPrimeBlockExtendedModuli_mem A B q p).mp hp with h|h
        · exact False.elim (hn (by simpa only [crtBlockTrialNew,decide_eq_true_eq] using h))
        · exact h
      unfold crtBlockTrialOldResidueWord
      rw [hcarry,hR B _ p hGood (by change p ∈ crtPrimeBlockModuli _ B;rw [←hA];exact hm)]
      exact (crtPrimeBlockTrial_mod_prime A B q _ _ p hv hfresh.1.ne_zero hm).symm

end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtBlockTrialSelectedWord (b : Bool) (x : Word) : Word :=
  pairWord (ofBits (unframe (extendedCRTWord x))).bits (b::x)

lemma native_crtBlockTrialSelectedWord (b : Bool) :
    ComputableTidilyInPolyTime (crtBlockTrialSelectedWord b) encBits encBits := by
  have ha := natBits.comp (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp native_extendedCRTWord))
  exact (bitsAppend ((bitsFrame encBits).comp ha) (bitsCons (const b) (id' (encIn:=encBits)))).of_enc_eq
    (fun _ => rfl)

lemma crtBlockTrialSelectedWord_length (x : Word) :
    (crtBlockTrialSelectedWord false x).length=(crtBlockTrialSelectedWord true x).length := by
  unfold crtBlockTrialSelectedWord
  change (frame _++false::x).length=(frame _++true::x).length
  simp only [List.length_append,List.length_cons]

lemma crtBlockTrialSelectedWord_decode (b : Bool) (x : Word) (B q p : ℕ) :
    let z := pairWord (crtBlockTrialSelectedWord b x) (pairWord B.bits (pairWord q.bits p.bits))
    crtBlockLower z=ofBits (unframe (extendedCRTWord x)) ∧
    crtBlockTrialSide z=b ∧ crtBlockTrialContext z=x ∧
    crtBlockTrialOriginal z=extendedCRTWord x ∧ crtBlockTrialIndex z=extendedCRTModulus x := by
  dsimp only
  have hw := (extendedCRT_decode (crtBlockTrialSelectedWord b x) B q p).1
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [crtBlockLower,crtBlockTrialSide,crtBlockTrialContext,crtBlockTrialOriginal,crtBlockTrialIndex]
  rw [hw]
  simp only [crtBlockTrialSelectedWord,unframe_pairWord,dropFrame_pairWord,List.headD_cons,List.tail_cons,hbits,and_self]

lemma crtBlockTrialValue_selected (F : Word → ℕ) (b : Bool) (x : Word) :
    crtBlockTrialValue F (crtBlockTrialSelectedWord b x)=
      if b then crtPrimeBlockProduct (ofBits (unframe (extendedCRTWord x))) (extendedCRTBound x)
      else crtPrimeBlockTrial (ofBits (unframe (extendedCRTWord x))) (extendedCRTBound x) (extendedCRTExtra x)
        (F (extendedCRTWord x)) (extendedCRTModulus x) := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [crtBlockTrialValue,crtBlockTrialSelectedWord,unframe_pairWord,dropFrame_pairWord,List.headD_cons,List.tail_cons,hbits]

end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open scoped BigOperators

def ValidCRTBlockTrial (F : Word → ℕ) (Good : Word → ℕ → Prop) (x : Word) : Prop :=
  let A := ofBits (unframe (extendedCRTWord x))
  A≤extendedCRTBound x ∧ (extendedCRTExtra x).Prime ∧ extendedCRTExtra x ∉ crtPrimeBlockModuli A (extendedCRTBound x) ∧
    F (extendedCRTWord x)<crtPrimeBlockProduct A (extendedCRTBound x) ∧ Good (extendedCRTWord x) (extendedCRTBound x)

def crtBlockCofactorValueQuery (x : Word × ℕ) : Word := [false,false]++frame (false::x.1)++x.2.bits
lemma native_crtBlockCofactorValueQuery : ComputableTidilyInPolyTime crtBlockCofactorValueQuery (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  exact (bitsAppend (bitsAppend (const [false,false]) ((bitsFrame encBits).comp (bitsCons (const false) hi.fst')))
    (natBits.comp hi.snd')).of_enc_eq (fun _ => rfl)
lemma crtBlockCofactorValueQuery_correct (R : Word → ℕ) (z : Word) (a : ℕ) :
    taggedOracle (NaturalGraphLanguage R) (crtBlockCofactorValueQuery (z,a)) ↔ R (false::z)=a := by
  simp only [crtBlockCofactorValueQuery,List.cons_append,List.nil_append,List.append_assoc,taggedOracle,NaturalGraphLanguage,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]

lemma uniform_crt_prime_block_trial_comparison (R H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage R)) (hshort : ∀ x,(R x).bits.length ≤ polyBound e f x.length)
    (hcarry : ∀ x,R (true::true::x)=H x)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,R (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtPrimeBlockModuli (ofBits (unframe w)) B → H (deltaR (pairWord w B.bits,p))=F w%p)
    (hco : ∀ z,crtBlockLower z≤extendedCRTBound z → ValidCRTPrimeBlockExtra (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) →
      (extendedCRTModulus z).Prime → R (false::z)=crtPrimeBlockExtendedCofactor
        (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z) :
    ∃ L : Language,AtCHLevel (j+94) L ∧
      (∀ x,ValidCRTBlockTrial F Good x →
        (L (false::x) ↔ crtPrimeBlockTrial (ofBits (unframe (extendedCRTWord x))) (extendedCRTBound x) (extendedCRTExtra x)
          (F (extendedCRTWord x)) (extendedCRTModulus x)<crtPrimeBlockProduct (ofBits (unframe (extendedCRTWord x))) (extendedCRTBound x))) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (R q).testBit k=true) := by
  let S := fun w B q => crtPrimeBlockExtendedModuli (ofBits (unframe w)) B q
  let G := CRTBlockTrialGoodHeader Good
  have hSP : ∀ z,G z → ∀ p ∈ S (extendedCRTWord z) (extendedCRTBound z) (extendedCRTExtra z),p.Prime := by
    intro z hg p hp
    exact crtPrimeBlockExtendedModuli_prime _ _ _ (Or.inr hg.2.2.2.2.1) p hp
  have hU (z : Word) (hg : G z) (hp : extendedCRTModulus z ∈ S (extendedCRTWord z) (extendedCRTBound z) (extendedCRTExtra z)) :
      R (false::z)=(∏ p ∈ (S (extendedCRTWord z) (extendedCRTBound z) (extendedCRTExtra z)).erase (extendedCRTModulus z),p)%extendedCRTModulus z := by
    exact hco z hg.2.2.2.1 (Or.inr hg.2.2.2.2.1) (hSP z hg _ hp)
  let left := crtBlockTrialSelectedWord false
  let right := crtBlockTrialSelectedWord true
  have hlow (b : Bool) (x : Word) : ofBits (unframe (crtBlockTrialSelectedWord b x))=ofBits (unframe (extendedCRTWord x)) := by
    simp only [crtBlockTrialSelectedWord,unframe_pairWord,ofBits,Nat.foldr_bit_bits]
  have hsets : ∀ x,ValidCRTBlockTrial F Good x → S (left x) (extendedCRTBound x) (extendedCRTExtra x)=S (right x) (extendedCRTBound x) (extendedCRTExtra x) := by
    intro x hx
    change crtPrimeBlockExtendedModuli _ _ _=crtPrimeBlockExtendedModuli _ _ _
    rw [hlow false x,hlow true x]
  have hgood : ∀ x,ValidCRTBlockTrial F Good x → ∀ p ∈ S (left x) (extendedCRTBound x) (extendedCRTExtra x),
      G (extendedQueryDataWord (left x) (extendedCRTBound x) (extendedCRTExtra x) p) ∧
      G (extendedQueryDataWord (right x) (extendedCRTBound x) (extendedCRTExtra x) p) := by
    intro x hx p hp
    have hg (b : Bool) : G (extendedQueryDataWord (crtBlockTrialSelectedWord b x) (extendedCRTBound x) (extendedCRTExtra x) p) := by
      have hd := extendedCRT_decode (crtBlockTrialSelectedWord b x) (extendedCRTBound x) (extendedCRTExtra x) p
      have hb := crtBlockTrialSelectedWord_decode b x (extendedCRTBound x) (extendedCRTExtra x) p
      change CRTBlockTrialGoodHeader Good (pairWord (crtBlockTrialSelectedWord b x) (pairWord (extendedCRTBound x).bits (pairWord (extendedCRTExtra x).bits p.bits)))
      unfold CRTBlockTrialGoodHeader
      rw [hd.2.1,hd.2.2.1,hb.1,hb.2.2.1,hb.2.2.2.1]
      exact ⟨rfl,rfl,rfl,hx.1,⟨hx.2.1,hx.2.2.1⟩,hx.2.2.2.2⟩
    exact ⟨hg false,hg true⟩
  have hX : ∀ x,ValidCRTBlockTrial F Good x → crtBlockTrialValue F (left x)<∏ p ∈ S (left x) (extendedCRTBound x) (extendedCRTExtra x),p := by
    intro x hx
    rw [crtBlockTrialValue_selected]
    change crtPrimeBlockTrial _ _ _ _ _<crtPrimeBlockExtendedProduct _ _ _
    rw [hlow false x,crtPrimeBlockExtendedProduct_formula _ _ _ (Or.inr ⟨hx.2.1,hx.2.2.1⟩),if_neg hx.2.1.ne_zero,Nat.mul_comm (extendedCRTExtra x)]
    exact crtPrimeBlockTrial_lt _ _ _ _ _ (Or.inr ⟨hx.2.1,hx.2.2.1⟩) hx.2.1.ne_zero
  have hY : ∀ x,ValidCRTBlockTrial F Good x → crtBlockTrialValue F (right x)<∏ p ∈ S (left x) (extendedCRTBound x) (extendedCRTExtra x),p := by
    intro x hx
    rw [crtBlockTrialValue_selected]
    change crtPrimeBlockProduct _ _<crtPrimeBlockExtendedProduct _ _ _
    rw [hlow false x,crtPrimeBlockExtendedProduct_formula _ _ _ (Or.inr ⟨hx.2.1,hx.2.2.1⟩),if_neg hx.2.1.ne_zero]
    have hm := crtPrimeBlockProduct_pos (ofBits (unframe (extendedCRTWord x))) (extendedCRTBound x)
    nlinarith [hx.2.1.two_le]
  obtain ⟨L,hLG,hcmp,hkeep⟩ := uniform_selected_crt_comparison R (crtBlockTrialResidue R deltaR) (fun z => R (false::z))
    (crtBlockTrialValue F) S G (ValidCRTBlockTrial F Good) j e f hG hshort hSP
    (crtBlockTrialResidueQuery deltaR) crtBlockCofactorValueQuery (crtBlockActiveQuery deltaP)
    (native_crtBlockTrialResidueQuery deltaR hdR) native_crtBlockCofactorValueQuery (native_crtBlockActiveQuery deltaP hdP)
    (crtBlockTrialResidueQuery_correct R deltaR) (crtBlockCofactorValueQuery_correct R) (crtBlockActiveQuery_correct R deltaP hPrime)
    (crtBlockTrialResidue_is_actual R H F Good deltaR hcarry hR hco) hU left right extendedCRTBound extendedCRTExtra
    (native_crtBlockTrialSelectedWord false) (native_crtBlockTrialSelectedWord true) native_extendedCRTBound native_extendedCRTExtra
    hsets (fun x hx => crtPrimeBlockExtendedModuli_subset _ _ _) hgood (fun x hx => crtBlockTrialSelectedWord_length x) hX hY
  refine ⟨L,hLG,?_,hkeep⟩
  intro x hx
  have hh := hcmp x hx
  simpa only [left,right,crtBlockTrialValue_selected,Bool.false_eq_true,ite_false,ite_true] using hh

end APSCounting893.Main
end Component_53

section Component_54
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
end Component_54

section Component_55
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
end Component_55

section Component_56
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
end Component_56

section Component_57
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
end Component_57

section Component_58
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
end Component_58

section Component_59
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
end Component_59

section Component_60
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma bounded_crt_trial_selection (H V : Word → ℕ) (Valid : Word → Prop) (L : Language) (j e f : ℕ)
    (hL : AtCHLevel j L) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hV : ∀ x,Valid x → V x<extendedCRTExtra x)
    (htrial : ∀ x,Valid x → ∀ n,n<extendedCRTExtra x →
      (L (false::crtTrialReplaceIndex x n) ↔ n=V x))
    (hcarry : ∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+11) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,R (true::x)=H x) ∧ (∀ x,Valid x → R (false::x)=V x) := by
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
    have hi := hV x hx
    apply crt_boundedLeast_unique A a b (false::x) (V x)
    · apply hi.trans
      apply (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hqBits x)).trans_le
      exact Nat.pow_le_pow_right (by decide) (hdom c d (by dsimp [a];omega) (le_max_right f d) x false)
    · apply (hcode (false::x) (V x)).mpr
      exact ⟨hi,(htrial x hx _ hi).mpr rfl⟩
    · intro n hn
      have hh := (hcode (false::x) n).mp hn
      exact (htrial x hx n hh.1).mp hh.2

end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma crt_block_new_prime_from_cofactor_graph (R H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage R)) (hshort : ∀ x,(R x).bits.length ≤ polyBound e f x.length)
    (hcarry : ∀ x,R (true::true::x)=H x)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,R (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtPrimeBlockModuli (ofBits (unframe w)) B → H (deltaR (pairWord w B.bits,p))=F w%p)
    (hco : ∀ z,crtBlockLower z≤extendedCRTBound z → ValidCRTPrimeBlockExtra (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) →
      (extendedCRTModulus z).Prime → R (false::z)=crtPrimeBlockExtendedCofactor
        (crtBlockLower z) (extendedCRTBound z) (extendedCRTExtra z) (extendedCRTModulus z)%extendedCRTModulus z) :
    ∃ (K : Word → ℕ) (a b : ℕ),AtCHLevel (j+105) (NaturalGraphLanguage K) ∧
      (∀ x,(K x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,K (true::x)=R x) ∧
      (∀ x,ValidCRTBlockTrial F Good x → K (false::x)=F (extendedCRTWord x)%extendedCRTExtra x) := by
  obtain ⟨L,hL,hcmp,hkeep⟩ := uniform_crt_prime_block_trial_comparison R H F Good j e f hG hshort hcarry deltaP hdP hPrime deltaR hdR hR hco
  let V := fun x => F (extendedCRTWord x)%extendedCRTExtra x
  have hV : ∀ x,ValidCRTBlockTrial F Good x → V x<extendedCRTExtra x :=
    fun x hx => Nat.mod_lt _ hx.2.1.pos
  have htrial : ∀ x,ValidCRTBlockTrial F Good x → ∀ n,n<extendedCRTExtra x →
      (L (false::crtTrialReplaceIndex x n) ↔ n=V x) := by
    intro x hx n hn
    have hd : extendedCRTWord (crtTrialReplaceIndex x n)=extendedCRTWord x ∧
        extendedCRTBound (crtTrialReplaceIndex x n)=extendedCRTBound x ∧
        extendedCRTExtra (crtTrialReplaceIndex x n)=extendedCRTExtra x ∧
        extendedCRTModulus (crtTrialReplaceIndex x n)=n := extendedCRT_decode _ _ _ _
    have hv' : ValidCRTBlockTrial F Good (crtTrialReplaceIndex x n) := by
      unfold ValidCRTBlockTrial
      rw [hd.1,hd.2.1,hd.2.2.1]
      exact hx
    have hc := hcmp (crtTrialReplaceIndex x n) hv'
    rw [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2] at hc
    exact hc.trans (crtPrimeBlockTrial_below_old _ _ _ _ n (Or.inr ⟨hx.2.1,hx.2.2.1⟩) hx.2.1.ne_zero hx.2.2.2.1 hn)
  obtain ⟨K,a,b,hKG,hKbits,hcarryK,hvalue⟩ := bounded_crt_trial_selection R V (ValidCRTBlockTrial F Good) L (j+94) e f hL hshort hV htrial hkeep
  exact ⟨K,a,b,by simpa only [Nat.add_assoc] using hKG,hKbits,hcarryK,hvalue⟩

lemma uniform_prime_block_base_extension_proof (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtPrimeBlockModuli (ofBits (unframe w)) B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ (K : Word → ℕ) (a b : ℕ),AtCHLevel (j+123) (NaturalGraphLanguage K) ∧
      (∀ x,(K x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,K (true::true::true::x)=H x) ∧
      (∀ x,ValidCRTBlockTrial F Good x → K (false::x)=F (extendedCRTWord x)%extendedCRTExtra x) := by
  obtain ⟨J,a,b,hJG,hJbits,hJcarry,hJzero,hJval⟩ := interval_crt_cofactor_residue_oracle H j e f hG hshort hco deltaP hdP hPrime
  obtain ⟨R,c,d,hRG,hRbits,hRcarry,hRval⟩ := extended_prime_block_cofactor_graph J (j+14) a b hJG hJbits hJval
  have hcarry : ∀ x,R (true::true::x)=H x := fun x => (hRcarry (true::x)).trans (hJcarry x)
  let deltaP' := fun z => true::true::deltaP z
  have hdP' : ComputableTidilyInPolyTime deltaP' (encPair encNat encNat) encBits := bitsCons (const true) (bitsCons (const true) hdP)
  have hPrime' : ∀ B p,R (deltaP' (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0 := by
    intro B p
    rw [hcarry,hPrime]
  obtain ⟨K,u,v,hKG,hKbits,hKcarry,hKval⟩ := crt_block_new_prime_from_cofactor_graph R H F Good (j+18) c d
    (by simpa only [Nat.add_assoc] using hRG) hRbits hcarry deltaP' hdP' hPrime' deltaR hdR hR hRval
  refine ⟨K,u,v,by simpa only [Nat.add_assoc] using hKG,hKbits,?_,hKval⟩
  intro x
  exact (hKcarry (true::true::x)).trans (hcarry x)

end APSCounting893.Main
end Component_61

section Component_62
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtBlockOldResidueGuard (x : Word) : Prop :=
  extendedCRTExtra x≠2 ∧ ofBits (unframe (extendedCRTWord x))<extendedCRTExtra x ∧ extendedCRTExtra x≤extendedCRTBound x

instance (x : Word) : Decidable (crtBlockOldResidueGuard x) := by unfold crtBlockOldResidueGuard;infer_instance

def crtBlockBaseExtensionSource (deltaR : Word × ℕ → Word) (x : Word) : Word :=
  if x.headD false then true::true::true::x.tail
  else if crtBlockOldResidueGuard x.tail then
    true::true::true::deltaR (pairWord (extendedCRTWord x.tail) (extendedCRTBound x.tail).bits,extendedCRTExtra x.tail)
  else false::x.tail

lemma native_crtBlockOldResidueGuard : ComputableTidilyInPolyTime (fun x => decide (crtBlockOldResidueGuard x)) encBits encBool := by
  have hne : ComputableTidilyInPolyTime (fun x => decide (extendedCRTExtra x≠2)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 2))
  have ha := bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp native_extendedCRTWord)
  exact (decide_and hne (decide_and (binary_lt' ha native_extendedCRTExtra)
    (binary_le' native_extendedCRTExtra native_extendedCRTBound))).of_enc_eq (fun _ => rfl)

lemma native_crtBlockBaseExtensionSource (deltaR : Word × ℕ → Word)
    (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (crtBlockBaseExtensionSource deltaR) encBits encBits := by
  have hw := native_extendedCRTWord.comp bitsTail
  have hb := natBits.comp (native_extendedCRTBound.comp bitsTail)
  have hp := native_extendedCRTExtra.comp bitsTail
  have hs := bitsAppend ((bitsFrame encBits).comp hw) hb
  have hold := hdR.comp (hs.prod hp)
  have hquery := bitsCons (const true) (bitsCons (const true) (bitsCons (const true) hold))
  have hkeep := bitsCons (const true) (bitsCons (const true) (bitsCons (const true) bitsTail))
  have hnew := bitsCons (const false) bitsTail
  have hm := headD (encA:=encBool) (encL:=encBits) false
  exact (hm.cond hkeep (ite_decide (native_crtBlockOldResidueGuard.comp bitsTail) hquery hnew)).of_enc_eq (fun _ => rfl)

lemma uniform_prime_block_all_residues_proof (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtPrimeBlockModuli (ofBits (unframe w)) B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ (C : Word → ℕ) (a b : ℕ),AtCHLevel (j+124) (NaturalGraphLanguage C) ∧
      (∀ x,(C x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,C (true::x)=H x) ∧
      (∀ x,ofBits (unframe (extendedCRTWord x))≤extendedCRTBound x →
        F (extendedCRTWord x)<crtPrimeBlockProduct (ofBits (unframe (extendedCRTWord x))) (extendedCRTBound x) →
        Good (extendedCRTWord x) (extendedCRTBound x) → (extendedCRTExtra x).Prime →
        C (false::x)=F (extendedCRTWord x)%extendedCRTExtra x) := by
  obtain ⟨K,u,v,hKG,hKbits,hKcarry,hKval⟩ := uniform_prime_block_base_extension_proof H F Good j e f hG hshort hco deltaP hdP hPrime deltaR hdR hR
  let delta := crtBlockBaseExtensionSource deltaR
  have hd := native_crtBlockBaseExtensionSource deltaR hdR
  let C := fun x => K (delta x)
  have hCG : AtCHLevel (j+124) (NaturalGraphLanguage C) := by
    simpa only [Nat.add_assoc] using hKG.short_graph_precomp delta hd
  obtain ⟨a,b,hCbits⟩ := short_graph_native_domain_bounds K u v hKbits delta hd
  refine ⟨C,a,b,hCG,hCbits,?_,?_⟩
  · intro x
    change K (true::true::true::x)=H x
    exact hKcarry x
  · intro x hAB hX hGood hp
    change K (if crtBlockOldResidueGuard x then
      true::true::true::deltaR (pairWord (extendedCRTWord x) (extendedCRTBound x).bits,extendedCRTExtra x) else false::x)=_
    by_cases hold : crtBlockOldResidueGuard x
    · rw [if_pos hold,hKcarry]
      exact hR _ _ _ hGood ((crtPrimeBlockModuli_mem _ _ _).mpr ⟨hold.2.1,hold.2.2,hp,hold.1⟩)
    · rw [if_neg hold]
      apply hKval x
      refine ⟨hAB,hp,?_,hX,hGood⟩
      intro hm
      have hh := (crtPrimeBlockModuli_mem _ _ _).mp hm
      exact hold ⟨hh.2.2.2,hh.1,hh.2.1⟩

end APSCounting893.Main
end Component_62

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (H F : Word → ℕ) (Good : Word → ℕ → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaR : Word × ℕ → Word) (hdR : ComputableTidilyInPolyTime deltaR (encPair encBits encNat) encBits)
    (hR : ∀ B w p,Good w B → p ∈ crtPrimeBlockModuli (ofBits (unframe w)) B → H (deltaR (pairWord w B.bits,p))=F w%p) :
    ∃ (C : Word → ℕ) (a b : ℕ),AtCHLevel (j+124) (NaturalGraphLanguage C) ∧
      (∀ x,(C x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,C (true::x)=H x) ∧
      (∀ x,ofBits (unframe (extendedQueryWord x))≤extendedQueryBound x →
        F (extendedQueryWord x)<crtPrimeBlockProduct (ofBits (unframe (extendedQueryWord x))) (extendedQueryBound x) →
        Good (extendedQueryWord x) (extendedQueryBound x) → (extendedQueryExtra x).Prime →
        C (false::x)=F (extendedQueryWord x)%extendedQueryExtra x) := by
  exact uniform_prime_block_all_residues_proof H F Good j e f hG hshort hco deltaP hdP hPrime deltaR hdR hR
