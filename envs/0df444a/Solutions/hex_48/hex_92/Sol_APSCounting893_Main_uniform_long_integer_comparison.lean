-- Prove2me | solution 1 for APSCounting893.Main.uniform_long_integer_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:53:07.212011+00:00
-- url     : https://prove2.me/submissions/12424798-a388-4f7e-85fa-83b01c597296

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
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
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main

lemma binary_lt_iff_pivot (X Y H : ℕ) (hX : X.bits.length ≤ H) (hY : Y.bits.length ≤ H) :
    X<Y ↔ ∃ i<H,X.testBit i=false ∧ Y.testBit i=true ∧
      ∀ k<H,i<k → X.testBit k=Y.testBit k := by
  have habove (n k : ℕ) (hn : n.bits.length ≤ H) (hk : H ≤ k) : n.testBit k=false := by
    rw [Nat.testBit_eq_inth]
    exact List.getI_eq_default (l:=n.bits) (hn.trans hk)
  constructor
  · intro hlt
    have hne : X^^^Y≠0 := by
      intro he
      have heq : X=Y := Nat.eq_of_testBit_eq fun k => by
        have hh := congrArg (fun n => n.testBit k) he
        simp only [Nat.testBit_xor,Nat.zero_testBit] at hh
        cases hx : X.testBit k <;> cases hy : Y.testBit k <;> simp_all
      omega
    obtain ⟨i,hi,higher⟩ := Nat.exists_most_significant_bit hne
    have heq : ∀ k,i<k → X.testBit k=Y.testBit k := by
      intro k hk
      have hh := higher k hk
      simp only [Nat.testBit_xor] at hh
      cases hx : X.testBit k <;> cases hy : Y.testBit k <;> simp_all
    have hiH : i<H := by
      by_contra hn
      rw [Nat.testBit_xor,habove X i hX (by omega),habove Y i hY (by omega)] at hi
      cases hi
    have hdiff : X.testBit i≠Y.testBit i := by
      rw [Nat.testBit_xor] at hi
      intro he
      rw [he] at hi
      cases hb : Y.testBit i <;> simp [hb] at hi
    have hx : X.testBit i=false := by
      cases hx : X.testBit i
      · rfl
      · have hy : Y.testBit i=false := by cases hy : Y.testBit i <;> simp_all
        have hrev := Nat.lt_of_testBit i hy hx (fun k hk => (heq k hk).symm)
        omega
    have hy : Y.testBit i=true := by cases hy : Y.testBit i <;> simp_all
    exact ⟨i,hiH,hx,hy,fun k _ hk => heq k hk⟩
  · rintro ⟨i,hi,hxi,hyi,higher⟩
    apply Nat.lt_of_testBit i hxi hyi
    intro k hk
    by_cases hkH : k<H
    · exact higher k hkH hk
    · rw [habove X k hX (by omega),habove Y k hY (by omega)]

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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def longCompareRoot (z : Word) : Word := unframe (unframe (unframe (unframe z)))
def longComparePivot (z : Word) : ℕ := ofBits (dropFrame (unframe (unframe (unframe z))))
def longCompareAbove (z : Word) : ℕ := ofBits (dropFrame (unframe (unframe z)))
def longCompareShared (z : Word) : Bool := (dropFrame (unframe z)).headD false

def longCompareQuery (left right : Word → Word) (c d : ℕ) (z : Word) : Word :=
  let root := longCompareRoot z
  let i := longComparePivot z
  let k := longCompareAbove z
  let b := longCompareShared z
  let s := ofBits (dropFrame z)
  if root.headD false then [false,false]++root.tail
  else if i < 2^polyBound c d root.length then
    if s=0 then [false,true]++naturalBitQuery (left root.tail) i
    else if s=1 then [false,false]++naturalBitQuery (right root.tail) i
    else if i<k ∧ k < 2^polyBound c d root.length then
      if s=2 then [false,!b]++naturalBitQuery (left root.tail) k
      else [false,!b]++naturalBitQuery (right root.tail) k
    else [true,true]
  else [true,false]

lemma longCompareQuery_compute (F : Word → ℕ) (left right : Word → Word) (c d : ℕ)
    (x i k bw sel : Word) :
    taggedOracle (NaturalBitLanguage F) (longCompareQuery left right c d
      (pairWord (pairWord (pairWord (pairWord (false::x) i) k) bw) sel)) ↔
    ofBits i < 2^polyBound c d (false::x).length ∧
      (if ofBits sel=0 then (F (left x)).testBit (ofBits i)=false
       else if ofBits sel=1 then (F (right x)).testBit (ofBits i)=true
       else if ofBits i<ofBits k ∧ ofBits k < 2^polyBound c d (false::x).length then
         if ofBits sel=2 then (F (left x)).testBit (ofBits k)=bw.headD false
         else (F (right x)).testBit (ofBits k)=bw.headD false
       else True) := by
  simp only [longCompareQuery,longCompareRoot,longComparePivot,longCompareAbove,longCompareShared,
    unframe_pairWord,dropFrame_pairWord,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false]
  split_ifs <;> cases hb : bw.headD false <;>
    simp_all [List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]

end APSCounting893.Main
end Component_8

section Component_9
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
end Component_12

section Component_13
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
end Component_13

section Component_14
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
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] longCompareRoot longComparePivot longCompareAbove longCompareShared longCompareQuery

lemma native_longCompareRoot : ComputableTidilyInPolyTime longCompareRoot encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp (ComputableTidilyInPolyTime.unframe.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe))).of_enc_eq
      (fun _ => by unfold longCompareRoot;rfl)
lemma native_longComparePivot : ComputableTidilyInPolyTime longComparePivot encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp (ComputableTidilyInPolyTime.unframe.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe)))).of_enc_eq
      (fun _ => by unfold longComparePivot;rfl)
lemma native_longCompareAbove : ComputableTidilyInPolyTime longCompareAbove encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe))).of_enc_eq
      (fun _ => by unfold longCompareAbove;rfl)
lemma native_longCompareShared : ComputableTidilyInPolyTime longCompareShared encBits encBool :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp
    (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)).of_enc_eq
      (fun _ => by unfold longCompareShared;rfl)

lemma native_longCompareQuery (left right : Word → Word) (c d : ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    ComputableTidilyInPolyTime (longCompareQuery left right c d) encBits encBits := by
  have hr := native_longCompareRoot
  have ht := bitsTail.comp hr
  have hi := native_longComparePivot
  have hk := native_longCompareAbove
  have hb := native_longCompareShared
  have hs := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hbound := binary_two_pow.comp ((native_polyBound_unary c d).comp (length_bits.comp hr))
  have bitq (hx : Word → Word) (hh : ComputableTidilyInPolyTime hx encBits encBits)
      (index : Word → ℕ) (hindex : ComputableTidilyInPolyTime index encBits encNat) :
      ComputableTidilyInPolyTime (fun z => naturalBitQuery (hx z) (index z)) encBits encBits :=
    (bitsAppend ((bitsFrame encBits).comp hh) (native_graph_encodeNat.comp hindex)).of_enc_eq
      (fun _ => rfl)
  have hlI := bitq (left ∘ fun z => (longCompareRoot z).tail) (hL.comp ht) longComparePivot hi
  have hrI := bitq (right ∘ fun z => (longCompareRoot z).tail) (hR.comp ht) longComparePivot hi
  have hlK := bitq (left ∘ fun z => (longCompareRoot z).tail) (hL.comp ht) longCompareAbove hk
  have hrK := bitq (right ∘ fun z => (longCompareRoot z).tail) (hR.comp ht) longCompareAbove hk
  have hsign := bool_not.comp hb
  have tag (query : Word → Word) (hq : ComputableTidilyInPolyTime query encBits encBits) :=
    bitsCons (const false) (bitsCons hsign hq)
  have hhigh := ite_decide (decide_eq' hs (const 2)) (tag _ hlK) (tag _ hrK)
  have hhighGuard := decide_and (binary_lt' hi hk) (binary_lt' hk hbound)
  have hbody := ite_decide (decide_eq' hs (const 0)) (bitsAppend (const [false,true]) hlI)
    (ite_decide (decide_eq' hs (const 1)) (bitsAppend (const [false,false]) hrI)
      (ite_decide hhighGuard hhigh (const [true,true])))
  have hcompute := ite_decide (binary_lt' hi hbound) hbody (const [true,false])
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hr
  exact (hm.cond (bitsAppend (const [false,false]) ht) hcompute).of_enc_eq
    (fun z => by unfold longCompareQuery;rfl)

end APSCounting893.Main
end Component_15

section Component_16
namespace APSCounting893.Main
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


end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
attribute [local irreducible] longCompareQuery longCompareRoot longComparePivot longCompareAbove longCompareShared

def longCompareLanguage (F : Word → ℕ) (left right : Word → Word) (c d : ℕ) : Language := fun root =>
  ∃ iw : Word,iw.length=polyBound (c+1) (d+1) root.length ∧
    ∀ kw : Word,kw.length=polyBound (c+1) (d+1) (pairWord root iw).length →
      ∃ bw : Word,bw.length=1 ∧
        ∀ sel : Word,sel.length=2 →
          taggedOracle (NaturalBitLanguage F) (longCompareQuery left right c d
            (pairWord (pairWord (pairWord (pairWord root iw) kw) bw) sel))

lemma longCompareQuery_selectors (F : Word → ℕ) (left right : Word → Word) (c d : ℕ)
    (x i k bw : Word) :
    (∀ sel : Word,sel.length=2 → taggedOracle (NaturalBitLanguage F)
      (longCompareQuery left right c d (pairWord (pairWord (pairWord (pairWord (false::x) i) k) bw) sel))) ↔
    ofBits i < 2^polyBound c d (false::x).length ∧
      (F (left x)).testBit (ofBits i)=false ∧ (F (right x)).testBit (ofBits i)=true ∧
      (ofBits i<ofBits k ∧ ofBits k < 2^polyBound c d (false::x).length →
        (F (left x)).testBit (ofBits k)=bw.headD false ∧
          (F (right x)).testBit (ofBits k)=bw.headD false) := by
  rw [crt_forall_two_bits]
  simp only [longCompareQuery_compute]
  norm_num [ofBits]
  tauto

lemma longCompare_clock_bound (c d : ℕ) (root iw : Word) :
    polyBound c d root.length ≤ polyBound (c+1) (d+1) root.length ∧
    polyBound c d root.length ≤ polyBound (c+1) (d+1) (pairWord root iw).length := by
  have hlen := length_unframe_add_dropFrame_le (pairWord root iw)
  rw [unframe_pairWord] at hlen
  have hp : polyBound c d root.length ≤ polyBound (c+1) (d+1) root.length :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  exact ⟨hp,hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (d+1)))⟩

lemma longCompareLanguage_compute (F : Word → ℕ) (left right : Word → Word) (c d : ℕ)
    (hL : ∀ x,(F (left x)).bits.length ≤ 2^polyBound c d (false::x).length)
    (hR : ∀ x,(F (right x)).bits.length ≤ 2^polyBound c d (false::x).length) (x : Word) :
    longCompareLanguage F left right c d (false::x) ↔ F (left x)<F (right x) := by
  rw [binary_lt_iff_pivot _ _ _ (hL x) (hR x)]
  constructor
  · rintro ⟨iw,hlen,hall⟩
    let kw := List.replicate (polyBound (c+1) (d+1) (pairWord (false::x) iw).length) false
    obtain ⟨bw,hbw,hsel⟩ := hall kw (by simp [kw])
    have hmat := (longCompareQuery_selectors F left right c d x iw kw bw).mp hsel
    refine ⟨ofBits iw,hmat.1,hmat.2.1,hmat.2.2.1,?_⟩
    intro k hk hik
    have hkBound : k < 2^polyBound (c+1) (d+1) (pairWord (false::x) iw).length :=
      hk.trans_le (Nat.pow_le_pow_right (by decide) (longCompare_clock_bound c d (false::x) iw).2)
    let w := lowBits (polyBound (c+1) (d+1) (pairWord (false::x) iw).length) k
    have hw : ofBits w=k := by simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits hkBound
    obtain ⟨bw',hbw',hsel'⟩ := hall w (length_lowBits _ _)
    have hm := (longCompareQuery_selectors F left right c d x iw w bw').mp hsel'
    have he := hm.2.2.2 (by simpa only [hw] using (show ofBits iw<k ∧ k<2^polyBound c d (false::x).length from ⟨hik,hk⟩))
    simpa only [hw] using he.1.trans he.2.symm
  · rintro ⟨i,hi,hLi,hRi,higher⟩
    have hiBound : i < 2^polyBound (c+1) (d+1) (false::x).length :=
      hi.trans_le (Nat.pow_le_pow_right (by decide) (longCompare_clock_bound c d (false::x) []).1)
    let iw := lowBits (polyBound (c+1) (d+1) (false::x).length) i
    have hival : ofBits iw=i := by simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits hiBound
    refine ⟨iw,length_lowBits _ _,?_⟩
    intro kw hkw
    let bw : Word := [(F (left x)).testBit (ofBits kw)]
    refine ⟨bw,rfl,?_⟩
    apply (longCompareQuery_selectors F left right c d x iw kw bw).mpr
    refine ⟨by simpa only [hival] using hi,by simpa only [hival] using hLi,
      by simpa only [hival] using hRi,?_⟩
    intro hk
    refine ⟨rfl,?_⟩
    exact (higher _ hk.2 (by simpa only [hival] using hk.1)).symm

end APSCounting893.Main

namespace APSCounting893.Main
open Turing.MultiTapeTM
attribute [local irreducible] longCompareQuery longCompareRoot longComparePivot longCompareAbove longCompareShared

lemma longCompareQuery_carry (F : Word → ℕ) (left right : Word → Word) (c d : ℕ)
    (x i k bw sel : Word) :
    taggedOracle (NaturalBitLanguage F) (longCompareQuery left right c d
      (pairWord (pairWord (pairWord (pairWord (true::x) i) k) bw) sel)) ↔ NaturalBitLanguage F x := by
  simp only [longCompareQuery,longCompareRoot,unframe_pairWord,List.headD_cons,List.tail_cons,
    ite_true,List.cons_append,List.nil_append,taggedOracle]

lemma longCompareLanguage_carry (F : Word → ℕ) (left right : Word → Word) (c d : ℕ) (x : Word) :
    longCompareLanguage F left right c d (true::x) ↔ NaturalBitLanguage F x := by
  constructor
  · rintro ⟨iw,hi,hall⟩
    let kw := List.replicate (polyBound (c+1) (d+1) (pairWord (true::x) iw).length) false
    obtain ⟨bw,hbw,hsel⟩ := hall kw (by simp only [kw,List.length_replicate])
    exact (longCompareQuery_carry F left right c d x iw kw bw [false,false]).mp (hsel _ rfl)
  · intro hx
    let iw := List.replicate (polyBound (c+1) (d+1) (true::x).length) false
    refine ⟨iw,by simp only [iw,List.length_replicate],?_⟩
    intro kw hk
    refine ⟨[false],rfl,?_⟩
    intro sel hs
    exact (longCompareQuery_carry F left right c d x iw kw [false] sel).mpr hx

lemma AtCHLevel.long_comparison_language {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (left right : Word → Word) (c d : ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits) :
    AtCHLevel (j+6) (longCompareLanguage F left right c d) := by
  have h0 := hF.native_tagged_forall (longCompareQuery left right c d)
    (native_longCompareQuery left right c d hL hR).computableInPolyTime 2 0 (by decide)
  have h1 : AtCHLevel (j+4) (fun z => ∃ bw : Word,bw.length=polyBound 1 0 z.length ∧
      ∀ sel : Word,sel.length=polyBound 2 0 (pairWord z bw).length →
        taggedOracle (NaturalBitLanguage F) (longCompareQuery left right c d (pairWord (pairWord z bw) sel))) :=
    ⟨_,h0,(bounded_quantification_oracle_pp _ 1 0 (by decide)).1⟩
  have h2 : AtCHLevel (j+5) (fun z => ∀ kw : Word,kw.length=polyBound (c+1) (d+1) z.length →
      ∃ bw : Word,bw.length=polyBound 1 0 (pairWord z kw).length ∧
        ∀ sel : Word,sel.length=polyBound 2 0 (pairWord (pairWord z kw) bw).length →
          taggedOracle (NaturalBitLanguage F)
            (longCompareQuery left right c d (pairWord (pairWord (pairWord z kw) bw) sel))) :=
    ⟨_,h1,(bounded_quantification_oracle_pp _ (c+1) (d+1) (by positivity)).2⟩
  have h3 : AtCHLevel (j+6) (fun root => ∃ iw : Word,iw.length=polyBound (c+1) (d+1) root.length ∧
      ∀ kw : Word,kw.length=polyBound (c+1) (d+1) (pairWord root iw).length →
        ∃ bw : Word,bw.length=polyBound 1 0 (pairWord (pairWord root iw) kw).length ∧
          ∀ sel : Word,sel.length=polyBound 2 0 (pairWord (pairWord (pairWord root iw) kw) bw).length →
            taggedOracle (NaturalBitLanguage F)
              (longCompareQuery left right c d (pairWord (pairWord (pairWord (pairWord root iw) kw) bw) sel))) :=
    ⟨_,h2,(bounded_quantification_oracle_pp _ (c+1) (d+1) (by positivity)).1⟩
  unfold longCompareLanguage
  simpa only [polyBound,pow_zero,mul_one] using h3

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma uniform_long_comparison_proof (F : Word → ℕ) (j c d : ℕ)
    (hF : AtCHLevel j (NaturalBitLanguage F)) (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hleft : ∀ x,(F (left x)).bits.length ≤ 2^polyBound c d (false::x).length)
    (hright : ∀ x,(F (right x)).bits.length ≤ 2^polyBound c d (false::x).length) :
    ∃ A : Language,AtCHLevel (j+6) A ∧
      (∀ q,A (true::q) ↔ NaturalBitLanguage F q) ∧
      (∀ x,A (false::x) ↔ F (left x)<F (right x)) := by
  exact ⟨longCompareLanguage F left right c d,hF.long_comparison_language left right c d hL hR,
    longCompareLanguage_carry F left right c d,longCompareLanguage_compute F left right c d hleft hright⟩

end APSCounting893.Main
end Component_18

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (F : Word → ℕ) (j c d : ℕ)
    (hF : AtCHLevel j (NaturalBitLanguage F)) (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hleft : ∀ x,(F (left x)).bits.length ≤ 2^polyBound c d (false::x).length)
    (hright : ∀ x,(F (right x)).bits.length ≤ 2^polyBound c d (false::x).length) :
    ∃ A : Language,AtCHLevel (j+6) A ∧
      (∀ q,A (true::q) ↔ NaturalBitLanguage F q) ∧
      (∀ x,A (false::x) ↔ F (left x)<F (right x)) := by
  exact uniform_long_comparison_proof F j c d hF left right hL hR hleft hright
