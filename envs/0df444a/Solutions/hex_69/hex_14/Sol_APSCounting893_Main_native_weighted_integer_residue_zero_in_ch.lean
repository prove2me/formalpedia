-- Prove2me | solution 1 for APSCounting893.Main.native_weighted_integer_residue_zero_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:13:49.304118+00:00
-- url     : https://prove2.me/submissions/bce3f82c-efa4-4604-8332-498386920e0c

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_d1.hex_55.Thm_APSCounting893_Main_rational_integer_residue_zero_in_ch
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_48.hex_92.Thm_APSCounting893_Main_uniform_long_integer_comparison
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueFractionAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionAdd residueJetAdd residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionSub residueJetSub residueJetMul modAdd modMul modSub encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionMul residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionDiv : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionDiv q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionDiv residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def nativeInputFormulaDescriptor (source : Word → Word) (q : Word × List ℕ) : FormulaDescriptor :=
  if q.2.isEmpty then (1,(0,source q.1)) else (0,(0,[]))
lemma uniform_native_input_formula (source : Word → Word)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (fun x=>.input (source x)) := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp
  have hRoot:=(const (encMid:=encNat) 1).prod
    ((const (encMid:=encNat) 0).prod (hSource.comp hx))
  have hDesc:=hNil.cond hRoot (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))
  refine ⟨nativeInputFormulaDescriptor source,hDesc.computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>simp [nativeInputFormulaDescriptor,atPath,child,descriptor]
end APSCounting893.Main
end Component_5

section Component_6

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
end Component_6

section Component_7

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
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_12

section Component_13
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
end Component_13

section Component_14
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
end Component_14

section Component_15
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
end Component_15

section Component_16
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
end Component_16

section Component_17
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
end Component_17

section Component_18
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
end Component_18

section Component_19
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
end Component_19

section Component_20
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
end Component_20

section Component_21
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
end Component_21

section Component_22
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
end Component_22

section Component_23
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
end Component_23

section Component_24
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
end Component_24

section Component_25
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
end Component_25

section Component_26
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
end Component_26

section Component_27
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
end Component_27

section Component_28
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
end Component_28

section Component_29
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
end Component_29

section Component_30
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
end Component_30

section Component_31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma RationalPair.height_pos (p : RationalPair) (hp : 0<p.2) : 0<p.height := by
  exact lt_of_lt_of_le hp (le_max_right _ _)

lemma RationalPair.add_den_pos (p q : RationalPair) (hp : 0<p.2) (hq : 0<q.2) : 0<(p.add q).2 := Nat.mul_pos hp hq
lemma RationalPair.mul_den_pos (p q : RationalPair) (hp : 0<p.2) (hq : 0<q.2) : 0<(p.mul q).2 := Nat.mul_pos hp hq
lemma RationalPair.inv_den_pos (p : RationalPair) : 0<p.inv.2 := by
  unfold RationalPair.inv
  split_ifs with h
  · decide
  · exact Int.natAbs_pos.mpr h

lemma RationalPair.add_value (p q : RationalPair) (hp : 0<p.2) (hq : 0<q.2) :
    (p.add q).value=p.value+q.value := by
  simp only [value,add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have hp0 : (p.2 : ℚ)≠0 := by exact_mod_cast hp.ne'
  have hq0 : (q.2 : ℚ)≠0 := by exact_mod_cast hq.ne'
  field_simp
  <;> ring

lemma RationalPair.mul_value (p q : RationalPair) : (p.mul q).value=p.value*q.value := by
  simp only [value,mul,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

lemma RationalPair.neg_value (p : RationalPair) : p.neg.value= -p.value := by simp only [value,neg,Int.cast_neg,neg_div]

lemma RationalPair.inv_value (p : RationalPair) : p.inv.value=p.value⁻¹ := by
  by_cases hn : p.1=0
  · simp [inv,value,hn]
  · have ha : (p.1.natAbs : ℚ)≠0 := by exact_mod_cast (Int.natAbs_pos.mpr hn).ne'
    have hs : p.1.sign*(p.1.natAbs : ℤ)=p.1 := Int.sign_mul_natAbs p.1
    have hsq : (p.1.sign : ℚ)*(p.1.natAbs : ℚ)=(p.1 : ℚ) := by
      simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hs
    have hsign : (p.1.sign : ℚ)^2=1 := by
      rcases lt_trichotomy p.1 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · exact (hn h).elim
      · simp [Int.sign_eq_one_of_pos h]
    simp only [inv,hn,ite_false,value,Int.cast_mul,Int.cast_natCast,inv_div]
    rw [←hsq]
    have hsn : (p.1.sign : ℚ)≠0 := by intro h;rw [h,zero_pow (by decide)] at hsign;norm_num at hsign
    field_simp [ha,hsn]
    nlinarith [hsign]

lemma RationalPair.height_add (p q : RationalPair) : (p.add q).height ≤ 2*p.height*q.height := by
  have hp1:=le_max_left p.1.natAbs p.2
  have hp2:=le_max_right p.1.natAbs p.2
  have hq1:=le_max_left q.1.natAbs q.2
  have hq2:=le_max_right q.1.natAbs q.2
  have hn:=Int.natAbs_add_le (p.1*(q.2 : ℤ)) (q.1*(p.2 : ℤ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  apply max_le
  · change (p.1*(q.2 : ℤ)+q.1*(p.2 : ℤ)).natAbs ≤ _
    apply hn.trans
    change _ ≤ 2*max p.1.natAbs p.2*max q.1.natAbs q.2
    nlinarith [Nat.mul_le_mul hp1 hq2,Nat.mul_le_mul hq1 hp2]
  · change p.2*q.2 ≤ _
    change _ ≤ 2*max p.1.natAbs p.2*max q.1.natAbs q.2
    nlinarith [Nat.mul_le_mul hp2 hq2]

lemma RationalPair.height_mul (p q : RationalPair) : (p.mul q).height ≤ p.height*q.height := by
  change max (p.1*q.1).natAbs (p.2*q.2) ≤ _
  rw [Int.natAbs_mul]
  exact max_le (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
    (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

lemma RationalPair.height_neg (p : RationalPair) : p.neg.height=p.height := by simp [height,neg]

lemma RationalPair.height_inv (p : RationalPair) (hp : 0<p.2) : p.inv.height ≤ p.height := by
  unfold inv
  split_ifs with hn
  · change max 0 1 ≤ max _ p.2
    simp only [max_eq_right (Nat.zero_le 1)]
    exact le_trans hp (le_max_right _ _)
  · change max (p.1.sign*(p.2 : ℤ)).natAbs p.1.natAbs ≤ _
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have hs : p.1.sign.natAbs≤1 := by
      rcases lt_trichotomy p.1 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · exact (hn h).elim
      · simp [Int.sign_eq_one_of_pos h]
    apply max_le
    · calc
        p.1.sign.natAbs*p.2 ≤ 1*p.2 := Nat.mul_le_mul_right p.2 hs
        _ = p.2 := one_mul _
        _ ≤ p.height := le_max_right _ _
    · exact le_max_left _ _

end APSCounting893.Main
end Component_31

section Component_32

end Component_32

section Component_33

end Component_33

section Component_34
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
end Component_34

section Component_35
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_scalar_product_with_retained_oracle
    (F : Word → ℕ) (N : Word → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+4443) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 3 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (formulaNodeCode x [])=(N x : ℚ)*rationalNodeValue F (source x) := by
  let f : Word → ConstantFreeRationalFormula Word:=fun x=>
    .sum (N x) (fun _=>.input (source x))
  have hUniform : UniformRationalFormulaFamily f :=
    uniform_rational_formula_sum N (fun p : Word × ℕ=>p.1)
      (fun x=>.input (source x)) hN (fst encBits encNat)
      (uniform_native_input_formula source hSource)
  have hDepth : ∀ x,(f x).depth ≤ 1:=by intro x;simp [f,ConstantFreeRationalFormula.depth]
  let mag : Word × Word → Word:=fun p=>rationalNodeMagnitude p.2
  let sign : Word × Word → Word:=fun p=>rationalNodeSign p.2
  let den : Word × Word → Word:=fun p=>rationalNodeDenominator p.2
  have hm:=native_rationalNodeMagnitude.comp (snd encBits encBits)
  have hs:=native_rationalNodeSign.comp (snd encBits encBits)
  have hd:=native_rationalNodeDenominator.comp (snd encBits encBits)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F f mag sign den 1 j c d
      hBits hHeight (fun x i=>hPositive i) hm hs hd hUniform hDepth
  refine ⟨G,C,D,?_,hGHeight,hGPos,hCarry,?_⟩
  · have hLevel : j+4+4439*1=j+4443:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have h:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at h
    rw [h]
    simp only [f,ConstantFreeRationalFormula.eval,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rfl
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_weighted_sum_with_retained_oracle
    (F:Word → ℕ) (N W:Word → ℕ) (source:Word → Word) (child:Word × ℕ → Word)
    (j c d:ℕ) (hBits:AtCHLevel j (NaturalBitLanguage F))
    (hHeight:∀x,(F x).bits.length≤2^polyBound c d x.length)
    (hPositive:RationalNodeDenominatorsPositive F)
    (hN:ComputableTidilyInPolyTime N encBits encNat)
    (hW:ComputableTidilyInPolyTime W encBits encNat)
    (hSource:ComputableTidilyInPolyTime source encBits encBits)
    (hChild:ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃ (G:Word → ℕ) (C D:ℕ),
      AtCHLevel (j+8886) (NaturalBitLanguage G) ∧
      (∀z,(G z).bits.length≤2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ∀x,rationalNodeValue G (formulaNodeCode x [])=
        ∑i:Fin (N x),(W (child (x,i.val)):ℚ)*rationalNodeValue F (source (child (x,i.val))) := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPositive,hCarry,hTerm⟩:=
    native_scalar_product_with_retained_oracle F W source j c d hBits hHeight hPositive hW hSource
  let root:Word → Word:=fun u=>formulaNodeCode u []
  have hRoot:ComputableTidilyInPolyTime root encBits encBits :=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  let f:Word → ConstantFreeRationalFormula Word:=fun x=>
    .sum (N x) (fun i=>.input (child (x,i.val)))
  have hUniform:UniformRationalFormulaFamily f :=
    uniform_rational_formula_sum N child (fun u=>.input u) hN hChild
      (uniform_native_input_formula (fun u=>u) (id' (encIn:=encBits)))
  have hDepth:∀x,(f x).depth≤1 := by
    intro x
    change Finset.univ.sup (fun i:Fin (N x)=>(.input (child (x,i.val)):ConstantFreeRationalFormula Word).depth)+1≤1
    exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>le_rfl)) 1
  let mag:Word × Word → Word:=fun p=>rationalNodeMagnitude (root p.2)
  let sign:Word × Word → Word:=fun p=>rationalNodeSign (root p.2)
  let den:Word × Word → Word:=fun p=>rationalNodeDenominator (root p.2)
  have hm:=native_rationalNodeMagnitude.comp (hRoot.comp (snd encBits encBits))
  have hs:=native_rationalNodeSign.comp (hRoot.comp (snd encBits encBits))
  have hd:=native_rationalNodeDenominator.comp (hRoot.comp (snd encBits encBits))
  obtain ⟨G,C,D,hG,hGHeight,hGPositive,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle J f mag sign den 1 (j+4443) cj dj
      hJ hJHeight (fun x i=>hJPositive (root i)) hm hs hd hUniform hDepth
  refine ⟨G,C,D,?_,hGHeight,hGPositive,?_⟩
  · convert hG using 1 <;> omega
  · intro x
    have hOut:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hOut
    rw [hOut]
    change (∑i:Fin (N x),rationalNodeValue J (formulaNodeCode (child (x,i.val)) []))=_
    exact Finset.sum_congr rfl (fun i hi=>hTerm (child (x,i.val)))
end APSCounting893.Main
end Component_36

section Component_37

end Component_37

section Component_38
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
end Component_38

section Component_39
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputPartCode (t : ℕ) : Word := if t=0 then [false,false] else if t=1 then [false,true] else [true]
def rationalOutputPart (z : Word) : ℕ :=
  let t := dropFrame z
  if t.headD false then 2 else if t.tail.headD false then 1 else 0
def rationalOutputRest (z : Word) : Word :=
  let t := dropFrame z
  if t.headD false then t.tail else t.tail.tail
def rationalOutputIndex (z : Word) : ℕ := ((decodeNat (rationalOutputRest z)).getD (0,[])).1

def rationalOutputCode (x : Word) (t q : ℕ) : Word := frame x++rationalOutputPartCode t++encodeNat q
def rationalOutputValid (z : Word) : Bool :=
  decide (z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z))

lemma rationalOutputPartCode_part (p : CoefficientPart) :
    rationalOutputPartCode (match p with | .sign=>0 | .numerator=>1 | .denominator=>2)=p.encode := by
  cases p <;> rfl
lemma rationalOutputPart_le (z : Word) : rationalOutputPart z≤2 := by
  unfold rationalOutputPart
  dsimp only
  split_ifs <;> omega
lemma rationalOutput_parse_code (x : Word) (p : CoefficientPart) (q : ℕ) :
    unframe (rationalOutputBitQuery x p q)=x ∧
    rationalOutputPart (rationalOutputBitQuery x p q)=
      (match p with | .sign=>0 | .numerator=>1 | .denominator=>2) ∧
    rationalOutputIndex (rationalOutputBitQuery x p q)=q ∧
    rationalOutputValid (rationalOutputBitQuery x p q)=true := by
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa using decodeNat_code q []
  cases p <;> simp [rationalOutputBitQuery,rationalOutputPart,rationalOutputIndex,rationalOutputRest,
    rationalOutputValid,rationalOutputCode,rationalOutputPartCode,CoefficientPart.encode,List.append_assoc,
    unframe_frame_append,dropFrame_frame_append,hd]

lemma native_rationalOutputPartCode : ComputableTidilyInPolyTime rationalOutputPartCode encNat encBits :=
  ite_decide (decide_eq' (id' (encIn:=encNat)) (const 0)) (const [false,false])
    (ite_decide (decide_eq' (id' (encIn:=encNat)) (const 1)) (const [false,true]) (const [true]))
lemma native_rationalOutputPart : ComputableTidilyInPolyTime rationalOutputPart encBits encNat := by
  have ht := ComputableTidilyInPolyTime.dropFrame
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (const 2) ((hHead.comp (bitsTail.comp ht)).cond (const 1) (const 0))
lemma native_rationalOutputRest : ComputableTidilyInPolyTime rationalOutputRest encBits encBits := by
  have ht := ComputableTidilyInPolyTime.dropFrame
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (bitsTail.comp ht) (bitsTail.comp (bitsTail.comp ht))
lemma native_rationalOutputIndex : ComputableTidilyInPolyTime rationalOutputIndex encBits encNat := by
  have hq := native_decodeNat.comp native_rationalOutputRest
  have hget := optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>p.1)
    hq (const 0) (snd encBits (encPair encNat encBits)).fst'
  exact hget.of_enc_eq (fun z => by
    unfold rationalOutputIndex
    dsimp only [Function.comp_apply]
    cases decodeNat (rationalOutputRest z) <;> rfl)
lemma native_rationalOutputCode :
    ComputableTidilyInPolyTime (fun p : Word × (ℕ × ℕ)=>rationalOutputCode p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encNat encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  exact bitsAppend (bitsAppend ((bitsFrame encBits).comp hi.fst')
    (native_rationalOutputPartCode.comp hi.snd'.fst')) (native_graph_encodeNat.comp hi.snd'.snd')
lemma native_rationalOutputValid : ComputableTidilyInPolyTime rationalOutputValid encBits encBool :=
  decide_eq' (id' (encIn:=encBits)) (native_rationalOutputCode.comp
    (ComputableTidilyInPolyTime.unframe.prod (native_rationalOutputPart.prod native_rationalOutputIndex)))

lemma rationalOutputBitQuery_injective (x : Word) (p : CoefficientPart) (q : ℕ)
    (x' : Word) (p' : CoefficientPart) (q' : ℕ)
    (h : rationalOutputBitQuery x p q=rationalOutputBitQuery x' p' q') : x=x' ∧ p=p' ∧ q=q' := by
  have hx := congrArg unframe h
  simp only [rationalOutputBitQuery,List.append_assoc,unframe_frame_append] at hx
  subst x'
  have ht := congrArg dropFrame h
  simp only [rationalOutputBitQuery,List.append_assoc,dropFrame_frame_append] at ht
  obtain ⟨hp,hq⟩ := coefficientPart_append_injective p p' (encodeNat q) (encodeNat q') ht
  exact ⟨rfl,hp,(encodeNat_append_injective q q' [] [] (by simpa using hq)).1⟩
lemma rationalOutputBitLanguage_query_iff (v : Word → RationalPair) (x : Word) (p : CoefficientPart) (q : ℕ) :
    RationalOutputBitLanguage v (rationalOutputBitQuery x p q) ↔ representationBit (v x) p q=true := by
  constructor
  · rintro ⟨x',p',q',he,hb⟩
    obtain ⟨hx,hp,hq⟩ := rationalOutputBitQuery_injective x p q x' p' q' he
    subst x';subst p';subst q'
    exact hb
  · exact fun h => ⟨x,p,q,rfl,h⟩
end APSCounting893.Main
end Component_39

section Component_40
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
end Component_40

section Component_41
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
end Component_41

section Component_42
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def rationalOutputNaturalNodes (rho : Word → RationalPair) (z : Word) : ℕ:=
  let p:=rho (rationalNodePayload z)
  if z.headD false then 0 else
    if z.tail.headD false then
      if z.tail.tail.headD false then p.2 else if p.1<0 then 1 else 0
    else p.1.natAbs

def rationalOutputNaturalNodeQuery (q : Word × ℕ) : Word:=
  if q.1.headD false then [true,false] else
    if q.1.tail.headD false then
      if q.1.tail.tail.headD false then
        [false,false]++rationalOutputCode (rationalNodePayload q.1) 2 q.2
      else if q.2=0 then [false,false]++rationalOutputCode (rationalNodePayload q.1) 0 0
        else [true,false]
    else [false,false]++rationalOutputCode (rationalNodePayload q.1) 1 q.2

lemma native_rationalOutputNaturalNodeQuery : ComputableTidilyInPolyTime rationalOutputNaturalNodeQuery
    (encPair encBits encNat) encBits := by
  have hq:=id' (encIn:=encPair encBits encNat)
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  have hPayload:=native_rationalNodePayload.comp hq.fst'
  have hNum:=bitsAppend (const [false,false]) (native_rationalOutputCode.comp
    (hPayload.prod ((const 1).prod hq.snd')))
  have hDen:=bitsAppend (const [false,false]) (native_rationalOutputCode.comp
    (hPayload.prod ((const 2).prod hq.snd')))
  have hSign:=bitsAppend (const [false,false]) (native_rationalOutputCode.comp
    (hPayload.prod ((const 0).prod (const 0))))
  exact ((hHead.comp hq.fst').cond (const [true,false])
    ((hHead.comp (bitsTail.comp hq.fst')).cond
      ((hHead.comp (bitsTail.comp (bitsTail.comp hq.fst'))).cond hDen
        (ite_decide (decide_eq' hq.snd' (const 0)) hSign (const [true,false]))) hNum)).of_enc_eq (fun _=>rfl)

lemma rationalOutputNaturalNodeQuery_correct (rho : Word → RationalPair) (z : Word) (k : ℕ) :
    taggedOracle (RationalOutputBitLanguage rho) (rationalOutputNaturalNodeQuery (z,k)) ↔
      (rationalOutputNaturalNodes rho z).testBit k=true := by
  unfold rationalOutputNaturalNodeQuery rationalOutputNaturalNodes
  dsimp only
  cases h1 : z.headD false <;> cases h2 : z.tail.headD false <;>
    cases h3 : z.tail.tail.headD false <;>
    simp only [h1,h2,h3,Bool.false_eq_true,ite_true,ite_false,taggedOracle,
      List.cons_append,List.nil_append,Nat.zero_testBit]
  all_goals first
    | exact rationalOutputBitLanguage_query_iff rho (rationalNodePayload z) .numerator k
    | exact rationalOutputBitLanguage_query_iff rho (rationalNodePayload z) .denominator k
    | skip
  have hSign : RationalOutputBitLanguage rho (rationalOutputCode (rationalNodePayload z) 0 0) ↔
      (rho (rationalNodePayload z)).1<0 := by
    change RationalOutputBitLanguage rho (rationalOutputBitQuery (rationalNodePayload z) .sign 0) ↔ _
    simpa only [representationBit,decide_eq_true_eq] using
      rationalOutputBitLanguage_query_iff rho (rationalNodePayload z) .sign 0
  by_cases hk : k=0
  all_goals by_cases hp : (rho (rationalNodePayload z)).1<0
  all_goals simp [hk,hp,hSign,Nat.testBit_one_eq_true_iff_self_eq_zero]

lemma AtCHLevel.rational_output_natural_nodes {rho : Word → RationalPair} {j : ℕ}
    (h : AtCHLevel j (RationalOutputBitLanguage rho)) :
    AtCHLevel (j+2) (NaturalBitLanguage (rationalOutputNaturalNodes rho)) :=
  h.general_native_bit_transform rationalOutputNaturalNodeQuery native_rationalOutputNaturalNodeQuery
    (rationalOutputNaturalNodeQuery_correct rho)

lemma rationalOutputNaturalNodes_positive (rho : Word → RationalPair)
    (h : ∀ x,0 < (rho x).2) : RationalNodeDenominatorsPositive (rationalOutputNaturalNodes rho) := by
  intro u
  simpa only [rationalOutputNaturalNodes,rationalNodeDenominator,rationalNodePayload,
    List.cons_append,List.nil_append,List.headD_cons,List.tail_cons,Bool.false_eq_true,
    ite_false,ite_true] using h u

lemma rationalOutputNaturalNodes_value (rho : Word → RationalPair) (u : Word) :
    rationalNodeValue (rationalOutputNaturalNodes rho) u=(rho u).value := by
  simp only [rationalNodeValue,rationalOutputNaturalNodes,rationalNodeMagnitude,rationalNodeSign,
    rationalNodeDenominator,rationalNodePayload,List.cons_append,List.nil_append,List.headD_cons,
    List.tail_cons,Bool.false_eq_true,ite_false,ite_true]
  change (if (if (rho u).1<0 then 1 else 0 : ℕ).testBit 0 then
    -((rho u).1.natAbs : ℚ) else ((rho u).1.natAbs : ℚ))/((rho u).2 : ℚ)=(rho u).value
  have hh:=int_signed_natAbs_rat (rho u).1
  by_cases hs : (rho u).1<0
  · simpa only [RationalPair.value,if_pos hs,show (1 : ℕ).testBit 0=true from rfl,ite_true] using
      congrArg (fun z : ℚ=>z/((rho u).2 : ℚ)) hh
  · simpa only [RationalPair.value,if_neg hs,Nat.zero_testBit,Bool.false_eq_true,ite_false] using
      congrArg (fun z : ℚ=>z/((rho u).2 : ℚ)) hh

lemma rationalOutputNaturalNodes_height (rho : Word → RationalPair) (c d : ℕ)
    (h : ∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound c d x.length ∧
      (rho x).2.bits.length ≤ 2^polyBound c d x.length) :
    ∀ z,(rationalOutputNaturalNodes rho z).bits.length ≤ 2^polyBound c d z.length := by
  intro z
  have hlen:=rationalNodePayload_length z
  have hclock:=Nat.pow_le_pow_right (by decide : 1 ≤ 2)
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))
  have hn:=(h (rationalNodePayload z)).1.trans hclock
  have hd:=(h (rationalNodePayload z)).2.trans hclock
  unfold rationalOutputNaturalNodes
  dsimp only
  split_ifs <;> first
    | exact hn
    | exact hd
    | exact Nat.zero_le _
    | simpa using Nat.one_le_pow (polyBound c d z.length) 2 (by decide)
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def rationalNodeRepresentation (F : Word → ℕ) (u : Word) : RationalPair :=
  (if (F (rationalNodeSign u)).testBit 0 then -(F (rationalNodeMagnitude u) : ℤ)
    else (F (rationalNodeMagnitude u) : ℤ),F (rationalNodeDenominator u))
lemma rationalNodeRepresentation_value (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).value=rationalNodeValue F u := by
  unfold rationalNodeRepresentation RationalPair.value rationalNodeValue
  split_ifs <;> simp
lemma rationalNodeRepresentation_numAbs (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).1.natAbs=F (rationalNodeMagnitude u) := by
  unfold rationalNodeRepresentation
  split_ifs <;> simp
lemma rationalNodeRepresentation_negative (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).1<0 ↔
      (F (rationalNodeSign u)).testBit 0=true ∧ 0<F (rationalNodeMagnitude u) := by
  unfold rationalNodeRepresentation
  cases h : (F (rationalNodeSign u)).testBit 0 <;> simp [h]
lemma rationalNodeRepresentation_den (F : Word → ℕ) (u : Word) :
    (rationalNodeRepresentation F u).2=F (rationalNodeDenominator u) := rfl
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputGuardQuery (z : Word) : Word :=
  if rationalOutputValid z then
    if rationalOutputPart z=0 then [false,true,false]++unframe z else [true,true]
  else [true,false]
def rationalOutputValueQuery (z : Word) : Word :=
  let u := unframe z
  if rationalOutputPart z=0 then [false,false,true]++naturalBitQuery (true::rationalNodeSign u) 0
  else if rationalOutputPart z=1 then
    [false,false,true]++naturalBitQuery (true::rationalNodeMagnitude u) (rationalOutputIndex z)
  else [false,false,true]++naturalBitQuery (true::rationalNodeDenominator u) (rationalOutputIndex z)

lemma native_rationalOutputGuardQuery :
    ComputableTidilyInPolyTime rationalOutputGuardQuery encBits encBits :=
  native_rationalOutputValid.cond
    (ite_decide (decide_eq' native_rationalOutputPart (const 0))
      (bitsAppend (const [false,true,false]) ComputableTidilyInPolyTime.unframe) (const [true,true]))
    (const [true,false])
lemma native_rationalOutputValueQuery :
    ComputableTidilyInPolyTime rationalOutputValueQuery encBits encBits := by
  have hu := ComputableTidilyInPolyTime.unframe
  have hquery (slot : Word → Word) (hs : ComputableTidilyInPolyTime slot encBits encBits)
      (idx : Word → ℕ) (hk : ComputableTidilyInPolyTime idx encBits encNat) :
      ComputableTidilyInPolyTime (fun z => [false,false,true]++naturalBitQuery (true::slot (unframe z)) (idx z)) encBits encBits :=
    bitsAppend (const [false,false,true]) (bitsAppend
      ((bitsFrame encBits).comp (bitsCons (const true) (hs.comp hu))) (native_graph_encodeNat.comp hk))
  exact ite_decide (decide_eq' native_rationalOutputPart (const 0))
    (hquery rationalNodeSign native_rationalNodeSign (fun _=>0) (const 0))
    (ite_decide (decide_eq' native_rationalOutputPart (const 1))
      (hquery rationalNodeMagnitude native_rationalNodeMagnitude rationalOutputIndex native_rationalOutputIndex)
      (hquery rationalNodeDenominator native_rationalNodeDenominator rationalOutputIndex native_rationalOutputIndex))

lemma rationalOutputQueries_code (F : Word → ℕ) (A : Language)
    (hBits : ∀ q,A (true::q) ↔ NaturalBitLanguage (carriedBinaryConstants F) q)
    (hZero : ∀ u,A (false::u) ↔ F (rationalNodeMagnitude u)=0)
    (x : Word) (p : CoefficientPart) (q : ℕ) :
    taggedOracle A (rationalOutputGuardQuery (rationalOutputBitQuery x p q)) ∧
      taggedOracle A (rationalOutputValueQuery (rationalOutputBitQuery x p q)) ↔
      representationBit (rationalNodeRepresentation F x) p q=true := by
  obtain ⟨hx,ht,hq,hValid⟩ := rationalOutput_parse_code x p q
  cases p <;> simp [rationalOutputGuardQuery,rationalOutputValueQuery,hx,ht,hq,hValid,
    ite_true,ite_false,List.cons_append,List.nil_append,taggedOracle,hBits,naturalBitQuery_correct,
    carriedBinaryConstants,List.headD_cons,List.tail_cons,Bool.false_eq_true,representationBit,
    rationalNodeRepresentation_numAbs,rationalNodeRepresentation_den,decide_eq_true_eq,true_and]
  rw [hZero,rationalNodeRepresentation_negative]
  dsimp only at *
  rw [Nat.pos_iff_ne_zero]
  simpa [and_comm]

lemma rationalOutputQueries_correct (F : Word → ℕ) (A : Language)
    (hBits : ∀ q,A (true::q) ↔ NaturalBitLanguage (carriedBinaryConstants F) q)
    (hZero : ∀ u,A (false::u) ↔ F (rationalNodeMagnitude u)=0) (z : Word) :
    taggedOracle A (rationalOutputGuardQuery z) ∧ taggedOracle A (rationalOutputValueQuery z) ↔
      RationalOutputBitLanguage (rationalNodeRepresentation F) z := by
  by_cases hv : rationalOutputValid z=true
  · have he : z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z) := of_decide_eq_true hv
    have ht := rationalOutputPart_le z
    obtain h0|h1|h2 : rationalOutputPart z=0 ∨ rationalOutputPart z=1 ∨ rationalOutputPart z=2 := by omega
    all_goals
      have hh : ∃ p : CoefficientPart,z=rationalOutputBitQuery (unframe z) p (rationalOutputIndex z) := by
        first
        | exact ⟨.sign,by simpa [rationalOutputCode,h0,rationalOutputPartCode,ite_true,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.numerator,by simpa [rationalOutputCode,h1,rationalOutputPartCode,ite_true,ite_false,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.denominator,by simpa [rationalOutputCode,h2,rationalOutputPartCode,ite_true,ite_false,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
      obtain ⟨p,hp⟩ := hh
      rw [hp,rationalOutputBitLanguage_query_iff]
      exact rationalOutputQueries_code F A hBits hZero _ p _
  · have hFalse : ¬RationalOutputBitLanguage (rationalNodeRepresentation F) z := by
      rintro ⟨x,p,q,he,hb⟩
      exact hv (he ▸ (rationalOutput_parse_code x p q).2.2.2)
    simp only [rationalOutputGuardQuery,hv,ite_false,taggedOracle,Bool.false_eq_true,false_and,hFalse]
end APSCounting893.Main
end Component_44

section Component_45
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
end Component_45

section Component_46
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
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def indexedNaturalProduct (F : Word → ℕ) (a b : ℕ) (x : Word) : ℕ :=
  ∏ i : Fin (2^polyBound a b x.length),F (frame x++lowBits (polyBound a b x.length) i.val)

def implicitProductHeight (a b c d : ℕ) (x : Word) : ℕ :=
  2^(polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length)+1

lemma native_implicitProductHeight (a b c d : ℕ) :
    ComputableTidilyInPolyTime (implicitProductHeight a b c d) encBits encNat := by
  have hr := (native_polyBound_unary a b).comp length_bits
  have hs := (native_polyBound_unary (c*(a+4)^d) ((b+1)*d)).comp length_bits
  have hu := unary_add.comp (hr.prod hs)
  exact (binary_add' (binary_two_pow.comp hu) (const 1)).of_enc_eq
    (fun x => by unfold implicitProductHeight;rfl)

lemma indexedNaturalProduct_height (F : Word → ℕ) (a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∀ x,indexedNaturalProduct F a b x<2^implicitProductHeight a b c d x := by
  intro x
  let r := polyBound a b x.length
  let s := polyBound (c*(a+4)^d) ((b+1)*d) x.length
  have hterm : ∀ i : Fin (2^r),F (frame x++lowBits r i.val) ≤ 2^(2^s) := by
    intro i
    have hlen : (frame x++lowBits r i.val).length+1 ≤ (a+4)*(x.length+1)^(b+1) := by
      have hpow : x.length+1 ≤ (x.length+1)^(b+1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ x.length+1) (by omega : 1 ≤ b+1)
      have hr : r ≤ a*(x.length+1)^(b+1) :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
      simp only [List.length_append,length_frame,length_lowBits]
      nlinarith
    have hclock : polyBound c d (frame x++lowBits r i.val).length  ≤  s := by
      have hh := Nat.pow_le_pow_left hlen d
      rw [mul_pow,←pow_mul] at hh
      dsimp only [polyBound,s]
      nlinarith
    apply (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hF (frame x++lowBits r i.val))).le.trans
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hclock)
  have hprod : indexedNaturalProduct F a b x ≤ 2^(2^(r+s)) := by
    have hh := Finset.prod_le_prod' (s:=Finset.univ) (fun i hi => hterm i)
    change (∏ i : Fin (2^r),F (frame x++lowBits r i.val)) ≤ _
    calc
      _  ≤  ∏ _ : Fin (2^r),2^(2^s) := hh
      _ = 2^(2^s*2^r) := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]
      _ = _ := by rw [←pow_add,Nat.add_comm s r]
  apply hprod.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  change 2^(r+s)<2^(r+s)+1
  omega


lemma indexedNaturalProduct_exponential_bits (F : Word → ℕ) (a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∀ x,(indexedNaturalProduct F a b x).bits.length ≤ 
      2^polyBound (a+c*(a+4)^d+1) (max b ((b+1)*d)) x.length := by
  intro x
  have hvalue := indexedNaturalProduct_height F a b c d hF x
  have hsize : (indexedNaturalProduct F a b x).bits.length ≤ implicitProductHeight a b c d x :=
    by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hvalue
  apply hsize.trans
  let U := (x.length+1)^(max b ((b+1)*d))
  have hU : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  have hr : polyBound a b x.length ≤ a*U :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hs : polyBound (c*(a+4)^d) ((b+1)*d) x.length ≤ c*(a+4)^d*U :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hclock : polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length+1 ≤ 
      polyBound (a+c*(a+4)^d+1) (max b ((b+1)*d)) x.length := by
    change _ ≤ (a+c*(a+4)^d+1)*U
    nlinarith
  unfold implicitProductHeight
  apply (show 2^(polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length)+1 ≤ 
      2^(polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length+1) by
    rw [pow_succ]
    have hp := Nat.one_le_pow (polyBound a b x.length+polyBound (c*(a+4)^d) ((b+1)*d) x.length) 2 (by decide)
    omega).trans
  exact Nat.pow_le_pow_right (by decide) hclock

end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def carriedProductSource (a b : ℕ) (z : Word) : Word :=
  let ctx := unframe z
  let i := ofBits (dropFrame z)
  if ctx.headD false then ctx.tail
  else frame ctx.tail++lowBits (polyBound a b ctx.tail.length) i
def carriedProductActive (a b : ℕ) (z : Word) : Bool :=
  let ctx := unframe z
  let i := ofBits (dropFrame z)
  if ctx.headD false then decide (i=0)
  else decide (i<2^polyBound a b ctx.tail.length)
def carriedProductTerm (F : Word → ℕ) (a b : ℕ) (z : Word) : ℕ :=
  if carriedProductActive a b z then F (carriedProductSource a b z) else 1

lemma native_carriedProductSource (a b : ℕ) :
    ComputableTidilyInPolyTime (carriedProductSource a b) encBits encBits := by
  have hc := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hc
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hr := (native_polyBound_unary a b).comp (length_bits.comp ht)
  have hbody := bitsAppend ((bitsFrame encBits).comp ht) (bitsLow hr hi)
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hc
  exact (hm.cond ht hbody).of_enc_eq (fun z => by unfold carriedProductSource;rfl)
lemma native_carriedProductActive (a b : ℕ) :
    ComputableTidilyInPolyTime (carriedProductActive a b) encBits encBool := by
  have hc := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hc
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hr := (native_polyBound_unary a b).comp (length_bits.comp ht)
  have hbound := binary_two_pow.comp hr
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hc
  exact (hm.cond (decide_eq' hi (const 0)) (binary_lt' hi hbound)).of_enc_eq
    (fun z => by unfold carriedProductActive;rfl)

def carriedProductBitQuery (a b : ℕ) (q : Word × ℕ) : Word :=
  if carriedProductActive a b q.1 then
    [false,false]++naturalBitQuery (carriedProductSource a b q.1) q.2
  else [true,(1 : ℕ).testBit q.2]

lemma native_carriedProductBitQuery (a b : ℕ) :
    ComputableTidilyInPolyTime (carriedProductBitQuery a b) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hsource := (native_carriedProductSource a b).comp hi.fst'
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hsource) (native_graph_encodeNat.comp hi.snd'))
  have hunit := bitsCons (const true) (bitsCons (native_binary_bit_read.comp ((const 1).prod hi.snd')) (const []))
  exact (((native_carriedProductActive a b).comp hi.fst').cond hquery hunit).of_enc_eq (fun q => rfl)

lemma carriedProductBitQuery_correct (F : Word → ℕ) (a b : ℕ) (x : Word) (k : ℕ) :
    taggedOracle (NaturalBitLanguage F) (carriedProductBitQuery a b (x,k)) ↔
      (carriedProductTerm F a b x).testBit k=true := by
  unfold carriedProductBitQuery carriedProductTerm
  split_ifs <;> simp only [List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]

lemma AtCHLevel.carried_product_term_bits {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (a b : ℕ) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedProductTerm F a b)) :=
  hF.native_bit_oracle_transform (carriedProductBitQuery a b) (native_carriedProductBitQuery a b)
    (carriedProductBitQuery_correct F a b)

lemma carriedProductTerm_carry (F : Word → ℕ) (a b : ℕ) (x i : Word) :
    carriedProductTerm F a b (frame (true::x)++i)=if ofBits i=0 then F x else 1 := by
  simp only [carriedProductTerm,carriedProductActive,carriedProductSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,ite_true,decide_eq_true_eq]

lemma carriedProductTerm_compute (F : Word → ℕ) (a b : ℕ) (x i : Word) :
    carriedProductTerm F a b (frame (false::x)++i)=
      if ofBits i<2^polyBound a b x.length then F (frame x++lowBits (polyBound a b x.length) (ofBits i)) else 1 := by
  simp only [carriedProductTerm,carriedProductActive,carriedProductSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,decide_eq_true_eq]

end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma carriedProductTerm_exponential_height (F : Word → ℕ) (a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length≤2^polyBound c d x.length) :
    ∃ e f,∀ x,(carriedProductTerm F a b x).bits.length≤2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := (native_carriedProductSource a b).polyBounded_length.exists_le
  have hs : ∀ x,(carriedProductSource a b x).length≤polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hsource : (carriedProductSource a b x).length+1≤(u+1)*(x.length+1)^v := by
    have hh := hs x
    have hp : 1≤(x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (carriedProductSource a b x).length≤
      polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hsource d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  unfold carriedProductTerm
  split_ifs
  · exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
  · change 1≤2^polyBound (c*(u+1)^d) (v*d) x.length
    exact Nat.one_le_pow _ _ (by decide)

end APSCounting893.Main
end Component_49

section Component_50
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
end Component_50

section Component_51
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
end Component_51

section Component_52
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
end Component_52

section Component_53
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
end Component_53

section Component_54
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma native_short_parameter_output_bounds {β : Type} {encB : β ↪ Word}
    (G : Word → ℕ) (c d : ℕ) (hG : ∀ x,(G x).bits.length≤polyBound c d x.length)
    (phi : Word × ℕ → β)
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat) encB) :
    ∃ a b,∀ x,(encB (phi (x,G x))).length≤polyBound a b x.length := by
  obtain ⟨u,v,hlen⟩ := hphi.polyBounded_length.exists_le
  have hh : ∀ x,(encB (phi x)).length≤polyBound u v ((encPair encBits encNat x).length) := by
    simpa only [polyBound] using hlen
  refine ⟨u*(c+2)^v,(d+1)*v,?_⟩
  intro x
  let Z := (x.length+1)^(d+1)
  have hZ : x.length+1≤Z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤x.length+1) (by omega : 1≤d+1)
  have hpow : (x.length+1)^d≤Z := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
  have hGx : (G x).bits.length≤c*Z := (hG x).trans (Nat.mul_le_mul_left c hpow)
  have hin : (encPair encBits encNat (x,G x)).length+1≤(c+2)*Z := by
    simp only [length_encPair,encBits_apply,encNat_apply]
    nlinarith
  apply (hh (x,G x)).trans
  have hpowin := Nat.pow_le_pow_left hin v
  simp only [mul_pow,←pow_mul] at hpowin
  simp only [polyBound]
  dsimp only [Z] at hpowin
  rw [←pow_mul] at hpowin
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left u hpowin

end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def implicitGateSource (child : Word × ℕ → Word) (z : Word) : Word :=
  let ctx := unframe z
  if ctx.headD false then ctx.tail else child (ctx.tail,ofBits (dropFrame z))
def implicitGateActive (N : Word → ℕ) (z : Word) : Bool :=
  let ctx := unframe z
  let i := ofBits (dropFrame z)
  if ctx.headD false then decide (i=0) else decide (i<N ctx.tail)
def implicitGateTerm (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (z : Word) : ℕ :=
  if implicitGateActive N z then F (implicitGateSource child z) else if one then 1 else 0

lemma native_implicitGateSource (child : Word × ℕ → Word)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (implicitGateSource child) encBits encBits := by
  have hctx := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hctx
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hctx
  exact (hm.cond ht (hc.comp (ht.prod hi))).of_enc_eq (fun z => by unfold implicitGateSource;rfl)
lemma native_implicitGateActive (N : Word → ℕ) (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ComputableTidilyInPolyTime (implicitGateActive N) encBits encBool := by
  have hctx := ComputableTidilyInPolyTime.unframe
  have ht := bitsTail.comp hctx
  have hi := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp hctx
  exact (hm.cond (decide_eq' hi (const 0)) (binary_lt' hi (hN.comp ht))).of_enc_eq
    (fun z => by unfold implicitGateActive;rfl)

def implicitGateBitQuery (N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (q : Word × ℕ) : Word :=
  if implicitGateActive N q.1 then
    [false,false]++naturalBitQuery (implicitGateSource child q.1) q.2
  else [true,(if one then (1 : ℕ) else 0).testBit q.2]

lemma native_implicitGateBitQuery (N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (implicitGateBitQuery N child one) (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hsource := (native_implicitGateSource child hc).comp hi.fst'
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hsource) (native_graph_encodeNat.comp hi.snd'))
  have hunit := bitsCons (const true)
    (bitsCons (native_binary_bit_read.comp ((const (if one then (1 : ℕ) else 0)).prod hi.snd')) (const []))
  exact (((native_implicitGateActive N hN).comp hi.fst').cond hquery hunit).of_enc_eq (fun q => rfl)

lemma implicitGateBitQuery_correct (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (x : Word) (k : ℕ) :
    taggedOracle (NaturalBitLanguage F) (implicitGateBitQuery N child one (x,k)) ↔
      (implicitGateTerm F N child one x).testBit k=true := by
  unfold implicitGateBitQuery implicitGateTerm
  split_ifs <;> simp only [List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]

lemma AtCHLevel.implicit_gate_term_bits {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (implicitGateTerm F N child one)) :=
  hF.native_bit_oracle_transform (implicitGateBitQuery N child one) (native_implicitGateBitQuery N child one hN hc)
    (implicitGateBitQuery_correct F N child one)

lemma implicitGateTerm_carry (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (x i : Word) :
    implicitGateTerm F N child one (frame (true::x)++i)=if ofBits i=0 then F x else if one then 1 else 0 := by
  simp only [implicitGateTerm,implicitGateActive,implicitGateSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,ite_true,decide_eq_true_eq]
lemma implicitGateTerm_compute (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (x i : Word) :
    implicitGateTerm F N child one (frame (false::x)++i)=
      if ofBits i<N x then F (child (x,ofBits i)) else if one then 1 else 0 := by
  simp only [implicitGateTerm,implicitGateActive,implicitGateSource,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,decide_eq_true_eq]

lemma native_fanin_exponential_clock (N : Word → ℕ) (hN : ComputableTidilyInPolyTime N encBits encNat) :
    ∃ a b,∀ x,N x≤2^polyBound a b x.length := by
  obtain ⟨a,b,hlen⟩ := hN.polyBounded_length.exists_le
  refine ⟨a,b,?_⟩
  intro x
  exact (Nat.size_le.mp (by simpa only [encBits_apply,encNat_apply,polyBound,Nat.size_eq_bits_len] using hlen x)).le

end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma implicitGateTerm_exponential_height (F N : Word → ℕ) (child : Word × ℕ → Word) (one : Bool) (c d : ℕ)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits)
    (hF : ∀ x,(F x).bits.length≤2^polyBound c d x.length) :
    ∃ e f,∀ x,(implicitGateTerm F N child one x).bits.length≤2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := (native_implicitGateSource child hc).polyBounded_length.exists_le
  have hs : ∀ x,(implicitGateSource child x).length≤polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hsource : (implicitGateSource child x).length+1≤(u+1)*(x.length+1)^v := by
    have hh := hs x
    have hp : 1≤(x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (implicitGateSource child x).length≤polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hsource d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  unfold implicitGateTerm
  split_ifs
  · exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
  · change 1≤2^polyBound (c*(u+1)^d) (v*d) x.length
    exact Nat.one_le_pow _ _ (by decide)
  · change 0≤2^polyBound (c*(u+1)^d) (v*d) x.length
    exact Nat.zero_le _

end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_precomposition_exponential_height (F : Word → ℕ) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(F (source x)).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := hs.polyBounded_length.exists_le
  have hlen' : ∀ x,(source x).length≤polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hslen : (source x).length+1≤(u+1)*(x.length+1)^v := by
    have hh := hlen' x
    have hp : 1≤(x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (source x).length≤polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hslen d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
end APSCounting893.Main
end Component_57

section Component_58
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma AtCHLevel.rational_node_representation {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (c d : ℕ)
    (hHeight : ∀ z,(F z).bits.length≤2^polyBound c d z.length) :
    AtCHLevel (j+13) (RationalOutputBitLanguage (rationalNodeRepresentation F)) := by
  let Z := carriedBinaryConstants F
  have hZ : AtCHLevel (j+2) (NaturalBitLanguage Z) := hF.carried_binary_constants
  have hZcarry (x : Word) : Z (true::x)=F x := rfl
  obtain ⟨a,b,hMagHeight⟩ := native_precomposition_exponential_height F rationalNodeMagnitude c d
    native_rationalNodeMagnitude hHeight
  have hleft : ∀ x,(Z (true::rationalNodeMagnitude x)).bits.length≤2^polyBound a b (false::x).length := by
    intro x
    rw [hZcarry]
    exact (hMagHeight x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_left (by simp) b)))
  have hright : ∀ x,(Z [false,true]).bits.length≤2^polyBound a b (false::x).length := by
    intro x
    rw [show Z [false,true]=1 by rfl]
    simpa using (Nat.one_le_pow (polyBound a b (false::x).length) 2 (by decide))
  obtain ⟨A,hA,hAbits,hAcmp⟩ := uniform_long_integer_comparison Z (j+2) a b hZ
    (fun x => true::rationalNodeMagnitude x) (fun _ => [false,true])
    (bitsCons (const true) native_rationalNodeMagnitude) (const [false,true]) hleft hright
  have hZero (x : Word) : A (false::x) ↔ F (rationalNodeMagnitude x)=0 := by
    rw [hAcmp]
    change F (rationalNodeMagnitude x)<1 ↔ F (rationalNodeMagnitude x)=0
    omega
  have hh := hA.tagged.native_mux_preimages rationalOutputGuardQuery rationalOutputValueQuery
    (fun _=>[true,false]) native_rationalOutputGuardQuery native_rationalOutputValueQuery (const [true,false])
  have he : (fun z => (taggedOracle A (rationalOutputGuardQuery z) ∧
      taggedOracle A (rationalOutputValueQuery z)) ∨
      (¬taggedOracle A (rationalOutputGuardQuery z) ∧ taggedOracle A [true,false]))=
      RationalOutputBitLanguage (rationalNodeRepresentation F) := by
    funext z
    apply propext
    simpa only [taggedOracle,Bool.false_eq_true,and_false,or_false] using
      rationalOutputQueries_correct F A hAbits hZero z
  rw [he] at hh
  simpa only [Nat.add_assoc] using hh
end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def rationalOutputMap (u : Word → Word) (z : Word) : Word :=
  if rationalOutputValid z then
    rationalOutputCode (u (unframe z)) (rationalOutputPart z) (rationalOutputIndex z) else []
lemma native_rationalOutputMap (u : Word → Word) (hu : ComputableTidilyInPolyTime u encBits encBits) :
    ComputableTidilyInPolyTime (rationalOutputMap u) encBits encBits :=
  native_rationalOutputValid.cond (native_rationalOutputCode.comp
    ((hu.comp ComputableTidilyInPolyTime.unframe).prod (native_rationalOutputPart.prod native_rationalOutputIndex))) (const [])
lemma rationalOutputMap_code (u : Word → Word) (x : Word) (p : CoefficientPart) (q : ℕ) :
    rationalOutputMap u (rationalOutputBitQuery x p q)=rationalOutputBitQuery (u x) p q := by
  obtain ⟨hx,hp,hq,hv⟩ := rationalOutput_parse_code x p q
  simp only [rationalOutputMap,hv,ite_true,hx,hp,hq,rationalOutputCode]
  cases p <;> rfl
lemma rationalOutput_empty (v : Word → RationalPair) : ¬RationalOutputBitLanguage v [] := by
  rintro ⟨x,p,q,he,hb⟩
  have hlen := congrArg List.length he
  cases p <;> simp [rationalOutputBitQuery,CoefficientPart.encode,List.length_append] at hlen
lemma rationalOutputMap_correct (u : Word → Word) (v : Word → RationalPair) (z : Word) :
    RationalOutputBitLanguage v (rationalOutputMap u z) ↔ RationalOutputBitLanguage (v ∘ u) z := by
  by_cases hv : rationalOutputValid z=true
  · have he : z=rationalOutputCode (unframe z) (rationalOutputPart z) (rationalOutputIndex z) := of_decide_eq_true hv
    have ht := rationalOutputPart_le z
    obtain h0|h1|h2 : rationalOutputPart z=0 ∨ rationalOutputPart z=1 ∨ rationalOutputPart z=2 := by omega
    all_goals
      have hh : ∃ p : CoefficientPart,z=rationalOutputBitQuery (unframe z) p (rationalOutputIndex z) := by
        first
        | exact ⟨.sign,by simpa [rationalOutputCode,h0,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.numerator,by simpa [rationalOutputCode,h1,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
        | exact ⟨.denominator,by simpa [rationalOutputCode,h2,rationalOutputPartCode,rationalOutputBitQuery,CoefficientPart.encode] using he⟩
      obtain ⟨p,hp⟩ := hh
      rw [hp,rationalOutputMap_code,rationalOutputBitLanguage_query_iff,rationalOutputBitLanguage_query_iff]
      rfl
  · have hFalse : ¬RationalOutputBitLanguage (v ∘ u) z := by
      rintro ⟨x,p,q,he,hb⟩
      exact hv (he ▸ (rationalOutput_parse_code x p q).2.2.2)
    simp only [rationalOutputMap,Bool.eq_false_iff.mpr hv,Bool.false_eq_true,ite_false,hFalse,iff_false]
    exact rationalOutput_empty v
lemma AtCHLevel.rational_output_preimage {v : Word → RationalPair} {j : ℕ}
    (hV : AtCHLevel j (RationalOutputBitLanguage v)) (u : Word → Word)
    (hu : ComputableTidilyInPolyTime u encBits encBits) :
    AtCHLevel (j+2) (RationalOutputBitLanguage (v ∘ u)) := by
  have hh := hV.native_tagged_preimage (fun z => [false,false]++rationalOutputMap u z)
    (bitsAppend (const [false,false]) (native_rationalOutputMap u hu)).computableInPolyTime
  convert hh using 1
  funext z
  simpa only [List.cons_append,List.nil_append,taggedOracle] using
    propext (rationalOutputMap_correct u v z).symm
end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma rational_node_scalar_access (G : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalBitLanguage G))
    (hHeight : ∀ z,(G z).bits.length≤2^polyBound c d z.length)
    (hPositive : RationalNodeDenominatorsPositive G)
    (node : Word → Word) (hNode : ComputableTidilyInPolyTime node encBits encBits) :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+15) (RationalOutputBitLanguage rho) ∧
      (∀ x,0<(rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length≤2^polyBound C E x.length ∧
        (rho x).2.bits.length≤2^polyBound C E x.length) ∧
      ∀ x,(rho x).value=rationalNodeValue G (node x) := by
  let rho : Word → RationalPair := rationalNodeRepresentation G ∘ node
  have hbits := (hG.rational_node_representation c d hHeight).rational_output_preimage node hNode
  obtain ⟨Cm,Em,hMheight⟩ := native_precomposition_exponential_height G (rationalNodeMagnitude ∘ node)
    c d (native_rationalNodeMagnitude.comp hNode) hHeight
  obtain ⟨Cd,Ed,hDheight⟩ := native_precomposition_exponential_height G (rationalNodeDenominator ∘ node)
    c d (native_rationalNodeDenominator.comp hNode) hHeight
  refine ⟨rho,Cm+Cd,max Em Ed,?_,?_,?_,?_⟩
  · convert hbits using 1 <;> omega
  · intro x
    exact hPositive (node x)
  · intro x
    constructor
    · change (rationalNodeRepresentation G (node x)).1.natAbs.bits.length≤_
      rw [rationalNodeRepresentation_numAbs]
      exact (hMheight x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    · change (G (rationalNodeDenominator (node x))).bits.length≤_
      exact (hDheight x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))
  · intro x
    exact rationalNodeRepresentation_value G (node x)
end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_weighted_integer_residue_zero_in_ch_proof
    (rho:Word → RationalPair) (j c d:ℕ)
    (hBits:AtCHLevel j (RationalOutputBitLanguage rho))
    (hHeight:∀x,(rho x).1.natAbs.bits.length≤2^polyBound c d x.length ∧
      (rho x).2.bits.length≤2^polyBound c d x.length)
    (hPositive:∀x,0 < (rho x).2)
    (N W:Word → ℕ) (source:Word → Word) (child:Word × ℕ → Word)
    (hN:ComputableTidilyInPolyTime N encBits encNat)
    (hW:ComputableTidilyInPolyTime W encBits encNat)
    (hSource:ComputableTidilyInPolyTime source encBits encBits)
    (hChild:ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃L:Language,InCountingHierarchy L ∧
      ∀(x:Word) (p:ℕ) (a:ℤ),2≤p →
        (∑i:Fin (N x),(W (child (x,i.val)):ℚ)*(rho (source (child (x,i.val)))).value)=(a:ℚ) →
        (L (pairWord x p.bits) ↔ (a:ZMod p)=0) := by
  let F:=rationalOutputNaturalNodes rho
  obtain ⟨G,C,D,hG,hGHeight,hGPositive,hValue⟩:=
    native_weighted_sum_with_retained_oracle F N W source child (j+2) c d
      hBits.rational_output_natural_nodes (rationalOutputNaturalNodes_height rho c d hHeight)
      (rationalOutputNaturalNodes_positive rho hPositive) hN hW hSource hChild
  let root:Word → Word:=fun x=>formulaNodeCode x []
  have hRoot:ComputableTidilyInPolyTime root encBits encBits :=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  obtain ⟨theta,ct,dt,hTheta,hThetaPositive,hThetaHeight,hThetaValue⟩:=
    rational_node_scalar_access G ((j+2)+8886) C D hG hGHeight hGPositive root hRoot
  obtain ⟨L,hL,hZero⟩:=rational_integer_residue_zero_in_ch theta (((j+2)+8886)+15) ct dt
    hTheta hThetaHeight hThetaPositive
  refine ⟨L,hL,?_⟩
  intro x p a hp hInteger
  apply hZero x p a hp
  rw [hThetaValue,hValue]
  simpa only [F,rationalOutputNaturalNodes_value] using hInteger
end APSCounting893.Main
end Component_61

open APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
set_option maxHeartbeats 100000
theorem solution
    (rho:Word → RationalPair) (j c d:ℕ)
    (hBits:AtCHLevel j (RationalOutputBitLanguage rho))
    (hHeight:∀x,(rho x).1.natAbs.bits.length≤2^polyBound c d x.length ∧
      (rho x).2.bits.length≤2^polyBound c d x.length)
    (hPositive:∀x,0 < (rho x).2)
    (N W:Word → ℕ) (source:Word → Word) (child:Word × ℕ → Word)
    (hN:ComputableTidilyInPolyTime N encBits encNat)
    (hW:ComputableTidilyInPolyTime W encBits encNat)
    (hSource:ComputableTidilyInPolyTime source encBits encBits)
    (hChild:ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃L:Language,InCountingHierarchy L ∧
      ∀(x:Word) (p:ℕ) (a:ℤ),2≤p →
        (∑i:Fin (N x),(W (child (x,i.val)):ℚ)*(rho (source (child (x,i.val)))).value)=(a:ℚ) →
        (L (pairWord x p.bits) ↔ (a:ZMod p)=0) := by
  exact native_weighted_integer_residue_zero_in_ch_proof rho j c d hBits hHeight hPositive N W source child hN hW hSource hChild

