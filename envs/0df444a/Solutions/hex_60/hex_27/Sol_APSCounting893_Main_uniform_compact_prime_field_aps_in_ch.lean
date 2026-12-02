-- Prove2me | solution 1 for APSCounting893.Main.uniform_compact_prime_field_aps_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:18:55.540384+00:00
-- url     : https://prove2.me/submissions/62c4af86-3991-470a-a386-424cc85e2174

import Definitions.hex_de.hex_d2.Def_APSCounting893_Main_CircuitInputOutputs
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_84.hex_99.Def_APSCounting893_Main_DivisionRemovalCircuitBuilder
import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
import Definitions.hex_4c.hex_55.Def_APSCounting893_Main_GenericFiberCoordinate
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_50.hex_99.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic
import Mathlib
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Fin
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic
import Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
import Theorems.hex_84.hex_8b.Thm_APSCounting893_Main_deterministic_full_source_output_projection
import Theorems.hex_ad.hex_fa.Thm_APSCounting893_Main_finite_type_field_base_change_dimension
import Theorems.hex_09.hex_c9.Thm_APSCounting893_Main_full_dimension_aps_augmentation
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
import Theorems.hex_14.hex_f2.Thm_APSCounting893_Main_uniform_circuit_composition_encoding
import Theorems.hex_d8.hex_97.Thm_APSCounting893_Main_uniform_parametric_prime_circuit_aps_in_ch
import Theorems.hex_98.hex_79.Thm_APSCounting893_Main_uniform_sparse_circuit_encoding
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

inductive ProgramAction (Q : Type) (a k : ℕ) where
  | step (next : Q) (write : Fin k → TapeSymbol a) (move : Fin k → Move)
  | query (yes no : Q)
  | halt (answer : Bool)

structure FiniteProgram (Q : Type) (a k : ℕ) where
  inputTape : Fin k
  randomTape : Fin k
  queryTape : Fin k
  outputTape : Fin k
  distinctTapes : Function.Injective
    (fun i : Fin 4 => ![inputTape, randomTape, queryTape, outputTape] i)
  initial : Q
  transition : Q → (Fin k → TapeSymbol a) → ProgramAction Q a k

structure ProgramConfig (Q : Type) (a k : ℕ) where
  state : Q
  tapes : Fin k → Tape a
  answer : Option Bool

noncomputable def FiniteProgram.compile {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) : OracleMachine where
  states := Fintype.card Q
  alphabet := a
  tapes := k
  inputTape := P.inputTape
  randomTape := P.randomTape
  queryTape := P.queryTape
  outputTape := P.outputTape
  distinctTapes := P.distinctTapes
  initial := Fintype.equivFin Q P.initial
  transition := fun q s => match P.transition ((Fintype.equivFin Q).symm q) s with
    | .step next write move => .step (Fintype.equivFin Q next) write move
    | .query yes no => .query (Fintype.equivFin Q yes) (Fintype.equivFin Q no)
    | .halt b => .halt b

noncomputable def FiniteProgram.compileConfig {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (cfg : ProgramConfig Q a k) : MachineConfig P.compile where
  state := Fintype.equivFin Q cfg.state
  tapes := cfg.tapes
  answer := cfg.answer

noncomputable def FiniteProgram.step {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (cfg : ProgramConfig Q a k) : ProgramConfig Q a k := by
  classical
  exact if cfg.answer.isSome then cfg else
    match P.transition cfg.state (fun j => (cfg.tapes j).read (cfg.tapes j).head) with
    | .halt b => { cfg with answer := some b }
    | .query yes no =>
        { cfg with state := if A (cfg.tapes P.queryTape).word then yes else no }
    | .step next write move =>
        { cfg with state := next, tapes := fun j => (cfg.tapes j).step (write j) (move j) }

def FiniteProgram.initialConfig {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (x w : Word) : ProgramConfig Q a k :=
  { state := P.initial
    tapes := fun j => if j = P.inputTape then Tape.input x
      else if j = P.randomTape then Tape.input w else ⟨[], 0⟩
    answer := none }

noncomputable def FiniteProgram.run {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (x w : Word) (time : ℕ) : ProgramConfig Q a k :=
  (P.step A)^[time] (P.initialConfig x w)

lemma FiniteProgram.compile_step {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (cfg : ProgramConfig Q a k) :
    machineStep P.compile A (P.compileConfig cfg) = P.compileConfig (P.step A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : P.transition q (fun j => (tapes j).read (tapes j).head) with
      | step next write move => simp [machineStep, compile, compileConfig, step, h]
      | query yes no =>
          by_cases hA : A (tapes P.queryTape).word <;>
            simp [machineStep, compile, compileConfig, step, h, hA]
      | halt b => simp [machineStep, compile, compileConfig, step, h]

lemma FiniteProgram.compile_initial {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (x w : Word) :
    APSCounting893.Main.initialConfig P.compile x w = P.compileConfig (P.initialConfig x w) := rfl

lemma FiniteProgram.run_succ {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (x w : Word) (time : ℕ) :
    P.run A x w (time + 1) = P.step A (P.run A x w time) :=
  Function.iterate_succ_apply' _ _ _

lemma FiniteProgram.compile_run {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (x w : Word) (time : ℕ) :
    machineRun P.compile A x w time = P.compileConfig (P.run A x w time) := by
  induction time with
  | zero => exact P.compile_initial x w
  | succ t ih => rw [machineRun_succ, P.run_succ, ih, P.compile_step]

lemma FiniteProgram.step_step {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (next : Q)
    (write : Fin k → TapeSymbol a) (move : Fin k → Move) (ha : cfg.answer = none)
    (ht : P.transition cfg.state (fun j => (cfg.tapes j).read (cfg.tapes j).head) =
      .step next write move) :
    P.step A cfg = { cfg with state := next, tapes := fun j => (cfg.tapes j).step (write j) (move j) } := by
  simp [step, ha, ht]

lemma FiniteProgram.step_halt {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (b : Bool) (ha : cfg.answer = none)
    (ht : P.transition cfg.state (fun j => (cfg.tapes j).read (cfg.tapes j).head) = .halt b) :
    P.step A cfg = { cfg with answer := some b } := by
  simp [step, ha, ht]

noncomputable def FiniteProgram.exec {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (t : ℕ) : ProgramConfig Q a k := (P.step A)^[t] cfg

lemma FiniteProgram.exec_succ {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (t : ℕ) :
    P.exec A cfg (t + 1) = P.step A (P.exec A cfg t) := Function.iterate_succ_apply' _ _ _

lemma FiniteProgram.exec_add {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (t s : ℕ) :
    P.exec A cfg (t + s) = P.exec A (P.exec A cfg t) s := by
  unfold exec
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma FiniteProgram.exec_one {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) : P.exec A cfg 1 = P.step A cfg := rfl

lemma FiniteProgram.exec_eq_of_step_eq {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg cfg' : ProgramConfig Q a k) (t : ℕ) (ht : 0 < t)
    (h : P.step A cfg = P.step A cfg') : P.exec A cfg t = P.exec A cfg' t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  unfold exec
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h]

end APSCounting893.Main
end Component_1

section Component_2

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
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

inductive OutputOracleControl (Q : Type) where
  | running (q : Q)
  | answer (b : Bool)
  deriving DecidableEq,Fintype

def ProgramQueryUnused {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) : Prop :=
  ∀ q read,match P.transition q read with
    | .step _ write move => write P.queryTape=read P.queryTape ∧ move P.queryTape=.stay
    | .query _ _ => False
    | .halt _ => True

def blankQueryRead {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (read : Fin k → TapeSymbol a) (j : Fin k) : TapeSymbol a :=
  if j=P.queryTape then .blank else read j

noncomputable def outputOracleProgram {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) :
    FiniteProgram (OutputOracleControl Q) a k where
  inputTape:=P.inputTape
  randomTape:=P.randomTape
  queryTape:=P.queryTape
  outputTape:=P.outputTape
  distinctTapes:=P.distinctTapes
  initial:=.running P.initial
  transition:=fun q read => match q with
    | .answer b => .halt b
    | .running q => match P.transition q (blankQueryRead P read) with
      | .halt _ => .query (.answer true) (.answer false)
      | .query yes no => .query (.running yes) (.running no)
      | .step next write move =>
        .step (.running next)
          (fun j => if j=P.queryTape then write P.outputTape else write j)
          (fun j => if j=P.queryTape then move P.outputTape else move j)

structure OutputOracleRelated {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (s : ProgramConfig (OutputOracleControl Q) a k) (t : ProgramConfig Q a k) : Prop where
  state : s.state=.running t.state
  sourceAnswer : t.answer=none
  targetAnswer : s.answer=none
  otherTape : ∀ j,j≠P.queryTape → s.tapes j=t.tapes j
  sourceQuery : ∀ z,(t.tapes P.queryTape).read z=.blank
  mirror : s.tapes P.queryTape=s.tapes P.outputTape

lemma outputOracle_distinct {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) :
    P.queryTape≠P.outputTape ∧ P.queryTape≠P.inputTape ∧ P.queryTape≠P.randomTape ∧
      P.outputTape≠P.inputTape ∧ P.outputTape≠P.randomTape := by
  have h := P.distinctTapes
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro heq
  · have := h (a₁:=2) (a₂:=3) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=2) (a₂:=0) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=2) (a₂:=1) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=3) (a₂:=0) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=3) (a₂:=1) heq
    have hv := congrArg Fin.val this
    norm_num at hv

lemma OutputOracleRelated.read {Q : Type} {a k : ℕ} {P : FiniteProgram Q a k}
    {s : ProgramConfig (OutputOracleControl Q) a k} {t : ProgramConfig Q a k}
    (h : OutputOracleRelated P s t) :
    blankQueryRead P (fun j => (s.tapes j).read (s.tapes j).head)=
      (fun j => (t.tapes j).read (t.tapes j).head) := by
  funext j
  by_cases hj : j=P.queryTape
  · subst j
    simp [blankQueryRead,h.sourceQuery]
  · simp [blankQueryRead,hj,h.otherTape j hj]

lemma outputOracle_initial_related {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (x : Word) :
    OutputOracleRelated P ((outputOracleProgram P).initialConfig x []) (P.initialConfig x []) := by
  rcases outputOracle_distinct P with ⟨hqo,hqi,hqr,hoi,hor⟩
  refine ⟨rfl,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · intro z
    simp [FiniteProgram.initialConfig,hqi,hqr,Tape.read]
  · simp [FiniteProgram.initialConfig,outputOracleProgram,hqi,hqr,hoi,hor]

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma outputOracle_step_related {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (hu : ProgramQueryUnused P) (A : Language)
    (s : ProgramConfig (OutputOracleControl Q) a k) (t : ProgramConfig Q a k)
    (h : OutputOracleRelated P s t) (hnext : (P.step (fun _ => False) t).answer=none) :
    OutputOracleRelated P ((outputOracleProgram P).step A s) (P.step (fun _ => False) t) := by
  let read := fun j => (t.tapes j).read (t.tapes j).head
  cases ht : P.transition t.state read with
  | halt b =>
    rw [P.step_halt _ _ b h.sourceAnswer ht] at hnext
    contradiction
  | query yes no =>
    have hb := hu t.state read
    rw [ht] at hb
    exact hb.elim
  | step next write move =>
    have hb := hu t.state read
    rw [ht] at hb
    have hwblank : write P.queryTape=.blank := hb.1.trans (h.sourceQuery _)
    let sw := fun j => if j=P.queryTape then write P.outputTape else write j
    let sm := fun j => if j=P.queryTape then move P.outputTape else move j
    have htr : (outputOracleProgram P).transition s.state
        (fun j => (s.tapes j).read (s.tapes j).head)=.step (.running next) sw sm := by
      simp only [outputOracleProgram,h.state]
      rw [h.read,ht]
    rw [(outputOracleProgram P).step_step A s (.running next) sw sm h.targetAnswer htr,
      P.step_step (fun _ => False) t next write move h.sourceAnswer ht]
    refine ⟨rfl,h.sourceAnswer,h.targetAnswer,?_,?_,?_⟩
    · intro j hj
      simp only [sw,sm,if_neg hj,h.otherTape j hj]
    · intro z
      by_cases hz : z=(t.tapes P.queryTape).head
      · subst z
        rw [tape_step_read_self,hwblank]
      · rw [tape_step_read_ne _ _ _ _ hz,h.sourceQuery]
    · have hoq := (outputOracle_distinct P).1.symm
      change (s.tapes P.queryTape).step (sw P.queryTape) (sm P.queryTape)=
        (s.tapes P.outputTape).step (sw P.outputTape) (sm P.outputTape)
      simp only [sw,sm,if_pos rfl,if_neg hoq,h.mirror]

lemma outputOracle_run_related {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (hu : ProgramQueryUnused P) (A : Language) (x : Word) (T : ℕ)
    (hT : ∀ t ≤ T,(P.run (fun _ => False) x [] t).answer=none) :
    OutputOracleRelated P ((outputOracleProgram P).run A x [] T) (P.run (fun _ => False) x [] T) := by
  induction T with
  | zero => exact outputOracle_initial_related P x
  | succ T ih =>
    rw [FiniteProgram.run_succ,FiniteProgram.run_succ]
    apply outputOracle_step_related P hu A _ _
      (ih (fun t ht => hT t (by omega)))
    simpa only [FiniteProgram.run_succ] using hT (T+1) le_rfl

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma finiteProgram_run_halted {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (x w : Word) (t s : ℕ) (h : (P.run A x w t).answer.isSome) :
    P.run A x w (t+s)=P.run A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.add_succ,FiniteProgram.run_succ,ih]
    simp only [FiniteProgram.step,h,ite_true]

lemma outputOracle_halt_answer {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (s : ProgramConfig (OutputOracleControl Q) a k) (t : ProgramConfig Q a k)
    (h : OutputOracleRelated P s t) (b : Bool)
    (ht : P.transition t.state (fun j => (t.tapes j).read (t.tapes j).head)=.halt b) :
    (((outputOracleProgram P).step A)^[2] s).answer=
      some (@decide (A (t.tapes P.outputTape).word) (Classical.propDecidable _)) := by
  classical
  have hquery : (s.tapes P.queryTape).word=(t.tapes P.outputTape).word := by
    rw [h.mirror,h.otherTape _ (outputOracle_distinct P).1.symm]
  have htr : (outputOracleProgram P).transition s.state
      (fun j => (s.tapes j).read (s.tapes j).head)=.query (.answer true) (.answer false) := by
    simp only [outputOracleProgram,h.state]
    rw [h.read,ht]
  change ((outputOracleProgram P).step A ((outputOracleProgram P).step A s)).answer=_
  simp only [FiniteProgram.step,h.targetAnswer,Option.isSome_none,Bool.false_eq_true,ite_false,htr]
  by_cases ha : A (t.tapes P.outputTape).word
  · simp [outputOracleProgram,hquery,ha]
  · simp [outputOracleProgram,hquery,ha]

lemma finiteProgram_first_halt {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (x : Word)
    (T : ℕ) (hT : (P.run (fun _ => False) x [] T).answer.isSome) :
    ∃ t b,t+1 ≤ T ∧
      (∀ u ≤ t,(P.run (fun _ => False) x [] u).answer=none) ∧
      P.transition (P.run (fun _ => False) x [] t).state
        (fun j => ((P.run (fun _ => False) x [] t).tapes j).read
          ((P.run (fun _ => False) x [] t).tapes j).head)=.halt b ∧
      (P.run (fun _ => False) x [] t).tapes=(P.run (fun _ => False) x [] T).tapes := by
  have hex : ∃ t,(P.run (fun _ => False) x [] t).answer.isSome := ⟨T,hT⟩
  let tau:=Nat.find hex
  have htau : (P.run (fun _ => False) x [] tau).answer.isSome := Nat.find_spec hex
  have hle : tau ≤ T := Nat.find_min' hex hT
  have hbefore : ∀ u < tau,(P.run (fun _ => False) x [] u).answer=none := by
    intro u hu
    have hn := Nat.find_min hex hu
    cases ha : (P.run (fun _ => False) x [] u).answer <;> simp_all
  have hpos : 0 < tau := by
    by_contra hn
    have heq : tau=0 := by omega
    simp [heq,FiniteProgram.run,FiniteProgram.initialConfig] at htau
  obtain ⟨t,heq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hnone := hbefore t (by omega)
  have hpersist := finiteProgram_run_halted P (fun _ => False) x [] tau (T-tau) htau
  rw [Nat.add_sub_of_le hle] at hpersist
  rw [heq,FiniteProgram.run_succ] at htau hpersist
  cases htr : P.transition (P.run (fun _ => False) x [] t).state
      (fun j => ((P.run (fun _ => False) x [] t).tapes j).read
        ((P.run (fun _ => False) x [] t).tapes j).head) with
  | step next write move => simp [FiniteProgram.step,hnone,htr] at htau
  | query yes no => simp [FiniteProgram.step,hnone,htr] at htau
  | halt b =>
    refine ⟨t,b,by omega,fun u hu => hbefore u (by omega),htr,?_⟩
    rw [P.step_halt _ _ b hnone htr] at hpersist
    exact (congrArg ProgramConfig.tapes hpersist).symm

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma finiteProgram_run_add {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (x w : Word) (t s : ℕ) :
    P.run A x w (t+s)=(P.step A)^[s] (P.run A x w t) := by
  unfold FiniteProgram.run
  rw [Nat.add_comm,Function.iterate_add_apply]

lemma outputOracleProgram_computation {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (hu : ProgramQueryUnused P) (A : Language) (x : Word) (T : ℕ)
    (hT : (P.run (fun _ => False) x [] T).answer.isSome) :
    ((outputOracleProgram P).run A x [] (T+1)).answer=
      some (@decide (A ((P.run (fun _ => False) x [] T).tapes P.outputTape).word)
        (Classical.propDecidable _)) := by
  classical
  obtain ⟨t,b,ht,hbefore,hhalt,htapes⟩ := finiteProgram_first_halt P x T hT
  have hrel := outputOracle_run_related P hu A x t hbefore
  have ha := outputOracle_halt_answer P A _ _ hrel b hhalt
  rw [htapes] at ha
  have hrun : ((outputOracleProgram P).run A x [] (t+2)).answer=
      some (@decide (A ((P.run (fun _ => False) x [] T).tapes P.outputTape).word)
        (Classical.propDecidable _)) := by
    rw [finiteProgram_run_add]
    exact ha
  have his : ((outputOracleProgram P).run A x [] (t+2)).answer.isSome := by rw [hrun];rfl
  have htime : t+2 ≤ T+1 := by omega
  have hpersist := finiteProgram_run_halted (outputOracleProgram P) A x [] (t+2)
    (T+1-(t+2)) his
  rw [Nat.add_sub_of_le htime] at hpersist
  rw [hpersist]
  exact hrun

end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

structure TapePrefix {a : ℕ} (t : Tape a) (w : Word) : Prop where
  head : t.head = (w.length + 1 : ℕ)
  read : ∀ j : ℕ, t.read (j + 1) =
    if h : j < w.length then .bit w[j] else .blank

lemma TapePrefix.word {a : ℕ} {t : Tape a} {w : Word} (h : TapePrefix t w) :
    t.word = w := tape_word_of_reads t w h.read

lemma TapePrefix.append {a : ℕ} {t : Tape a} {w : Word} (h : TapePrefix t w) (b : Bool) :
    TapePrefix (t.step (.bit b) .right) (w ++ [b]) := by
  constructor
  · simp [Tape.step, h.head]
  · intro j
    by_cases hj : j = w.length
    · subst j
      rw [show (w.length : ℤ) + 1 = t.head by simpa using h.head.symm,
        tape_step_read_self]
      simp
    · have hjhead : (j : ℤ) + 1 ≠ t.head := by rw [h.head]; exact_mod_cast (by omega : j + 1 ≠ w.length + 1)
      rw [tape_step_read_ne t _ _ _ hjhead, h.read]
      by_cases hlt : j < w.length
      · have hlt' : j < (w ++ [b]).length := by simp; omega
        rw [dif_pos hlt, dif_pos hlt', List.getElem_append_left hlt]
      · have hlt' : ¬ j < (w ++ [b]).length := by simp; omega
        rw [dif_neg hlt, dif_neg hlt']

lemma TapePrefix.stay {a : ℕ} {t : Tape a} {w : Word} (h : TapePrefix t w) :
    TapePrefix (t.step (t.read t.head) .stay) w := by
  constructor
  · simpa [Tape.step] using h.head
  · intro j
    rw [tape_step_same_reads, h.read]

lemma tapePrefix_initial : TapePrefix ((Tape.mk [] 0 : Tape 0).step .blank .right) [] := by
  constructor
  · rfl
  · intro j
    rw [tape_step_read_ne]
    · rfl
    · change (j : ℤ) + 1 ≠ 0
      omega

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def nativeSymbol (b : Option Bool) : TapeSymbol 2:=match b with | none=>.blank | some b=>.bit b
def readNativeSymbol : TapeSymbol 2 → Option Bool | .bit b=>some b | _=>none
@[simp] lemma read_nativeSymbol (b : Option Bool) : readNativeSymbol (nativeSymbol b)=b := by cases b <;> rfl

def nativeMove : SignType → Move | .neg=>.left | .zero=>.stay | .pos=>.right

def moveOffset : Move → ℤ | .left=>-1 | .stay=>0 | .right=>1
@[simp] lemma nativeMove_offset (m : SignType) : moveOffset (nativeMove m)=(m.cast:ℤ) := by cases m <;> rfl

def nativeInputMove (s : TapeSymbol 2) : SignType → Move
  | .neg=>if s=.extra 0 then .stay else .left
  | .zero=>.stay
  | .pos=>if s=.extra 1 then .stay else .right

def nativeWorkTape {k : ℕ} (j : Fin k) : Fin (k+4):=⟨j.val+4,by omega⟩

lemma nativeWorkTape_injective (k : ℕ) : Function.Injective (@nativeWorkTape k) := by
  intro i j h
  apply Fin.ext
  have hh:=congrArg Fin.val h
  dsimp [nativeWorkTape] at hh
  omega

lemma nativeWorkTape_ne_small {k : ℕ} (j : Fin k) (i : ℕ) (hi : i<4) : nativeWorkTape j≠Fin.ofNat (k+4) i := by
  intro h
  have hv:=congrArg Fin.val h
  change j.val+4=i%(k+4) at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

inductive NativeControl (Q : Type) where
  | markLeft | scanRight | scanLeft | simulate (state : Option Q) (last : Bool)
  deriving DecidableEq,Fintype

def nativeWrites {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin (k+4)) : TapeSymbol 2 :=
  if hj : 4≤j.val then
    match (act.workTapes ⟨j.val-4,by have hh:=j.isLt;omega⟩).1 with
    | none=>s j
    | some b=>nativeSymbol b
  else if j=3 then match act.output with | none=>s j | some b=>.bit b
  else s j

def nativeMoves {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin (k+4)) : Move :=
  if hj : 4≤j.val then nativeMove (act.workTapes ⟨j.val-4,by have hh:=j.isLt;omega⟩).2
  else if j=0 then nativeInputMove (s 0) act.inputTape
  else if j=3 then if act.output.isSome then .right else .stay
  else .stay

noncomputable def nativeProgram {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q)
    (answerFromOutput : Bool) : FiniteProgram (NativeControl Q) 2 (k+4) where
  inputTape:=0
  randomTape:=1
  queryTape:=2
  outputTape:=3
  distinctTapes:=by
    intro i j h
    have hv:=congrArg Fin.val h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (norm_num [Nat.mod_eq_of_lt (show 0<k+4 by omega),Nat.mod_eq_of_lt (show 1<k+4 by omega),Nat.mod_eq_of_lt (show 2<k+4 by omega),Nat.mod_eq_of_lt (show 3<k+4 by omega)] at hv)
  initial:=.markLeft
  transition:=fun q s=>match q with
    | .markLeft=>.step .scanRight (fun j=>if j=0 then .extra 0 else s j) (fun j=>if j=0 then .right else .stay)
    | .scanRight=>match s 0 with
      | .bit _=>.step .scanRight s (fun j=>if j=0 then .right else .stay)
      | _=>.step .scanLeft (fun j=>if j=0 then .extra 1 else s j) (fun j=>if j=0 then .left else .stay)
    | .scanLeft=>if s 0=.extra 0 then
        .step (.simulate (some tm.q₀) false) s (fun j=>if j=0 ∨ j=3 then .right else .stay)
      else .step .scanLeft s (fun j=>if j=0 then .left else .stay)
    | .simulate none last=>.halt (if answerFromOutput then last else true)
    | .simulate (some q) last=>
      let act:=tm.tr q (readNativeSymbol (s 0)) (fun j=>readNativeSymbol (s (nativeWorkTape j)))
      .step (.simulate act.state (act.output.getD last))
        (nativeWrites act s) (nativeMoves act s)

structure NativeInputTape {k : ℕ} {Q : Type} {x : Word} (t : Tape 2) (cfg : Turing.Cfg k Bool Q x) : Prop where
  head : t.head=cfg.inputPos.val
  left : t.read 0=.extra 0
  right : t.read (x.length+1)=.extra 1
  bits : ∀ (i : ℕ) (hi : i<x.length),t.read (i+1)=.bit x[i]

structure NativeRepresentation {k : ℕ} {Q : Type} {x : Word}
    (pc : ProgramConfig (NativeControl Q) 2 (k+4)) (cfg : Turing.Cfg k Bool Q x) : Prop where
  state : pc.state=.simulate cfg.state (cfg.output.getLastD false)
  answer : pc.answer=none
  input : NativeInputTape (pc.tapes 0) cfg
  workHead : ∀ j,(pc.tapes (nativeWorkTape j)).head=cfg.workTapePos j
  workRead : ∀ j p,(pc.tapes (nativeWorkTape j)).read p=nativeSymbol (cfg.workTapes j p)
  output : TapePrefix (pc.tapes 3) cfg.output

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_query_unused {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool) :
    ProgramQueryUnused (nativeProgram tm mode) := by
  have h20 : (2 : Fin (k+4))≠0 := by
    intro h
    have hv:=congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (show 2<k+4 by omega),Nat.mod_eq_of_lt (show 0<k+4 by omega)] at hv
  have h23 : (2 : Fin (k+4))≠3 := by
    intro h
    have hv:=congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (show 2<k+4 by omega),Nat.mod_eq_of_lt (show 3<k+4 by omega)] at hv
  have hval : (2 : Fin (k+4)).val=2 := by
    change 2%(k+4)=2
    exact Nat.mod_eq_of_lt (by omega)
  have hmod : 2%(k+4)=2 := Nat.mod_eq_of_lt (by omega)
  intro q read
  cases q with
  | markLeft => simp [nativeProgram,h20]
  | scanRight => cases hr : read 0 <;> simp [nativeProgram,hr,h20]
  | scanLeft => by_cases hr : read 0=.extra 0 <;> simp [nativeProgram,hr,h20,h23]
  | simulate state last =>
    cases state with
    | none => trivial
    | some q => simp [nativeProgram,nativeWrites,nativeMoves,h20,h23,hval,hmod]

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

structure NativeSetup {Q : Type} {k : ℕ} (pc : ProgramConfig (NativeControl Q) 2 (k+4)) (x : Word)
    (rightMarked : Bool) : Prop where
  left : (pc.tapes 0).read 0=.extra 0
  right : (pc.tapes 0).read (x.length+1)=if rightMarked then .extra 1 else .blank
  bits : ∀ (i : ℕ) (hi : i<x.length),(pc.tapes 0).read (i+1)=.bit x[i]
  otherHead : ∀ j,j≠0 → (pc.tapes j).head=0
  otherRead : ∀ j,j≠0 → ∀ p,(pc.tapes j).read p=.blank

lemma NativeSetup.transport {Q : Type} {k : ℕ} {pc out : ProgramConfig (NativeControl Q) 2 (k+4)}
    {x : Word} {mark : Bool} (h : NativeSetup pc x mark)
    (hhead : ∀ j,j≠0 → (out.tapes j).head=(pc.tapes j).head)
    (hread : ∀ j p,(out.tapes j).read p=(pc.tapes j).read p) : NativeSetup out x mark := by
  constructor
  · rw [hread];exact h.left
  · rw [hread];exact h.right
  · intro i hi;rw [hread];exact h.bits i hi
  · intro j hj;rw [hhead j hj];exact h.otherHead j hj
  · intro j hj p;rw [hread];exact h.otherRead j hj p

lemma native_blank_tape_start (t : Tape 2) (hhead : t.head=0) (hread : ∀ p,t.read p=.blank) :
    TapePrefix (t.step (t.read t.head) .right) [] := by
  constructor
  · simp [Tape.step,hhead]
  · intro j
    rw [tape_step_same_reads,hread]
    simp

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_initial_input {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool) (x : Word) :
    ((nativeProgram tm mode).initialConfig x []).tapes 0=Tape.input x := by
  simp [FiniteProgram.initialConfig,nativeProgram]

lemma native_initial_other {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool) (x : Word)
    (j : Fin (k+4)) (hj : j≠0) :
    (((nativeProgram tm mode).initialConfig x []).tapes j).head=0 ∧
      ∀ p,(((nativeProgram tm mode).initialConfig x []).tapes j).read p=.blank := by
  simp [FiniteProgram.initialConfig,nativeProgram,hj,Tape.input,Tape.read]

lemma native_mark_left {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) :
    let out:=(nativeProgram tm mode).run A x [] 1
    out.state=.scanRight ∧ out.answer=none ∧ (out.tapes 0).head=1 ∧ NativeSetup out x false := by
  classical
  let cfg:=(nativeProgram tm mode).initialConfig x []
  let out : ProgramConfig (NativeControl Q) 2 (k+4):=
    {state:=.scanRight,tapes:=fun j=>(cfg.tapes j).step
      (if j=0 then .extra 0 else (cfg.tapes j).read (cfg.tapes j).head)
      (if j=0 then .right else .stay),answer:=none}
  have hstep : (nativeProgram tm mode).run A x [] 1=out := by
    rfl
  rw [hstep]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [out,cfg,native_initial_input,Tape.step,Tape.input]
  · constructor
    · change ((cfg.tapes 0).step (.extra 0) .right).read 0=.extra 0
      have hh : (cfg.tapes 0).head=0 := by simp [cfg,native_initial_input,Tape.input]
      rw [←hh,tape_step_read_self]
    · change ((cfg.tapes 0).step (.extra 0) .right).read ((x.length:ℤ)+1)=.blank
      rw [tape_step_read_ne]
      · rw [show cfg.tapes 0=Tape.input x from native_initial_input tm mode x]
        simpa only [tape_input_read,dif_neg (show ¬x.length<x.length by omega)] using
          (show (Tape.input x : Tape 2).read ((x.length:ℤ)+1)=.blank from by simp [tape_input_read])
      · simp [cfg,native_initial_input,Tape.input]
        omega
    · intro i hi
      change ((cfg.tapes 0).step (.extra 0) .right).read ((i:ℤ)+1)=.bit x[i]
      rw [tape_step_read_ne]
      · rw [show cfg.tapes 0=Tape.input x from native_initial_input tm mode x]
        simpa only [tape_input_read,dif_pos hi] using (tape_input_read (a:=2) x i)
      · simp [cfg,native_initial_input,Tape.input]
        omega
    · intro j hj
      change ((cfg.tapes j).step _ _).head=0
      simp only [if_neg hj,Tape.step,add_zero]
      exact (native_initial_other tm mode x j hj).1
    · intro j hj p
      change ((cfg.tapes j).step _ _).read p=.blank
      simp only [if_neg hj,tape_step_same_reads]
      exact (native_initial_other tm mode x j hj).2 p

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma finiteProgram_scan_bits {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (src : Fin k) (loop : Q) (direction : Move)
    (hloop : ∀ (s : Fin k → TapeSymbol a) (b : Bool),s src=.bit b →
      P.transition loop s=.step loop s (fun j=>if j=src then direction else .stay))
    (cfg : ProgramConfig Q a k) (hs : cfg.state=loop) (ha : cfg.answer=none) (n : ℕ)
    (hbits : ∀ i : ℕ,i<n → ∃ b : Bool,(cfg.tapes src).read ((cfg.tapes src).head+(i:ℤ)*moveOffset direction)=.bit b) :
    let out:=P.exec A cfg n
    out.state=loop ∧ out.answer=none ∧
      (out.tapes src).head=(cfg.tapes src).head+(n:ℤ)*moveOffset direction ∧
      (∀ j,j≠src → (out.tapes j).head=(cfg.tapes j).head) ∧
      (∀ j p,(out.tapes j).read p=(cfg.tapes j).read p) := by
  classical
  induction n generalizing cfg with
  | zero => exact ⟨hs,ha,by simp [FiniteProgram.exec],by intro j hj;rfl,by intro j p;rfl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩:=hbits 0 (by omega)
    simp only [Nat.cast_zero,zero_mul,add_zero] at hb
    let cfg1 : ProgramConfig Q a k:=
      {state:=loop,tapes:=fun j=>(cfg.tapes j).step ((cfg.tapes j).read (cfg.tapes j).head)
        (if j=src then direction else .stay),answer:=none}
    have hstep : P.step A cfg=cfg1 := by
      have htr:=hloop (fun j=>(cfg.tapes j).read (cfg.tapes j).head) b hb
      simp [FiniteProgram.step,hs,ha,htr,cfg1]
    have hread1 : ∀ j p,(cfg1.tapes j).read p=(cfg.tapes j).read p := by
      intro j p
      exact tape_step_same_reads _ _ _
    have hhead1 : (cfg1.tapes src).head=(cfg.tapes src).head+moveOffset direction := by
      dsimp only [cfg1]
      simp only [ite_true]
      rfl
    have hbits1 : ∀ i : ℕ,i<n → ∃ b : Bool,(cfg1.tapes src).read
        ((cfg1.tapes src).head+(i:ℤ)*moveOffset direction)=.bit b := by
      intro i hi
      obtain ⟨b,hb⟩:=hbits (i+1) (by omega)
      refine ⟨b,?_⟩
      rw [hread1,hhead1]
      have he : (cfg.tapes src).head+moveOffset direction+(i:ℤ)*moveOffset direction=
          (cfg.tapes src).head+((i+1:ℕ):ℤ)*moveOffset direction := by push_cast;ring
      rw [he]
      exact hb
    have hrec:=ih cfg1 rfl rfl hbits1
    rw [show n+1=1+n by omega,FiniteProgram.exec_add,FiniteProgram.exec_one,hstep]
    refine ⟨hrec.1,hrec.2.1,?_,?_,?_⟩
    · rw [hrec.2.2.1,hhead1]
      push_cast
      ring
    · intro j hj
      rw [hrec.2.2.2.1 j hj]
      simp [cfg1,hj,Tape.step]
    · intro j p
      rw [hrec.2.2.2.2 j p,hread1]

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_scan_input_right {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanRight) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=1)
    (setup : NativeSetup cfg x false) :
    let out:=(nativeProgram tm mode).exec A cfg x.length
    out.state=.scanRight ∧ out.answer=none ∧ (out.tapes 0).head=(x.length:ℤ)+1 ∧ NativeSetup out x false := by
  have hb : ∀ i : ℕ,i<x.length → ∃ b : Bool,(cfg.tapes 0).read
      ((cfg.tapes 0).head+(i:ℤ)*moveOffset .right)=.bit b := by
    intro i hi
    refine ⟨x[i],?_⟩
    simpa only [hhead,moveOffset,mul_one,add_comm] using setup.bits i hi
  have hscan:=finiteProgram_scan_bits (nativeProgram tm mode) A 0 .scanRight .right
    (by intro s b h;simp [nativeProgram,h]) cfg hs ha x.length hb
  refine ⟨hscan.1,hscan.2.1,?_,setup.transport hscan.2.2.2.1 hscan.2.2.2.2⟩
  rw [hscan.2.2.1,hhead]
  simp [moveOffset,add_comm]

lemma native_mark_right {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanRight) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=(x.length:ℤ)+1)
    (setup : NativeSetup cfg x false) :
    let out:=(nativeProgram tm mode).step A cfg
    out.state=.scanLeft ∧ out.answer=none ∧ (out.tapes 0).head=x.length ∧ NativeSetup out x true := by
  classical
  have hblank : (cfg.tapes 0).read (cfg.tapes 0).head=.blank := by simpa only [hhead,Bool.false_eq_true,if_false] using setup.right
  let out : ProgramConfig (NativeControl Q) 2 (k+4):=
    {state:=.scanLeft,tapes:=fun j=>(cfg.tapes j).step
      (if j=0 then .extra 1 else (cfg.tapes j).read (cfg.tapes j).head)
      (if j=0 then .left else .stay),answer:=none}
  have hstep : (nativeProgram tm mode).step A cfg=out := by simp [FiniteProgram.step,hs,ha,nativeProgram,hblank,out]
  rw [hstep]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [out,Tape.step,hhead]
  · constructor
    · change ((cfg.tapes 0).step (.extra 1) .left).read 0=.extra 0
      rw [tape_step_read_ne _ _ _ _ (by rw [hhead];omega)]
      exact setup.left
    · change ((cfg.tapes 0).step (.extra 1) .left).read ((x.length:ℤ)+1)=.extra 1
      rw [←hhead,tape_step_read_self]
    · intro i hi
      change ((cfg.tapes 0).step (.extra 1) .left).read ((i:ℤ)+1)=.bit x[i]
      rw [tape_step_read_ne _ _ _ _ (by rw [hhead];omega)]
      exact setup.bits i hi
    · intro j hj
      change ((cfg.tapes j).step _ _).head=0
      simpa only [if_neg hj,tape_step_head_stay] using setup.otherHead j hj
    · intro j hj p
      change ((cfg.tapes j).step _ _).read p=.blank
      simp only [if_neg hj,tape_step_same_reads]
      exact setup.otherRead j hj p

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def nativeWorkWrite (old : TapeSymbol 2) : Option (Option Bool) → TapeSymbol 2
  | none=>old
  | some b=>nativeSymbol b

lemma nativeWorkTape_step (t : Tape 2) (contents : ℤ → Option Bool) (pos : ℤ)
    (hhead : t.head=pos) (hread : ∀ i,t.read i=nativeSymbol (contents i))
    (write : Option (Option Bool)) (move : SignType) :
    let t':=t.step (nativeWorkWrite (t.read t.head) write) (nativeMove move)
    t'.head=pos+(move.cast:ℤ) ∧
      ∀ i,t'.read i=nativeSymbol ((match write with | none=>contents | some b=>Function.update contents pos b) i) := by
  constructor
  · change t.head+moveOffset (nativeMove move)=_
    rw [nativeMove_offset,hhead]
  · intro i
    cases write with
    | none => simpa only [nativeWorkWrite,tape_step_same_reads] using hread i
    | some b =>
      change (t.step (nativeSymbol b) (nativeMove move)).read i=nativeSymbol (Function.update contents pos b i)
      by_cases hi : i=pos
      · subst i
        rw [←hhead,tape_step_read_self]
        simp
      · rw [tape_step_read_ne t _ _ i (by rwa [hhead]),Function.update_of_ne hi]
        exact hread i

lemma native_output_last (word : Word) (output : Option Bool) :
    (word++output.toList).getLastD false=output.getD (word.getLastD false) := by
  cases output <;> simp

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_tape_value {k : ℕ} (i : ℕ) (hi : i<4) : (Fin.ofNat (k+4) i).val=i := by
  exact Nat.mod_eq_of_lt (by omega)

lemma nativeWrites_work {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin k) :
    nativeWrites act s (nativeWorkTape j)=nativeWorkWrite (s (nativeWorkTape j)) (act.workTapes j).1 := by
  unfold nativeWrites
  have hv : 4≤(nativeWorkTape j).val := by dsimp [nativeWorkTape];omega
  rw [dif_pos hv]
  have he : (⟨(nativeWorkTape j).val-4,by have hh:=(nativeWorkTape j).isLt;omega⟩:Fin k)=j := by
    apply Fin.ext
    simp [nativeWorkTape]
  rw [he]
  rfl

lemma nativeMoves_work {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin k) :
    nativeMoves act s (nativeWorkTape j)=nativeMove (act.workTapes j).2 := by
  unfold nativeMoves
  have hv : 4≤(nativeWorkTape j).val := by dsimp [nativeWorkTape];omega
  rw [dif_pos hv]
  congr 2

lemma nativeWrites_input {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeWrites act s 0=s 0 := by
  have h03 : (0:Fin (k+4))≠3 := by
    intro h
    have hh:=congrArg Fin.val h
    change 0%(k+4)=3%(k+4) at hh
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
    omega
  simp [nativeWrites,h03]

lemma nativeMoves_input {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeMoves act s 0=nativeInputMove (s 0) act.inputTape := by
  simp [nativeMoves]

lemma nativeWrites_output {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeWrites act s 3=act.output.elim (s 3) TapeSymbol.bit := by
  have hv : (3:Fin (k+4)).val=3 := native_tape_value 3 (by decide)
  simp only [nativeWrites,hv,show ¬4≤3 by omega,dite_false,ite_true]
  cases act.output <;> rfl

lemma nativeMoves_output {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeMoves act s 3=if act.output.isSome then .right else .stay := by
  have hv : (3:Fin (k+4)).val=3 := native_tape_value 3 (by decide)
  have h30 : (3:Fin (k+4))≠0 := by
    intro h
    have hh:=congrArg Fin.val h
    change 3%(k+4)=0%(k+4) at hh
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
    omega
  simp [nativeMoves,Nat.mod_eq_of_lt (show 3<k+4 by omega),h30]

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_scan_input_left {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanLeft) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=x.length)
    (setup : NativeSetup cfg x true) :
    let out:=(nativeProgram tm mode).exec A cfg x.length
    out.state=.scanLeft ∧ out.answer=none ∧ (out.tapes 0).head=0 ∧ NativeSetup out x true := by
  have hb : ∀ i : ℕ,i<x.length → ∃ b : Bool,(cfg.tapes 0).read
      ((cfg.tapes 0).head+(i:ℤ)*moveOffset .left)=.bit b := by
    intro i hi
    let j:=x.length-(i+1)
    have hj : j<x.length := by dsimp [j];omega
    refine ⟨x[j],?_⟩
    rw [hhead]
    have he : (x.length:ℤ)+(i:ℤ)*moveOffset .left=(j:ℤ)+1 := by dsimp [j,moveOffset];omega
    rw [he]
    exact setup.bits j hj
  have hscan:=finiteProgram_scan_bits (nativeProgram tm mode) A 0 .scanLeft .left
    (by intro s b h;simp [nativeProgram,h]) cfg hs ha x.length hb
  refine ⟨hscan.1,hscan.2.1,?_,setup.transport hscan.2.2.2.1 hscan.2.2.2.2⟩
  rw [hscan.2.2.1,hhead]
  simp [moveOffset]

lemma native_finish_setup {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanLeft) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=0)
    (setup : NativeSetup cfg x true) :
    NativeRepresentation ((nativeProgram tm mode).step A cfg) (Turing.Cfg.init tm.q₀ x) := by
  classical
  have hmark : (cfg.tapes 0).read (cfg.tapes 0).head=.extra 0 := by rw [hhead];exact setup.left
  let out : ProgramConfig (NativeControl Q) 2 (k+4):=
    {state:=.simulate (some tm.q₀) false,tapes:=fun j=>(cfg.tapes j).step ((cfg.tapes j).read (cfg.tapes j).head)
      (if j=0 ∨ j=3 then .right else .stay),answer:=none}
  have hstep : (nativeProgram tm mode).step A cfg=out := by simp [FiniteProgram.step,hs,ha,nativeProgram,hmark,out]
  rw [hstep]
  constructor
  · rfl
  · rfl
  · constructor
    · simp [out,Tape.step,hhead,Turing.Cfg.init,Nat.mod_eq_of_lt (show 1<x.length+2 by omega)]
    · change ((cfg.tapes 0).step _ _).read 0=.extra 0
      rw [tape_step_same_reads]
      exact setup.left
    · change ((cfg.tapes 0).step _ _).read ((x.length:ℤ)+1)=.extra 1
      rw [tape_step_same_reads]
      exact setup.right
    · intro i hi
      change ((cfg.tapes 0).step _ _).read ((i:ℤ)+1)=.bit x[i]
      rw [tape_step_same_reads]
      exact setup.bits i hi
  · intro j
    have h0:=nativeWorkTape_ne_small j 0 (by decide)
    have h3:=nativeWorkTape_ne_small j 3 (by decide)
    change ((cfg.tapes (nativeWorkTape j)).step _ _).head=0
    have hn : ¬(nativeWorkTape j=0 ∨ nativeWorkTape j=3) := by
      rintro (h|h)
      · exact h0 h
      · exact h3 h
    rw [if_neg hn,tape_step_head_stay]
    exact setup.otherHead _ h0
  · intro j p
    have h0:=nativeWorkTape_ne_small j 0 (by decide)
    change ((cfg.tapes (nativeWorkTape j)).step _ _).read p=.blank
    rw [tape_step_same_reads]
    exact setup.otherRead _ h0 p
  · have h30 : (3:Fin (k+4))≠0 := by
      intro h
      have hh:=congrArg Fin.val h
      change 3%(k+4)=0%(k+4) at hh
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
      omega
    simpa [out,Turing.Cfg.init] using
      native_blank_tape_start _ (setup.otherHead 3 h30) (setup.otherRead 3 h30)

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_preprocessing {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) :
    NativeRepresentation ((nativeProgram tm mode).run A x [] (2*x.length+3)) (Turing.Cfg.init tm.q₀ x) := by
  let P:=nativeProgram tm mode
  let p1:=P.run A x [] 1
  let p2:=P.exec A p1 x.length
  let p3:=P.step A p2
  let p4:=P.exec A p3 x.length
  let p5:=P.step A p4
  have h1:=native_mark_left tm mode A x
  have h2:=native_scan_input_right tm mode A x p1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have h3:=native_mark_right tm mode A x p2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have h4:=native_scan_input_left tm mode A x p3 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
  have h5 : NativeRepresentation p5 (Turing.Cfg.init tm.q₀ x):=
    native_finish_setup tm mode A x p4 h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
  have hrun : P.run A x [] (2*x.length+3)=p5 := by
    rw [show 2*x.length+3=1+(x.length+(1+(x.length+1))) by omega]
    change P.exec A (P.initialConfig x []) (1+(x.length+(1+(x.length+1))))=p5
    rw [FiniteProgram.exec_add]
    change P.exec A p1 (x.length+(1+(x.length+1)))=p5
    rw [FiniteProgram.exec_add]
    change P.exec A p2 (1+(x.length+1))=p5
    rw [FiniteProgram.exec_add,FiniteProgram.exec_one]
    change P.exec A p3 (x.length+1)=p5
    rw [FiniteProgram.exec_add,FiniteProgram.exec_one]
  rw [hrun]
  exact h5

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma NativeInputTape.read_head {k : ℕ} {Q : Type} {x : Word} {t : Tape 2}
    {cfg : Turing.Cfg k Bool Q x} (h : NativeInputTape t cfg) :
    readNativeSymbol (t.read t.head)=cfg.inputSymbol := by
  by_cases hp0 : cfg.inputPos.val=0
  · rw [h.head,hp0]
    simp only [Nat.cast_zero,h.left]
    rw [Turing.inputSymbol_eq_none_of_boundary (Or.inl hp0)]
    rfl
  · by_cases hpend : cfg.inputPos.val=x.length+1
    · rw [h.head,hpend]
      simp only [Nat.cast_add,Nat.cast_one,h.right]
      rw [Turing.inputSymbol_eq_none_of_boundary (Or.inr hpend)]
      rfl
    · have hi : cfg.inputPos.val-1<x.length := by have hh:=cfg.inputPos.isLt;omega
      have hpos : cfg.inputPos.val=1+(cfg.inputPos.val-1) := by omega
      have hh:=h.bits (cfg.inputPos.val-1) hi
      rw [h.head]
      have ht : (cfg.inputPos.val:ℤ)=((cfg.inputPos.val-1:ℕ):ℤ)+1 := by omega
      rw [ht,hh,Turing.inputSymbolInner (cfg.inputPos.val-1) hpos hi]
      rfl

lemma NativeInputTape.move_head {k : ℕ} {Q : Type} {x : Word} {t : Tape 2}
    {cfg : Turing.Cfg k Bool Q x} (h : NativeInputTape t cfg) (m : SignType) :
    t.head+moveOffset (nativeInputMove (t.read t.head) m)=
      ((Turing.moveInputPos cfg.inputPos m).val:ℤ) := by
  have hv:=Turing.val_moveInputPos_eq cfg.inputPos m
  by_cases hp0 : cfg.inputPos.val=0
  · rw [h.head,hp0]
    simp only [Nat.cast_zero,h.left]
    cases m <;> simp [nativeInputMove,moveOffset,Turing.moveInputPos,SignType.cast] at hv ⊢ <;> omega
  · by_cases hpend : cfg.inputPos.val=x.length+1
    · rw [h.head,hpend]
      simp only [Nat.cast_add,Nat.cast_one,h.right]
      cases m <;> simp [nativeInputMove,moveOffset,SignType.cast] at hv ⊢ <;> omega
    · have hi : cfg.inputPos.val-1<x.length := by have hh:=cfg.inputPos.isLt;omega
      have hh:=h.bits (cfg.inputPos.val-1) hi
      have ht : (cfg.inputPos.val:ℤ)=((cfg.inputPos.val-1:ℕ):ℤ)+1 := by omega
      rw [h.head,ht,hh]
      cases m <;> simp [nativeInputMove,moveOffset,SignType.cast] at hv ⊢ <;> omega

lemma NativeInputTape.step {k : ℕ} {Q : Type} {x : Word} {t : Tape 2}
    {cfg : Turing.Cfg k Bool Q x} (h : NativeInputTape t cfg) (act : Turing.Action k Bool Q) :
    NativeInputTape (t.step (t.read t.head) (nativeInputMove (t.read t.head) act.inputTape)) (act.apply cfg) := by
  constructor
  · change t.head+moveOffset (nativeInputMove (t.read t.head) act.inputTape)=_
    exact h.move_head act.inputTape
  · rw [tape_step_same_reads];exact h.left
  · rw [tape_step_same_reads];exact h.right
  · intro i hi
    rw [tape_step_same_reads]
    exact h.bits i hi

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def nativeStepConfig {Q : Type} {k : ℕ} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (act : Turing.Action k Bool Q) (last : Bool) : ProgramConfig (NativeControl Q) 2 (k+4):=
  let s:=fun j=>(pc.tapes j).read (pc.tapes j).head
  {state:=.simulate act.state (act.output.getD last),
    tapes:=fun j=>(pc.tapes j).step (nativeWrites act s j) (nativeMoves act s j),answer:=none}

lemma nativeProgram_live_step {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) {x : Word} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (cfg : Turing.Cfg k Bool Q x) (rep : NativeRepresentation pc cfg) (q : Q) (hq : cfg.state=some q) :
    (nativeProgram tm mode).step A pc=
      nativeStepConfig pc (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) (cfg.output.getLastD false) := by
  classical
  have hinput:=rep.input.read_head
  have hwork : (fun j=>readNativeSymbol ((pc.tapes (nativeWorkTape j)).read (pc.tapes (nativeWorkTape j)).head))=
      cfg.workTapeSymbols := by
    funext j
    rw [rep.workHead j,rep.workRead j]
    simp only [read_nativeSymbol,Turing.Cfg.workTapeSymbols]
  simp only [FiniteProgram.step,rep.answer,Option.isSome_none,Bool.false_eq_true,if_false,nativeProgram,
    rep.state,hq]
  rw [hinput,hwork]
  rfl

lemma nativeRepresentation_live_step {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) {x : Word} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (cfg : Turing.Cfg k Bool Q x) (rep : NativeRepresentation pc cfg) (q : Q) (hq : cfg.state=some q) :
    NativeRepresentation ((nativeProgram tm mode).step A pc) (tm.step cfg) := by
  rw [nativeProgram_live_step tm mode A pc cfg rep q hq,tm.step_of_state hq]
  let act:=tm.tr q cfg.inputSymbol cfg.workTapeSymbols
  change NativeRepresentation (nativeStepConfig pc act (cfg.output.getLastD false)) (act.apply cfg)
  constructor
  · simp only [nativeStepConfig,Turing.Action.apply,native_output_last]
  · rfl
  · change NativeInputTape ((pc.tapes 0).step _ _) (act.apply cfg)
    simp only [nativeWrites_input,nativeMoves_input]
    exact rep.input.step act
  · intro j
    change ((pc.tapes (nativeWorkTape j)).step _ _).head=_
    simp only [nativeWrites_work,nativeMoves_work]
    exact (nativeWorkTape_step _ _ _ (rep.workHead j) (rep.workRead j) (act.workTapes j).1 (act.workTapes j).2).1
  · intro j p
    change ((pc.tapes (nativeWorkTape j)).step _ _).read p=_
    simp only [nativeWrites_work,nativeMoves_work]
    have hh:=(nativeWorkTape_step _ _ _ (rep.workHead j) (rep.workRead j) (act.workTapes j).1 (act.workTapes j).2).2 p
    cases hw : (act.workTapes j).1 with
    | none => simpa [Turing.Action.apply,hw,nativeWorkWrite] using hh
    | some b =>
      by_cases hp : p=cfg.workTapePos j <;>
        simpa [Turing.Action.apply,hw,nativeWorkWrite,Function.update,hp] using hh
  · change TapePrefix ((pc.tapes 3).step _ _) (cfg.output++act.output.toList)
    simp only [nativeWrites_output,nativeMoves_output]
    cases ho : act.output with
    | none => simpa [ho] using rep.output.stay
    | some b => simpa [ho] using rep.output.append b

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_simulate_to_halt {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (tau : ℕ) (hhalt : tm.HaltsAt (tm.initCfg x) tau) :
    ∀ u : ℕ,u≤tau → NativeRepresentation
      ((nativeProgram tm mode).run A x [] (2*x.length+3+u)) (tm.runFrom (tm.initCfg x) u) := by
  intro u
  induction u with
  | zero =>
    intro hu
    simpa [Turing.MultiTapeTM.runFrom,Turing.MultiTapeNTM.initCfg] using nativeProgram_preprocessing tm mode A x
  | succ u ih =>
    intro hu
    have rep:=ih (by omega)
    have hnot:=hhalt.not_halted (show u<tau by omega)
    cases hq : (tm.runFrom (tm.initCfg x) u).state with
    | none => exact False.elim (hnot hq)
    | some q =>
      rw [show 2*x.length+3+(u+1)=(2*x.length+3+u)+1 by omega,FiniteProgram.run_succ,Turing.MultiTapeTM.runFrom_succ]
      exact nativeRepresentation_live_step tm mode A _ _ rep q hq

lemma nativeProgram_finish {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) {x : Word} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (cfg : Turing.Cfg k Bool Q x) (rep : NativeRepresentation pc cfg) (hn : cfg.state=none) :
    ((nativeProgram tm mode).step A pc).answer=some (if mode then cfg.output.getLastD false else true) ∧
      (((nativeProgram tm mode).step A pc).tapes 3).word=cfg.output := by
  have hstep : (nativeProgram tm mode).step A pc=
      {pc with answer:=some (if mode then cfg.output.getLastD false else true)} := by
    simp [FiniteProgram.step,rep.answer,rep.state,hn,nativeProgram]
  rw [hstep]
  exact ⟨rfl,rep.output.word⟩

lemma native_first_halt_output {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q)
    (x output : Word) (T S : ℕ) (h : tm.ComputesInTimeAndSpace x output T S) :
    ∃ tau≤T,tm.HaltsAt (tm.initCfg x) tau ∧ (tm.runFrom (tm.initCfg x) tau).output=output := by
  obtain ⟨tau,htau,hhalt⟩:=Turing.MultiTapeTM.exists_haltsAt (Turing.MultiTapeTM.runsInTime_iff_halted.mp h.2.1)
  obtain ⟨u,hu,houtput⟩:=h.1
  have heq : tm.runFrom (tm.initCfg x) tau=tm.runFrom (tm.initCfg x) u := by
    rcases le_total tau u with htu|hut
    · exact (hhalt.runFrom_eq htu).symm
    · exact tm.runFrom_eq_of_halt _ hut hu
  refine ⟨tau,htau,hhalt,?_⟩
  rw [heq]
  exact houtput

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_computation {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x output : Word) (T S : ℕ) (h : tm.ComputesInTimeAndSpace x output T S) :
    ∃ tau≤T,
      ((nativeProgram tm mode).run A x [] (2*x.length+3+tau+1)).answer=
        some (if mode then output.getLastD false else true) ∧
      (((nativeProgram tm mode).run A x [] (2*x.length+3+tau+1)).tapes 3).word=output := by
  obtain ⟨tau,htau,hhalt,houtput⟩:=native_first_halt_output tm x output T S h
  have rep:=nativeProgram_simulate_to_halt tm mode A x tau hhalt tau (le_refl tau)
  have hfinish:=nativeProgram_finish tm mode A _ _ rep hhalt.halted
  rw [houtput] at hfinish
  refine ⟨tau,htau,?_⟩
  rw [FiniteProgram.run_succ]
  exact hfinish

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_simulation_clock (c d n tau : ℕ) (h : tau≤c*(n+1)^d) :
    2*n+3+tau+1≤polyBound (c+4) (d+1) n := by
  have hp : (n+1)^d≤(n+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n+1≤(n+1)^(d+1) := by
    calc
      n+1=(n+1)^1 := by simp
      _≤(n+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have ht : tau≤c*(n+1)^(d+1) := h.trans (Nat.mul_le_mul_left c hp)
  unfold polyBound
  nlinarith

lemma native_polynomial_machine (f : Word → Word)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (mode : Bool) (A : Language) :
    ∃ (M : OracleMachine) (c d : ℕ),∀ x : Word,
      (machineRun M A x [] (polyBound c d x.length)).answer=
        some (if mode then (f x).getLastD false else true) ∧
      ((machineRun M A x [] (polyBound c d x.length)).tapes M.outputTape).word=f x := by
  classical
  obtain ⟨time,space,htime,hspace,k,Q,hQ,tm,hm⟩:=h
  letI : Finite Q:=hQ
  letI : Fintype Q:=Fintype.ofFinite Q
  obtain ⟨c,d,hbound⟩:=Cslib.polynomiallyBounded_iff_le.mp htime
  let P:=nativeProgram tm mode
  refine ⟨P.compile,c+4,d+1,?_⟩
  intro x
  have hx : tm.ComputesInTimeAndSpace x (f x) (time x.length) (space x.length) := by
    simpa only [Turing.MultiTapeTM.encBits,Function.Embedding.refl_apply] using hm x
  obtain ⟨tau,htau,hanswer,hword⟩:=nativeProgram_computation tm mode A x (f x) (time x.length) (space x.length) hx
  have ha : (machineRun P.compile A x [] (2*x.length+3+tau+1)).answer=
      some (if mode then (f x).getLastD false else true) := by
    rw [FiniteProgram.compile_run]
    exact hanswer
  have hw : ((machineRun P.compile A x [] (2*x.length+3+tau+1)).tapes P.compile.outputTape).word=f x := by
    rw [FiniteProgram.compile_run]
    exact hword
  have hT : 2*x.length+3+tau+1≤polyBound (c+4) (d+1) x.length :=
    native_simulation_clock c d x.length tau (htau.trans (hbound x.length))
  have his : (machineRun P.compile A x [] (2*x.length+3+tau+1)).answer.isSome := by rw [ha];rfl
  have hpersist:=machineRun_halted_persistent P.compile A x [] (2*x.length+3+tau+1)
    (polyBound (c+4) (d+1) x.length-(2*x.length+3+tau+1)) his
  rw [Nat.add_sub_of_le hT] at hpersist
  rw [hpersist]
  exact ⟨ha,hw⟩

lemma native_polynomial_function (f : Word → Word)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (A : Language) : FunctionInPWithOracle A f := by
  obtain ⟨M,c,d,hm⟩:=native_polynomial_machine f h false A
  refine ⟨M,c,d,?_⟩
  intro x
  have hh:=hm x
  exact ⟨by rw [hh.1];rfl,hh.2⟩

lemma native_polynomial_predicate (f : Word → Bool)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool)
    (A : Language) : InOracleP A (fun x=>f x=true) := by
  have hword : Turing.MultiTapeTM.ComputableInPolyTime (fun x=>[f x])
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    obtain ⟨time,space,htime,hspace,k,Q,hQ,tm,hm⟩:=h
    refine ⟨time,space,htime,hspace,k,Q,hQ,tm,?_⟩
    intro x
    simpa only [Turing.MultiTapeTM.encBool_apply,Turing.MultiTapeTM.encBits,Function.Embedding.refl_apply] using hm x
  obtain ⟨M,c,d,hm⟩:=native_polynomial_machine (fun x=>[f x]) hword true A
  refine ⟨M,c,d,?_⟩
  intro x
  refine ⟨f x,?_,Iff.rfl⟩
  simpa using (hm x).1

end APSCounting893.Main
end Component_22

section Component_23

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
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_oracle_preimage (f : Word → Word)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (A : Language) : InOracleP A (fun x => A (f x)) := by
  classical
  obtain ⟨time,space,htime,hspace,k,Q,hQ,tm,hm⟩ := h
  letI : Finite Q := hQ
  letI : Fintype Q := Fintype.ofFinite Q
  obtain ⟨c,d,hbound⟩ := Cslib.polynomiallyBounded_iff_le.mp htime
  let P := nativeProgram tm false
  let W := outputOracleProgram P
  refine ⟨W.compile,c+5,d+1,?_⟩
  intro x
  have hx : tm.ComputesInTimeAndSpace x (f x) (time x.length) (space x.length) := by
    simpa only [Turing.MultiTapeTM.encBits,Function.Embedding.refl_apply] using hm x
  obtain ⟨tau,htau,hanswer,hword⟩ :=
    nativeProgram_computation tm false (fun _ => False) x (f x) (time x.length) (space x.length) hx
  let start := 2*x.length+3+tau+1
  let T := polyBound (c+4) (d+1) x.length
  have hstart : start ≤ T := native_simulation_clock c d x.length tau (htau.trans (hbound x.length))
  have hanswer' : (P.run (fun _ => False) x [] start).answer=some true := hanswer
  have his : (P.run (fun _ => False) x [] start).answer.isSome := by rw [hanswer'];rfl
  have hpersist := finiteProgram_run_halted P (fun _ => False) x [] start (T-start) his
  rw [Nat.add_sub_of_le hstart] at hpersist
  have hT : (P.run (fun _ => False) x [] T).answer.isSome := by rw [hpersist];exact his
  have hw : ((P.run (fun _ => False) x [] T).tapes P.outputTape).word=f x := by
    rw [hpersist]
    exact hword
  have hquery := outputOracleProgram_computation P (nativeProgram_query_unused tm false) A x T hT
  rw [hw] at hquery
  have hclock : T+1 ≤ polyBound (c+5) (d+1) x.length := by
    have hv : 1 ≤ (x.length+1)^(d+1) := Nat.one_le_pow _ _ (by omega)
    dsimp [T,polyBound]
    nlinarith
  have hhalt : (W.run A x [] (T+1)).answer.isSome := by rw [hquery];rfl
  have hwp := finiteProgram_run_halted W A x [] (T+1)
    (polyBound (c+5) (d+1) x.length-(T+1)) hhalt
  rw [Nat.add_sub_of_le hclock] at hwp
  refine ⟨decide (A (f x)),?_,by simp⟩
  rw [FiniteProgram.compile_run,hwp]
  exact hquery

lemma AtCHLevel.native_preimage {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+1) (fun x => A (f x)) :=
  ⟨A,hA,(native_oracle_preimage f hf A).inOraclePP⟩

end APSCounting893.Main
end Component_24

section Component_25

end Component_25

section Component_26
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
end Component_26

section Component_27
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
end Component_27

section Component_28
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
end Component_28

section Component_29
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
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeSignedNat : ComputableTidilyInPolyTime decodeSignedNat encBits
    (encOption (encPair (encPair encBool encNat) encBits)) := by
  have htail:=bitsDropWithInput (id' (encIn:=encBits)) (const 1)
  have hvalue:=native_decodeNat.comp htail
  have hword:=fst encBits (encPair encNat encBits)
  have hparsed:=snd encBits (encPair encNat encBits)
  have hsign:=bitsGetDWithInput hword (const 0) false
  have hnumber:=(fst encNat encBits).comp hparsed
  have hrest:=(snd encNat encBits).comp hparsed
  have hbody:=(optionSome (encPair (encPair encBool encNat) encBits)).comp ((hsign.prod hnumber).prod hrest)
  have hh:=optionElimWithInput (body:=fun (w : Word) (p : ℕ × Word)=>some ((w.getD 0 false,p.1),p.2))
    hvalue (const (none : Option ((Bool × ℕ) × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decodeSignedNat
  dsimp only [Function.comp_apply]
  cases decodeNat (w.drop 1) <;> rfl

lemma decodeSignedNat_encodeInt (z : ℤ) (rest : Word) :
    decodeSignedNat (encodeInt z++rest)=some ((decide (z<0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_rawVariable : ComputableTidilyInPolyTime rawVariable encNat encRawGate := by
  exact (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const false)))

lemma native_rawConstant : ComputableTidilyInPolyTime rawConstant
    (encPair (encPair encBool encNat) encNat) encRawGate := by
  have hi := id' (encIn:=encPair (encPair encBool encNat) encNat)
  exact (const 1).prod (hi.fst'.snd'.prod (hi.snd'.prod hi.fst'.fst'))

lemma native_rawOperation : ComputableTidilyInPolyTime
    (fun p : ℕ × (ℕ × ℕ) => rawOperation p.1 p.2)
    (encPair encNat (encPair encNat encNat)) encRawGate := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const false)))

lemma native_decodeRawConstantBody : ComputableTidilyInPolyTime decodeRawConstantBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hz := (optionSome (encPair encRawGate encBits)).comp
    ((const (rawConstant ((false,0),1))).prod hw)
  have hr := (native_decoderMap _ _ rawConstant decodeRawRational
    native_decodeRawRational native_rawConstant).comp hw
  exact hzero.ite_decide hz (hone.ite_decide hr (const none))

lemma native_decodeRawConstant : ComputableTidilyInPolyTime decodeRawConstant encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawConstantBody

lemma native_decodeRawGateBody : ComputableTidilyInPolyTime decodeRawGateBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hsmall := binary_le' hn (const 5)
  have hv := (native_decoderMap encNat encRawGate rawVariable decodeNat
    native_decodeNat native_rawVariable).comp hw
  have hc := native_decodeRawConstant.comp hw
  have hop := native_decoderWith encNat (encPair encNat encNat) encRawGate
    (decoderPair decodeNat decodeNat) rawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_rawOperation
  exact hzero.ite_decide hv (hone.ite_decide hc (hsmall.ite_decide hop (const none)))

lemma native_decodeRawGate : ComputableTidilyInPolyTime decodeRawGate encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawGateBody

lemma native_decodeRawCircuit : ComputableTidilyInPolyTime decodeRawCircuit encBits
    (encOption (encPair encRawCircuit encBits)) :=
  native_decoderPair encNat (encPair (encList encRawGate) (encList encNat)) decodeNat _
    native_decodeNat
    (native_decoderPair (encList encRawGate) (encList encNat) _ _
      (native_decoderList encRawGate decodeRawGate native_decodeRawGate)
      (native_decoderList encNat decodeNat native_decodeNat))

end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

lemma decoderManyStep_steps {α : Type} (da : Word → Option (α × Word))
    (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length)
    (xs acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]

lemma decoderMany_code {α : Type} (da : Word → Option (α × Word)) (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length) (xs : List α) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs,rest) := by
  let w := xs.flatMap encode ++ rest
  have hxlen : xs.length ≤ w.length := by
    have hh : ∀ ys : List α, ys.length ≤ (ys.flatMap encode).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have := hpos a
        simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
    have := hh xs
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_steps da encode hparse hpos xs [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) xs.reverse rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop]

end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decodeRawConstant_empty (rest : Word) :
    decodeRawConstant (encodeList encodeRat [] ++ rest) =
      some (rawConstant ((false,0),1),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,decodeNat_code,decodeRawConstantBody]

lemma decodeRawConstant_singleton (q : ℚ) (rest : Word) :
    decodeRawConstant (encodeList encodeRat [q] ++ rest) =
      some (rawConstant ((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,List.append_assoc,decodeNat_code,
    decodeRawConstantBody,decoderMap,decodeRawRational_encodeRat]

lemma decodeRawGate_code {n : ℕ} (g : ArithmeticGate n)
    (hvalid : match g with | .constant cs => cs.length ≤ 1 | _ => True)
    (rest : Word) :
    decodeRawGate (g.encode ++ rest) = some (g.raw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderMap]
  | constant cs =>
    have hc : cs=[] ∨ ∃ q, cs=[q] := by
      cases cs with
      | nil => exact Or.inl rfl
      | cons q cs =>
        cases cs with
        | nil => exact Or.inr ⟨q,rfl⟩
        | cons q' cs => simp at hvalid
    rcases hc with rfl | ⟨q,rfl⟩
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_empty]
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_singleton]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderWith,decoderPair]

lemma arithmeticGate_encode_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  have h (k : ℕ) : 0 < (encodeNat k).length := by
    simp [encodeNat]
  cases g <;> simp only [ArithmeticGate.encode,List.length_append] <;> have := h 0 <;>
    simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;> omega

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main

lemma decodeRawCircuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (rest : Word) :
    decodeRawCircuit (C.encode ++ rest) = some (C.raw,rest) := by
  have hgate : ∀ g ∈ C.gates, ∀ rest, decodeRawGate (g.encode++rest)=some (g.raw,rest) := by
    intro g hg rest
    apply decodeRawGate_code
    have hh := hvalid.1 g hg
    cases g with
    | constant cs => exact hh.1
    | «variable» i | add a b | sub a b | mul a b | div a b => trivial
  have hgs : ∀ rest, decoderList decodeRawGate (encodeList ArithmeticGate.encode C.gates++rest)=
      some (C.gates.map ArithmeticGate.raw,rest) := by
    intro rest
    exact decoderList_mapped_code decodeRawGate ArithmeticGate.encode ArithmeticGate.raw C.gates
      hgate (fun g _ => arithmeticGate_encode_pos g) rest
  have hos : ∀ rest, decoderList decodeNat (encodeList encodeNat C.outputs++rest)=
      some (C.outputs,rest) := by
    intro rest
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ rest => decodeNat_code a rest)
      (fun a _ => by simp [encodeNat]) rest
  unfold decodeRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.raw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates ++ encodeList encodeNat C.outputs ++ rest) rest n (C.gates.map ArithmeticGate.raw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.raw) C.outputs
    · simpa [List.append_assoc] using hgs (encodeList encodeNat C.outputs++rest)
    · exact hos rest

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

def encodeRawSigned (z : Bool × ℕ) : Word := z.1::encodeNat z.2

lemma native_encodeRawSigned : ComputableTidilyInPolyTime encodeRawSigned
    (encPair encBool encNat) encBits := by
  have hi := id' (encIn:=encPair encBool encNat)
  exact bitsCons hi.fst' (native_encodeNat.comp hi.snd')

def encodeRawAssignment (a : RawAssignment) : Word :=
  encodeList (fun e => encodeNat e.1++encodeRawSigned e.2) a

lemma native_encodeRawAssignment : ComputableTidilyInPolyTime encodeRawAssignment
    encRawAssignment encBits := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  exact native_encodeList _ _ (bitsAppend (native_encodeNat.comp hi.fst')
    (native_encodeRawSigned.comp hi.snd'))

lemma decodeSignedNat_raw_code (z : Bool × ℕ) (rest : Word) :
    decodeSignedNat (encodeRawSigned z++rest)=some (z,rest) := by
  rcases z with ⟨b,a⟩
  simp [decodeSignedNat,encodeRawSigned,decodeNat_code]

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawSignedInteger (r : Bool × ℕ) : ℤ:=if r.1 then -(r.2 : ℤ) else (r.2 : ℤ)
def rawSignedCanonical (r : Bool × ℕ) : Prop:=r.1=true → r.2≠0
def rawRationalCanonical (r : RawRational) : Prop:=
  0<r.2 ∧ Nat.Coprime r.1.2 r.2 ∧ rawSignedCanonical r.1
lemma raw_signed_integer_natAbs (r : Bool × ℕ) : (rawSignedInteger r).natAbs=r.2:=by
  rcases r with ⟨b,a⟩
  cases b <;> simp [rawSignedInteger]
lemma raw_signed_integer_sign (r : Bool × ℕ) (h : rawSignedCanonical r) :
    decide (rawSignedInteger r<0)=r.1 := by
  rcases r with ⟨b,a⟩
  cases b
  · simp [rawSignedInteger]
  · have ha : a≠0:=h rfl
    change decide (-(a : ℤ)<0)=true
    exact decide_eq_true (neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero ha))
lemma raw_signed_integer_encode (r : Bool × ℕ) (h : rawSignedCanonical r) :
    encodeInt (rawSignedInteger r)=encodeRawSigned r := by
  simp only [encodeInt,encodeRawSigned,raw_signed_integer_natAbs,raw_signed_integer_sign r h]
lemma raw_signed_data_canonical (z : ℤ) : rawSignedCanonical (decide (z<0),z.natAbs) := by
  intro hz
  have hNeg : z<0:=of_decide_eq_true hz
  exact Int.natAbs_ne_zero.mpr hNeg.ne
lemma raw_rational_data_canonical (q : ℚ) :
    rawRationalCanonical ((decide (q.num<0),q.num.natAbs),q.den):=
  ⟨q.den_pos,q.reduced,raw_signed_data_canonical q.num⟩
def canonicalRawRationalValue (r : RawRational) (h : rawRationalCanonical r) : ℚ:=
  Rat.mk' (rawSignedInteger r.1) r.2 h.1.ne' (by rw [raw_signed_integer_natAbs];exact h.2.1)
lemma canonical_raw_rational_value_code (r : RawRational) (h : rawRationalCanonical r) :
    encodeRat (canonicalRawRationalValue r h)=encodeRawSigned r.1++encodeNat r.2 := by
  change encodeInt (rawSignedInteger r.1)++encodeNat r.2=_
  rw [raw_signed_integer_encode r.1 h.2.2]
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev FullRawGate:=ℕ × (ℕ × (ℕ × List RawRational))
def encFullRawRational : RawRational ↪ Word:=encPair (encPair encBool encNat) encNat
def encFullRawGate : FullRawGate ↪ Word:=
  encPair encNat (encPair encNat (encPair encNat (encList encFullRawRational)))
def fullRawVariable (i : ℕ) : FullRawGate:=(0,(i,(0,[])))
def fullRawConstant (cs : List RawRational) : FullRawGate:=(1,(0,(0,cs)))
def fullRawOperation (tag : ℕ) (ab : ℕ × ℕ) : FullRawGate:=(tag,(ab.1,(ab.2,[])))
def fullRawRationalWord (r : RawRational) : Word:=encodeRawSigned r.1++encodeNat r.2
def fullRawGateWord (g : FullRawGate) : Word:=
  encodeNat g.1++if g.1=0 then encodeNat g.2.1 else
    if g.1=1 then encodeList fullRawRationalWord g.2.2.2 else encodeNat g.2.1++encodeNat g.2.2.1
abbrev FullRawCircuit:=ℕ × (List FullRawGate × List ℕ)
def encFullRawCircuit : FullRawCircuit ↪ Word:=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
def fullRawCircuitWord (C : FullRawCircuit) : Word:=
  encodeNat C.1++encodeList fullRawGateWord C.2.1++encodeList encodeNat C.2.2
abbrev FullRawSample:=FullRawCircuit × List (Bool × ℕ)
def encFullRawSample : FullRawSample ↪ Word:=encPair encFullRawCircuit (encList (encPair encBool encNat))
def fullRawSampleWord (s : FullRawSample) : Word:=
  fullRawCircuitWord s.1++encodeList encodeRawSigned s.2

def decodeFullRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤4 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeFullRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeFullRawGateBody (tag,w))
def decodeFullRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeFullRawGate) (decoderList decodeNat))
def decodeFullRawSample : Word → Option (FullRawSample × Word):=
  decoderPair decodeFullRawCircuit (decoderList decodeSignedNat)
def fullRawSampleData (w : Word) : FullRawSample:=
  ((decodeFullRawSample w).getD (((0,([],[])),[]),[])).1
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_full_raw_rational_word :
    ComputableTidilyInPolyTime fullRawRationalWord encFullRawRational encBits:=by
  have hi:=id' (encIn:=encFullRawRational)
  exact bitsAppend (native_encodeRawSigned.comp hi.fst') (native_encodeNat.comp hi.snd')
lemma native_full_raw_gate_word :
    ComputableTidilyInPolyTime fullRawGateWord encFullRawGate encBits:=by
  have hi:=id' (encIn:=encFullRawGate)
  have hTag:=hi.fst'
  have hA:=native_encodeNat.comp hi.snd'.fst'
  have hB:=native_encodeNat.comp hi.snd'.snd'.fst'
  have hCS:=(native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.snd'.snd'.snd'
  exact bitsAppend (native_encodeNat.comp hTag)
    (ite_decide (decide_eq' hTag (const 0)) hA
      (ite_decide (decide_eq' hTag (const 1)) hCS (bitsAppend hA hB)))
lemma native_full_raw_circuit_word :
    ComputableTidilyInPolyTime fullRawCircuitWord encFullRawCircuit encBits:=by
  have hi:=id' (encIn:=encFullRawCircuit)
  exact bitsAppend (bitsAppend (native_encodeNat.comp hi.fst')
    ((native_encodeList encFullRawGate fullRawGateWord native_full_raw_gate_word).comp hi.snd'.fst'))
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd'.snd')
lemma native_full_raw_sample_word :
    ComputableTidilyInPolyTime fullRawSampleWord encFullRawSample encBits:=by
  have hi:=id' (encIn:=encFullRawSample)
  exact bitsAppend (native_full_raw_circuit_word.comp hi.fst')
    ((native_encodeList (encPair encBool encNat) encodeRawSigned native_encodeRawSigned).comp hi.snd')
lemma native_full_raw_variable :
    ComputableTidilyInPolyTime fullRawVariable encNat encFullRawGate:=
  (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const ([] : List RawRational))))
lemma native_full_raw_constant :
    ComputableTidilyInPolyTime fullRawConstant (encList encFullRawRational) encFullRawGate:=
  (const 1).prod ((const 0).prod ((const 0).prod (id' (encIn:=encList encFullRawRational))))
lemma native_full_raw_operation :
    ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ)=>fullRawOperation p.1 p.2)
      (encPair encNat (encPair encNat encNat)) encFullRawGate:=by
  have hi:=id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const ([] : List RawRational))))
lemma native_decode_full_raw_gate_body :
    ComputableTidilyInPolyTime decodeFullRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 4)) hOperation (const none)))
lemma native_decode_full_raw_gate :
    ComputableTidilyInPolyTime decodeFullRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_full_raw_gate_body
lemma native_decode_full_raw_circuit :
    ComputableTidilyInPolyTime decodeFullRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeFullRawGate native_decode_full_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
lemma native_decode_full_raw_sample :
    ComputableTidilyInPolyTime decodeFullRawSample encBits (encOption (encPair encFullRawSample encBits)):=
  native_decoderPair encFullRawCircuit (encList (encPair encBool encNat)) _ _ native_decode_full_raw_circuit
    (native_decoderList (encPair encBool encNat) decodeSignedNat native_decodeSignedNat)
lemma native_full_raw_sample_data : ComputableTidilyInPolyTime fullRawSampleData encBits encFullRawSample:=
  (optionGetDWithInput native_decode_full_raw_sample (const (((0,([],[])),[]),[]))).fst'
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationRest (w : Word) : Word :=
  if w.headD false then
    let characteristic := (decodeNat (w.drop 1)).getD (0,[])
    ((decoderList decodeNat characteristic.2).getD ([],[])).2
  else if (w.drop 1).headD false then
    ((decoderList decodeRawRational (w.drop 2)).getD ([],[])).2
  else w.drop 2
lemma native_coefficient_presentation_rest :
    ComputableTidilyInPolyTime coefficientPresentationRest encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hDrop1 := bitsDropWithInput hi (const (1 : ℕ))
  have hDrop2 := bitsDropWithInput hi (const (2 : ℕ))
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  have hCharacteristic := optionGetDWithInput (native_decodeNat.comp hDrop1) (const (0,[]))
  have hNatList := native_decoderList encNat decodeNat native_decodeNat
  have hFinite := (optionGetDWithInput (hNatList.comp hCharacteristic.snd') (const ([],[]))).snd'
  have hRatList := native_decoderList encFullRawRational decodeRawRational native_decodeRawRational
  have hNumber := (optionGetDWithInput (hRatList.comp hDrop2) (const ([],[]))).snd'
  have h := hHead.cond hFinite ((hHead.comp hDrop1).cond hNumber hDrop2)
  exact h
end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseTerm := List RawRational × List ℕ
abbrev RawSparseSystem := List (List RawSparseTerm)
def encRawSparseTerm : RawSparseTerm ↪ Word :=
  encPair (encList encFullRawRational) (encList encNat)
def encRawSparseSystem : RawSparseSystem ↪ Word := encList (encList encRawSparseTerm)
def decodeRawSparseTerm : Word → Option (RawSparseTerm × Word) :=
  decoderPair (decoderList decodeRawRational) (decoderList decodeNat)
def decodeRawSparseSystem : Word → Option ((ℕ × RawSparseSystem) × Word) :=
  decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
lemma native_decode_raw_sparse_term :
    ComputableTidilyInPolyTime decodeRawSparseTerm encBits
      (encOption (encPair encRawSparseTerm encBits)) :=
  native_decoderPair (encList encFullRawRational) (encList encNat) _ _
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    (native_decoderList encNat decodeNat native_decodeNat)
lemma native_decode_raw_sparse_system :
    ComputableTidilyInPolyTime decodeRawSparseSystem encBits
      (encOption (encPair (encPair encNat encRawSparseSystem) encBits)) :=
  native_decoderPair encNat encRawSparseSystem _ _ native_decodeNat
    (native_decoderList (encList encRawSparseTerm) _
      (native_decoderList encRawSparseTerm decodeRawSparseTerm native_decode_raw_sparse_term))
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawAffineBasis (r i : ℕ) : List ℕ :=
  (List.range r).map (fun j => if j=i then 1 else 0)
def rawAffineLinearTerm (r : ℕ) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawAffineBasis r p.2)
def rawAffineRow (r : ℕ) (cs : List RawRational) : List RawSparseTerm :=
  ([cs.headD ((false,0),1)],List.replicate r 0)::
    cs.tail.zipIdx.map (rawAffineLinearTerm r)
def rawAffineSparseSystem (x : ℕ × List (List RawRational)) : RawSparseSystem :=
  x.2.map (rawAffineRow x.1)
def encRawAffineSparseInput : (ℕ × List (List RawRational)) ↪ Word :=
  encPair encUnary (encList (encList encFullRawRational))
def rawSparseTermWord (t : RawSparseTerm) : Word :=
  encodeList fullRawRationalWord t.1++encodeList encodeNat t.2
def rawAffineSparseWord (x : ℕ × List (List RawRational)) : Word :=
  encodeNat x.1++encodeList (encodeList rawSparseTermWord) (rawAffineSparseSystem x)
lemma native_raw_affine_basis :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ => rawAffineBasis x.1 x.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hi := id' (encIn := encPair encUnary encUnary)
  have hTest : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => if p.2=p.1 then 1 else 0)
      (encPair encUnary encUnary) encNat :=
    ite_decide (decide_eq' (snd encUnary encUnary) (fst encUnary encUnary)) (const 1) (const 0)
  exact mapWith hTest hi.snd' (range.comp hi.fst')
lemma native_raw_affine_linear_term :
    ComputableTidilyInPolyTime (fun x : ℕ × (RawRational × ℕ) => rawAffineLinearTerm x.1 x.2)
      (encPair encUnary (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn := encPair encUnary (encPair encFullRawRational encUnary))
  exact (cons' hi.snd'.fst' (const [])).prod
    (native_raw_affine_basis.comp (hi.fst'.prod hi.snd'.snd'))
lemma native_raw_affine_row :
    ComputableTidilyInPolyTime (fun x : ℕ × List RawRational => rawAffineRow x.1 x.2)
      (encPair encUnary (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn := encPair encUnary (encList encFullRawRational))
  have hHead := (headD (encA := encFullRawRational) (encL := encList encFullRawRational)
    (((false,0),1) : RawRational)).comp hi.snd'
  have hTail := (tail (encA := encFullRawRational) (encL := encList encFullRawRational)).comp hi.snd'
  have hZip := (zipIdx encFullRawRational).comp hTail
  have hTerms := mapWith native_raw_affine_linear_term hi.fst' hZip
  have hZeros := replicate hi.fst' (const (encMid := encNat) (0 : ℕ))
  exact cons' ((cons' hHead (const [])).prod hZeros) hTerms
lemma native_raw_affine_sparse_system :
    ComputableTidilyInPolyTime rawAffineSparseSystem encRawAffineSparseInput encRawSparseSystem := by
  have hi := id' (encIn := encRawAffineSparseInput)
  exact mapWith native_raw_affine_row hi.fst' hi.snd'
lemma native_raw_sparse_term_word :
    ComputableTidilyInPolyTime rawSparseTermWord encRawSparseTerm encBits := by
  have hi := id' (encIn := encRawSparseTerm)
  exact bitsAppend
    ((native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.fst')
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd')
lemma native_raw_affine_sparse_word :
    ComputableTidilyInPolyTime rawAffineSparseWord encRawAffineSparseInput encBits := by
  have hArity := unary_to_binary.comp (fst encUnary (encList (encList encFullRawRational)))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hArity) (hSystem.comp native_raw_affine_sparse_system)
end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawTwoBasisData := (ℕ × ℕ) × (ℕ × ℕ)
def encRawTwoBasisData : RawTwoBasisData ↪ Word := encPair (encPair encNat encNat) (encPair encNat encNat)
def rawTwoBasisExponents (x : ℕ × RawTwoBasisData) : List ℕ :=
  (List.range x.1).map (fun v => (if v=x.2.1.1 then x.2.1.2 else 0)+
    (if v=x.2.2.1 then x.2.2.2 else 0))
lemma native_raw_two_basis_exponents :
    ComputableTidilyInPolyTime rawTwoBasisExponents
      (encPair encUnary encRawTwoBasisData) (encList encNat) := by
  have hi := id' (encIn:=encPair encRawTwoBasisData encUnary)
  have hV := unary_to_binary.comp hi.snd'
  have hFirst := ite_decide (decide_eq' hV hi.fst'.fst'.fst') hi.fst'.fst'.snd' (const 0)
  have hSecond := ite_decide (decide_eq' hV hi.fst'.snd'.fst') hi.fst'.snd'.snd' (const 0)
  have hTest := binary_add' hFirst hSecond
  have hj := id' (encIn:=encPair encUnary encRawTwoBasisData)
  exact mapWith hTest hj.snd' (range.comp hj.fst')
abbrev RawWeightedTermEnv := ℕ × ((ℕ × ℕ) × ℕ)
def encRawWeightedTermEnv : RawWeightedTermEnv ↪ Word :=
  encPair encUnary (encPair (encPair encNat encNat) encNat)
def rawWeightedBasisTerm (env : RawWeightedTermEnv) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawTwoBasisExponents (env.1,((env.2.1.1,p.2),(env.2.1.2,env.2.2))))
def rawWeightedBasisSparse (env : RawWeightedTermEnv) (cs : List RawRational) : List RawSparseTerm :=
  cs.zipIdx.map (rawWeightedBasisTerm env)
lemma native_raw_weighted_basis_term :
    ComputableTidilyInPolyTime
      (fun p : RawWeightedTermEnv × (RawRational × ℕ) => rawWeightedBasisTerm p.1 p.2)
      (encPair encRawWeightedTermEnv (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn:=encPair encRawWeightedTermEnv (encPair encFullRawRational encUnary))
  have hData := hi.fst'.fst'.prod
    ((hi.fst'.snd'.fst'.fst'.prod (unary_to_binary.comp hi.snd'.snd')).prod
      (hi.fst'.snd'.fst'.snd'.prod hi.fst'.snd'.snd'))
  exact (cons' hi.snd'.fst' (const [])).prod (native_raw_two_basis_exponents.comp hData)
lemma native_raw_weighted_basis_sparse :
    ComputableTidilyInPolyTime
      (fun p : RawWeightedTermEnv × List RawRational => rawWeightedBasisSparse p.1 p.2)
      (encPair encRawWeightedTermEnv (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn:=encPair encRawWeightedTermEnv (encList encFullRawRational))
  exact mapWith native_raw_weighted_basis_term hi.fst' ((zipIdx encFullRawRational).comp hi.snd')
end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawWeightedSparseInput := (ℕ × ℕ) × (List RawRational × (ℕ × ℕ))
def encRawWeightedSparseInput : RawWeightedSparseInput ↪ Word :=
  encPair (encPair encUnary encUnary) (encPair (encList encFullRawRational) (encPair encNat encNat))
def rawWeightedOutputSparse (x : RawWeightedSparseInput) : RawSparseSystem :=
  let m := x.1.1
  let r := x.1.2
  let cs := x.2.1
  let j := m+x.2.2.1
  let E := x.2.2.2
  (List.range m).map (fun k => [rawAffineLinearTerm (m+r) (((false,1),1),k)])++
    rawWeightedBasisSparse (m+r,((j,j),0)) cs::
      (List.range r).map (fun i => rawWeightedBasisSparse (m+r,((j,m+i),E)) cs)
lemma native_raw_weighted_output_row :
    ComputableTidilyInPolyTime
      (fun p : RawWeightedSparseInput × ℕ =>
        rawWeightedBasisSparse
          (p.1.1.1+p.1.1.2,((p.1.1.1+p.1.2.2.1,p.1.1.1+p.2),p.1.2.2.2)) p.1.2.1)
      (encPair encRawWeightedSparseInput encUnary) (encList encRawSparseTerm) := by
  have hi := id' (encIn:=encPair encRawWeightedSparseInput encUnary)
  have hM := hi.fst'.fst'.fst'
  have hR := hi.fst'.fst'.snd'
  have hN := unary_add.comp (hM.prod hR)
  have hMB := unary_to_binary.comp hM
  have hJ := binary_add' hMB hi.fst'.snd'.snd'.fst'
  have hI := binary_add' hMB (unary_to_binary.comp hi.snd')
  have hEnv := hN.prod ((hJ.prod hI).prod hi.fst'.snd'.snd'.snd')
  exact native_raw_weighted_basis_sparse.comp (hEnv.prod hi.fst'.snd'.fst')
lemma native_raw_weighted_output_sparse :
    ComputableTidilyInPolyTime rawWeightedOutputSparse encRawWeightedSparseInput encRawSparseSystem := by
  have hi := id' (encIn:=encRawWeightedSparseInput)
  have hM := hi.fst'.fst'
  have hR := hi.fst'.snd'
  have hN := unary_add.comp (hM.prod hR)
  have hMB := unary_to_binary.comp hM
  have hJ := binary_add' hMB hi.snd'.snd'.fst'
  have hOld : ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ => [rawAffineLinearTerm p.1 (((false,1),1),p.2)])
      (encPair encUnary encUnary) (encList encRawSparseTerm) := by
    have hj := id' (encIn:=encPair encUnary encUnary)
    have hOne : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ => (((false,1),1) : RawRational))
        (encPair encUnary encUnary) encFullRawRational := const _
    have hTerm := native_raw_affine_linear_term.comp (hj.fst'.prod (hOne.prod hj.snd'))
    exact cons' hTerm (const [])
  have hOriginal := mapWith hOld hN (range.comp hM)
  have hGEnv := hN.prod ((hJ.prod hJ).prod (const (encMid:=encNat) (0 : ℕ)))
  have hG := native_raw_weighted_basis_sparse.comp (hGEnv.prod hi.snd'.fst')
  have hWeights := mapWith native_raw_weighted_output_row hi (range.comp hR)
  exact listAppend' hOriginal (cons' hG hWeights)
def rawWeightedOutputSparseWord (x : RawWeightedSparseInput) : Word :=
  encodeNat (x.1.1+x.1.2)++encodeList (encodeList rawSparseTermWord) (rawWeightedOutputSparse x)
lemma native_raw_weighted_output_sparse_word :
    ComputableTidilyInPolyTime rawWeightedOutputSparseWord encRawWeightedSparseInput encBits := by
  have hi := id' (encIn:=encRawWeightedSparseInput)
  have hN := unary_to_binary.comp (unary_add.comp (hi.fst'.fst'.prod hi.fst'.snd'))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hN) (hSystem.comp native_raw_weighted_output_sparse)
end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawParametricProjectionInput := (ℕ×ℕ)×ℕ
def encRawParametricProjectionInput : RawParametricProjectionInput ↪ Word :=
  encPair (encPair encUnary encUnary) encNat
abbrev RawParametricProjectionTermInput := RawParametricProjectionInput×(ℕ×ℕ)
def encRawParametricProjectionTermInput : RawParametricProjectionTermInput ↪ Word :=
  encPair encRawParametricProjectionInput (encPair encUnary encUnary)
def rawParametricProjectionExponent (q : RawParametricProjectionTermInput×ℕ) : ℕ :=
  let m := q.1.1.1.1
  let n := q.1.1.1.2
  let B := q.1.1.2
  let i := q.1.2.1
  let j := q.1.2.2
  let v := q.2
  (if v=m then B^((m+n+2)*i+j+1) else 0)+
    (if j < m then (if v=j then 1 else 0) else (if v=m+1 then 1 else 0))+
    (if m < j then (if v=j+1 then 1 else 0) else 0)
def rawParametricProjectionTerm (q : RawParametricProjectionTermInput) : RawSparseTerm :=
  let m := q.1.1.1
  let n := q.1.1.2
  ([((false,1),1)],(List.range (m+n+2)).map (fun v => rawParametricProjectionExponent (q,v)))
lemma native_raw_parametric_projection_exponent :
    ComputableTidilyInPolyTime rawParametricProjectionExponent
      (encPair encRawParametricProjectionTermInput encUnary) encNat := by
  have hi := id' (encIn:=encPair encRawParametricProjectionTermInput encUnary)
  have hm := hi.fst'.fst'.fst'.fst'
  have hn := hi.fst'.fst'.fst'.snd'
  have hB := hi.fst'.fst'.snd'
  have hI := hi.fst'.snd'.fst'
  have hJ := hi.fst'.snd'.snd'
  have hV := unary_to_binary.comp hi.snd'
  have hM := unary_to_binary.comp hm
  have hJB := unary_to_binary.comp hJ
  have hDim := unary_add.comp ((unary_add.comp (hm.prod hn)).prod (const (2 : ℕ)))
  have hIdx := unary_add.comp
    ((unary_add.comp ((unary_mul.comp (hDim.prod hI)).prod hJ)).prod (const (1 : ℕ)))
  have hE := binary_pow' hB hIdx
  have hFirst := ite_decide (encB:=encNat) (decide_eq' hV hM) hE (const 0)
  have hMiddle := ite_decide (encB:=encNat) (binary_lt' hJB hM)
    (ite_decide (encB:=encNat) (decide_eq' hV hJB) (const 1) (const 0))
    (ite_decide (encB:=encNat) (decide_eq' hV (binary_add' hM (const 1))) (const 1) (const 0))
  have hLast := ite_decide (encB:=encNat) (binary_lt' hM hJB)
    (ite_decide (encB:=encNat) (decide_eq' hV (binary_add' hJB (const 1))) (const 1) (const 0)) (const 0)
  exact binary_add' (binary_add' hFirst hMiddle) hLast
lemma native_raw_parametric_projection_term :
    ComputableTidilyInPolyTime rawParametricProjectionTerm encRawParametricProjectionTermInput encRawSparseTerm := by
  have hi := id' (encIn:=encRawParametricProjectionTermInput)
  have hDim := unary_add.comp ((unary_add.comp (hi.fst'.fst'.fst'.prod hi.fst'.fst'.snd')).prod (const (2 : ℕ)))
  have hExponents := mapWith native_raw_parametric_projection_exponent hi (range.comp hDim)
  exact (const ([((false,1),1)] : List RawRational)).prod hExponents
def rawParametricProjectionRow (q : RawParametricProjectionInput×ℕ) : List RawSparseTerm :=
  (List.range (q.1.1.1+q.1.1.2+1)).map (fun j => rawParametricProjectionTerm (q.1,(q.2,j)))
lemma native_raw_parametric_projection_row :
    ComputableTidilyInPolyTime rawParametricProjectionRow
      (encPair encRawParametricProjectionInput encUnary) (encList encRawSparseTerm) := by
  have hi := id' (encIn:=encPair encRawParametricProjectionInput encUnary)
  have hCount := unary_add.comp ((unary_add.comp (hi.fst'.fst'.fst'.prod hi.fst'.fst'.snd')).prod (const (1 : ℕ)))
  have hj := id' (encIn:=encPair (encPair encRawParametricProjectionInput encUnary) encUnary)
  have hTerm := native_raw_parametric_projection_term.comp (hj.fst'.fst'.prod (hj.fst'.snd'.prod hj.snd'))
  exact mapWith hTerm hi (range.comp hCount)
def rawParametricProjectionSparse (q : RawParametricProjectionInput) : RawSparseSystem :=
  (List.range (q.1.2+2)).map (fun i => rawParametricProjectionRow (q,i))
lemma native_raw_parametric_projection_sparse :
    ComputableTidilyInPolyTime rawParametricProjectionSparse encRawParametricProjectionInput encRawSparseSystem := by
  have hi := id' (encIn:=encRawParametricProjectionInput)
  have hCount := unary_add.comp (hi.fst'.snd'.prod (const (2 : ℕ)))
  exact mapWith native_raw_parametric_projection_row hi (range.comp hCount)
def rawParametricProjectionSparseWord (q : RawParametricProjectionInput) : Word :=
  encodeNat (q.1.1+q.1.2+2)++encodeList (encodeList rawSparseTermWord) (rawParametricProjectionSparse q)
lemma native_raw_parametric_projection_sparse_word :
    ComputableTidilyInPolyTime rawParametricProjectionSparseWord encRawParametricProjectionInput encBits := by
  have hi := id' (encIn:=encRawParametricProjectionInput)
  have hDim := unary_to_binary.comp (unary_add.comp ((unary_add.comp (hi.fst'.fst'.prod hi.fst'.snd')).prod (const (2 : ℕ))))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hDim) (hSystem.comp native_raw_parametric_projection_sparse)
end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_53

section Component_54
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma foldl_add_mapped_sum {α R : Type} [AddMonoid R] (f : α → R) (l : List α) (x : R) :
    l.foldl (fun s a => s+f a) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
lemma variable_basis_product {n : ℕ} (j : Fin n) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then 1 else 0))=
      MvPolynomial.X j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma rational_affine_sparse_valid {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    validSparse .rational (rationalAffineSparse a b) := by
  intro terms hTerms term hTerm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hTerms
  rcases List.mem_cons.mp hTerm with rfl|hTerm
  · simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerm
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma rational_affine_sparse_polynomials {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ)
    (j : Fin m) :
    sparsePolynomials .rational (rationalAffineSparse a b)
      (Fin.cast (rational_affine_sparse_length a b).symm j)=
      MvPolynomial.C (b j)+∑ i : Fin n,MvPolynomial.C (a (j,i))*MvPolynomial.X i := by
  have hGet : (rationalAffineSparse a b)[Fin.cast (rational_affine_sparse_length a b).symm j]=
      ({coefficient := [b j],exponent := fun _ => 0} : SparseTerm n)::
        List.ofFn (fun i : Fin n =>
          ({coefficient := [a (j,i)],exponent := fun k => if k=i then 1 else 0} : SparseTerm n)) := by
    simp only [rationalAffineSparse,Fin.getElem_fin,List.getElem_ofFn]
    rfl
  unfold sparsePolynomials
  rw [hGet,foldl_add_mapped_sum]
  simp only [List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn,rational_scalar_eq_head,
    List.headD_cons,pow_zero,Finset.prod_const_one,mul_one,zero_add,Function.comp_def]
  change MvPolynomial.C (b j)+
    ∑ i : Fin n,MvPolynomial.C (a (j,i))*
      (∏ k : Fin n,(MvPolynomial.X k : MvPolynomial (Fin n) ℚ)^(if k=i then 1 else 0))=_
  simp only [variable_basis_product]
  rfl
end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_presentation_degree_pos (P : CoefficientPresentation) : 0<P.degree := by
  cases P with
  | rational => exact Nat.zero_lt_one
  | number f hf => exact Irreducible.natDegree_pos hf
  | finite p hp f hf =>
    letI : Fact p.Prime := ⟨hp⟩
    exact Irreducible.natDegree_pos hf
lemma valid_scalar_one (P : CoefficientPresentation) : P.ValidScalar [1] := by
  refine ⟨by have h := coefficient_presentation_degree_pos P; simp only [List.length_singleton]; omega,?_⟩
  cases P with
  | rational => trivial
  | number f hf => trivial
  | finite p hp f hf =>
    intro q hq
    have hq1 : q=1 := List.mem_singleton.mp hq
    subst q
    simp only [Rat.den_one,Rat.num_one]
    exact ⟨trivial,by norm_num,by exact_mod_cast hp.one_lt⟩
lemma scalar_one (P : CoefficientPresentation) : P.scalar [1]=1 := by
  simp [CoefficientPresentation.scalar]
end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma variable_basis_power_product_over {R : Type} [CommRing R] {n : ℕ} (j : Fin n) (k : ℕ) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) R)^(if i=j then k else 0))=
      MvPolynomial.X j^k := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma power_basis_sparse_polynomial_over (Q : CoefficientPresentation) {n : ℕ} (cs : List ℚ) (j : Fin n) :
    @Eq (MvPolynomial (Fin n) Q.Field)
      ((powerBasisSparse cs j).foldl (fun f term =>
      f+MvPolynomial.C (R:=Q.Field) (Q.scalar term.coefficient)*
        ∏ i : Fin n,MvPolynomial.X i^term.exponent i) 0)
      (
      ∑ k : Fin cs.length,MvPolynomial.C (Q.scalar [cs[k]])*MvPolynomial.X j^k.val) := by
  classical
  rw [foldl_add_mapped_sum]
  simp only [zero_add,powerBasisSparse,List.map_ofFn,List.sum_ofFn,
    ]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun q => MvPolynomial.C (Q.scalar [cs[k]])*q) (variable_basis_power_product_over j k.val)
lemma coefficient_parameter_sparse_polynomial_over (Q : CoefficientPresentation) (n : ℕ) (labels : List (List ℚ))
    (i : Fin (n+(labels.length+1))) :
    @Eq (MvPolynomial (Fin (n+1)) Q.Field)
      (sparsePolynomials Q (coefficientParameterSparse n labels)
      (Fin.cast (coefficient_parameter_sparse_length n labels).symm i))
      (
      Fin.addCases (fun k : Fin n => MvPolynomial.X k.castSucc)
        (fun k : Fin (labels.length+1) =>
          let cs := ((labels[k.val]?).getD [])
          ∑ r : Fin cs.length,MvPolynomial.C (Q.scalar [cs[r]])*MvPolynomial.X (Fin.last n)^r.val) i) := by
  classical
  have hGet : (coefficientParameterSparse n labels)[Fin.cast (coefficient_parameter_sparse_length n labels).symm i]=
      Fin.addCases
        (fun i : Fin n => [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
        (fun k : Fin (labels.length+1) => powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)) i := by
    simp only [coefficientParameterSparse,Fin.getElem_fin,Fin.val_cast,List.getElem_ofFn]
  unfold sparsePolynomials
  rw [hGet]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left,List.foldl_cons,List.foldl_nil,zero_add]
    change (MvPolynomial.C (Q.scalar [1]) : MvPolynomial (Fin (n+1)) Q.Field)*
      (∏ k : Fin (n+1),(MvPolynomial.X k : MvPolynomial (Fin (n+1)) Q.Field)^
        (if k=i.castSucc then 1 else 0))=(MvPolynomial.X i.castSucc : MvPolynomial (Fin (n+1)) Q.Field)
    rw [scalar_one,MvPolynomial.C_1,one_mul]
    simpa only [pow_one] using (variable_basis_power_product_over (R:=Q.Field) i.castSucc 1)
  · simp only [Fin.addCases_right]
    convert power_basis_sparse_polynomial_over Q ((labels[k.val]?).getD []) (Fin.last n) using 1 <;> rfl
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma variable_two_basis_power_product_over {R : Type} [CommRing R] {r : ℕ} (j i : Fin r) (k E : ℕ) :
    (∏ v : Fin r,(MvPolynomial.X v : MvPolynomial (Fin r) R)^
      ((if v=j then k else 0)+(if v=i then E else 0)))=
      MvPolynomial.X j^k*MvPolynomial.X i^E := by
  classical
  simp only [pow_add,Finset.prod_mul_distrib,variable_basis_power_product_over]
lemma weighted_power_basis_sparse_polynomial_over (Q : CoefficientPresentation) {r : ℕ} (cs : List ℚ) (j i : Fin r) (E : ℕ) :
    @Eq (MvPolynomial (Fin r) Q.Field)
      ((weightedPowerBasisSparse cs j i E).foldl
        (fun q t => q+MvPolynomial.C (R:=Q.Field) (Q.scalar t.coefficient)*
          ∏ v : Fin r,MvPolynomial.X v^t.exponent v) 0)
      ((∑ k : Fin cs.length,MvPolynomial.C (Q.scalar [cs[k]])*MvPolynomial.X j^k.val)*MvPolynomial.X i^E) := by
  classical
  rw [foldl_add_mapped_sum]
  simp only [zero_add,weightedPowerBasisSparse,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [variable_two_basis_power_product_over,mul_assoc]
lemma polynomial_coordinate_list_sum_over (Q : CoefficientPresentation)
    (f : Polynomial Q.Field) (cs : List ℚ)
    (hLength : cs.length=f.natDegree+1)
    (hCoefficients : ∀ k : Fin cs.length,Q.scalar [cs[k]]=f.coeff k.val)
    {r : ℕ} (j : Fin r) :
    (∑ k : Fin cs.length,
      MvPolynomial.C (Q.scalar [cs[k]])*MvPolynomial.X j^k.val)=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) f := by
  classical
  have hLeft : (∑ k : Fin cs.length,
      (MvPolynomial.C (Q.scalar [cs[k]]) : MvPolynomial (Fin r) Q.Field)*MvPolynomial.X j^k.val)=
      ∑ k : Fin cs.length,MvPolynomial.C (f.coeff k.val)*MvPolynomial.X j^k.val := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hCoefficients]
  rw [hLeft]
  have hSum := (Finset.sum_range (n:=cs.length)
    (fun k : ℕ => (MvPolynomial.C (f.coeff k) : MvPolynomial (Fin r) Q.Field)*MvPolynomial.X j^k)).symm
  rw [hSum,hLength]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_pow,Polynomial.eval₂_X]
end APSCounting893.Main
end Component_57

section Component_58
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def parametricProjectionTerm (m n E : ℕ) (j : Fin (m+(n+1))) : SparseTerm (m+(n+2)) :=
  let theta : Fin (m+(n+2)) := (0 : Fin (n+2)).natAdd m
  let t : Fin (m+(n+2)) := (1 : Fin (n+2)).natAdd m
  Fin.addCases
    (fun j : Fin m => ⟨[1],fun v => (if v=theta then E else 0)+(if v=j.castAdd (n+2) then 1 else 0)⟩)
    (Fin.cases
      ⟨[1],fun v => (if v=theta then E else 0)+(if v=t then 1 else 0)⟩
      (fun j : Fin n => ⟨[1],fun v => (if v=theta then E else 0)+(if v=t then 1 else 0)+
        (if v=j.succ.succ.natAdd m then 1 else 0)⟩)) j
def parametricProjectionSparse (m n B : ℕ) : SparseSystem (m+(n+2)) :=
  List.ofFn (fun i : Fin (n+2) => List.ofFn (fun j : Fin (m+(n+1)) =>
    parametricProjectionTerm m n (B^(finProdFinEquiv (i,j.succ)).val) j))
lemma parametric_projection_sparse_length (m n B : ℕ) :
    (parametricProjectionSparse m n B).length=n+2 := by simp [parametricProjectionSparse]
lemma parametric_projection_term_valid (P : CoefficientPresentation) (m n E : ℕ) (j : Fin (m+(n+1))) :
    P.ValidScalar (parametricProjectionTerm m n E j).coefficient := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [parametricProjectionTerm] using valid_scalar_one P
  · refine Fin.cases ?_ (fun j => ?_) j <;> simpa [parametricProjectionTerm] using valid_scalar_one P
lemma parametric_projection_sparse_valid (P : CoefficientPresentation) (m n B : ℕ) :
    validSparse P (parametricProjectionSparse m n B) := by
  intro row hr term ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  exact parametric_projection_term_valid P m n _ j
noncomputable def exposedAugmentationCoordinates {K : Type} [CommRing K] (m n : ℕ) :
    Fin (m+(n+1)) → MvPolynomial (Fin (m+(n+2))) K :=
  Fin.addCases (fun j => MvPolynomial.X (j.castAdd (n+2)))
    (Fin.cases (MvPolynomial.X ((1 : Fin (n+2)).natAdd m))
      (fun j => MvPolynomial.X ((1 : Fin (n+2)).natAdd m)*MvPolynomial.X (j.succ.succ.natAdd m)))
lemma parametric_projection_term_polynomial (P : CoefficientPresentation) (m n E : ℕ) (j : Fin (m+(n+1))) :
    MvPolynomial.C (P.scalar (parametricProjectionTerm m n E j).coefficient)*
      (∏ v : Fin (m+(n+2)),MvPolynomial.X v^(parametricProjectionTerm m n E j).exponent v)=
        (MvPolynomial.X ((0 : Fin (n+2)).natAdd m))^E*exposedAugmentationCoordinates (K:=P.Field) m n j := by
  classical
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [parametricProjectionTerm,Fin.addCases_left,scalar_one,map_one,one_mul,
      variable_two_basis_power_product_over,pow_one,exposedAugmentationCoordinates]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [parametricProjectionTerm,Fin.addCases_right,Fin.cases_zero,scalar_one,
        map_one,one_mul,variable_two_basis_power_product_over,pow_one,exposedAugmentationCoordinates]
    · simp only [parametricProjectionTerm,Fin.addCases_right,Fin.cases_succ,scalar_one,
        map_one,one_mul,pow_add,Finset.prod_mul_distrib,
        variable_basis_power_product_over,pow_one,exposedAugmentationCoordinates]
      ring
lemma parametric_projection_sparse_polynomial (P : CoefficientPresentation) (m n B : ℕ) (i : Fin (n+2)) :
    sparsePolynomials P (parametricProjectionSparse m n B)
      (Fin.cast (parametric_projection_sparse_length m n B).symm i)=
      ∑ j : Fin (m+(n+1)),(MvPolynomial.X ((0 : Fin (n+2)).natAdd m))^(B^(finProdFinEquiv (i,j.succ)).val)*
        exposedAugmentationCoordinates (K:=P.Field) m n j := by
  classical
  simp only [sparsePolynomials,parametricProjectionSparse,Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,
    foldl_add_mapped_sum,List.map_ofFn,List.sum_ofFn,zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  exact parametric_projection_term_polynomial P m n _ j
end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
namespace APSCounting893.Main
def circuitGateReferencesBelow {n : ℕ} (bound : ℕ) : ArithmeticGate n → Prop
  | .add a b | .sub a b | .mul a b | .div a b=>a < bound ∧ b < bound
  | _=>True
def circuitGateNoDivision {n : ℕ} : ArithmeticGate n → Prop
  | .div _ _=>False
  | _=>True
lemma division_free_gate_polynomial_value {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n)
    (hBound : circuitGateReferencesBelow prior.length g) (hNoDiv : circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ v,gateValue P prior g=some v ∧ ∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  cases g with
  | «variable» i => exact ⟨_,rfl,MvPolynomial.X i,rfl⟩
  | constant cs => exact ⟨_,rfl,MvPolynomial.C (P.scalar cs),rfl⟩
  | add a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]+prior[b],?_,pa+pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_add,hpa,hpb]
  | sub a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]-prior[b],?_,pa-pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_sub,hpa,hpb]
  | mul a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]*prior[b],?_,pa*pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_mul,hpa,hpb]
  | div a b => cases hNoDiv
end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
namespace APSCounting893.Main
def rationalEncodingData (q : ℚ) : RawRational:=((decide (q.num < 0),q.num.natAbs),q.den)
def ArithmeticGate.fullRaw {n : ℕ} : ArithmeticGate n → FullRawGate
  | .variable i=>fullRawVariable i.val
  | .constant cs=>fullRawConstant (cs.map rationalEncodingData)
  | .add a b=>fullRawOperation 2 (a,b)
  | .sub a b=>fullRawOperation 3 (a,b)
  | .mul a b=>fullRawOperation 4 (a,b)
  | .div a b=>fullRawOperation 5 (a,b)
def ArithmeticCircuit.fullRaw {n : ℕ} (C : ArithmeticCircuit n) : FullRawCircuit:=
  (n,(C.gates.map ArithmeticGate.fullRaw,C.outputs))
lemma full_raw_gate_word_typed {n : ℕ} (g : ArithmeticGate n) :
    fullRawGateWord g.fullRaw=g.encode := by
  cases g <;> simp [ArithmeticGate.fullRaw,fullRawGateWord,fullRawVariable,fullRawConstant,
    fullRawOperation,ArithmeticGate.encode,encodeList,List.flatMap_map,Function.comp_def,
    fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
  rename_i cs
  apply congrArg (fun f : ℚ → Word=>cs.flatMap f)
  funext q
  simp [encodeRat,encodeInt]
lemma full_raw_circuit_word_typed {n : ℕ} (C : ArithmeticCircuit n) :
    fullRawCircuitWord C.fullRaw=C.encode := by
  have hFunction : (fun g : ArithmeticGate n=>fullRawGateWord g.fullRaw)=ArithmeticGate.encode:=
    funext full_raw_gate_word_typed
  simp only [fullRawCircuitWord,ArithmeticCircuit.fullRaw,ArithmeticCircuit.encode,encodeList,
    List.length_map,List.flatMap_map,hFunction]
lemma decode_full_raw_gate_code {n : ℕ} (g : ArithmeticGate n) (hNoDiv : circuitGateNoDivision g)
    (rest : Word) :
    decodeFullRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderWith,decoderPair]
  | div a b => cases hNoDiv
lemma decode_full_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) (rest : Word) :
    decodeFullRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeFullRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeFullRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_full_raw_gate_code g (hNoDiv g hg) tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeFullRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeFullRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decode_nat_list_code (xs : List ℕ) (rest : Word) :
    decoderList decodeNat (encodeList encodeNat xs++rest)=some (xs,rest) := by
  have h := decoderList_mapped_code decodeNat encodeNat id xs
    (fun a _ tail => decodeNat_code a tail) (fun a _ => by simp [encodeNat]) rest
  simpa only [List.map_id] using h
lemma decode_full_rational_list_code (xs : List ℚ) (rest : Word) :
    decoderList decodeRawRational (encodeList encodeRat xs++rest)=
      some (xs.map rationalEncodingData,rest) := by
  apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData xs
  · intro q _ tail
    exact decodeRawRational_encodeRat q tail
  · intro q _
    have hn : 0 < (encodeNat q.den).length := by simp [encodeNat]
    simp only [encodeRat,List.length_append]
    omega
lemma coefficient_presentation_rest_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationRest (P.encode++rest)=rest := by
  cases P with
  | rational =>
    simp [CoefficientPresentation.encode,coefficientPresentationRest]
  | number f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,Bool.false_eq_true,if_false,List.drop_succ_cons,
      List.drop_zero,if_true,List.append_assoc]
    rw [decode_full_rational_list_code]
    rfl
  | finite p hp f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,if_true,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
    rfl
end APSCounting893.Main
end Component_61

section Component_62
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def sparseTermWord {n : ℕ} (t : SparseTerm n) : Word :=
  encodeList encodeRat t.coefficient++encodeList encodeNat (List.ofFn t.exponent)
def rawSparseTermOfTyped {n : ℕ} (t : SparseTerm n) : RawSparseTerm :=
  (t.coefficient.map rationalEncodingData,List.ofFn t.exponent)
def rawSparseSystemOfTyped {n : ℕ} (S : SparseSystem n) : RawSparseSystem :=
  S.map (List.map rawSparseTermOfTyped)
lemma encode_list_length_pos {α : Type} (f : α → Word) (xs : List α) :
    0 < (encodeList f xs).length := by
  have h : 0 < (encodeNat xs.length).length := by simp [encodeNat]
  simp only [encodeList,List.length_append]
  omega
lemma decode_raw_sparse_term_code {n : ℕ} (t : SparseTerm n) (rest : Word) :
    decodeRawSparseTerm (sparseTermWord t++rest)=some (rawSparseTermOfTyped t,rest) := by
  simp only [decodeRawSparseTerm,sparseTermWord,decoderPair,decoderBind,List.append_assoc,
    decode_full_rational_list_code,Option.elim_some,decode_nat_list_code]
  rfl
lemma decode_raw_sparse_output_code {n : ℕ} (terms : List (SparseTerm n)) (rest : Word) :
    decoderList decodeRawSparseTerm (encodeList sparseTermWord terms++rest)=
      some (terms.map rawSparseTermOfTyped,rest) := by
  apply decoderList_mapped_code decodeRawSparseTerm sparseTermWord rawSparseTermOfTyped terms
  · intro t _ tail
    exact decode_raw_sparse_term_code t tail
  · intro t _
    have h := encode_list_length_pos encodeRat t.coefficient
    simp only [sparseTermWord,List.length_append]
    omega
lemma decode_raw_sparse_system_code {n : ℕ} (S : SparseSystem n) (rest : Word) :
    decodeRawSparseSystem (encodeSparse S++rest)=some ((n,rawSparseSystemOfTyped S),rest) := by
  have hAll : decoderList (decoderList decodeRawSparseTerm)
      (encodeList (encodeList sparseTermWord) S++rest)=some (rawSparseSystemOfTyped S,rest) := by
    apply decoderList_mapped_code _ (encodeList sparseTermWord) (List.map rawSparseTermOfTyped) S
    · intro terms _ tail
      exact decode_raw_sparse_output_code terms tail
    · intro terms _
      exact encode_list_length_pos _ _
  change decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
    ((encodeNat n++encodeList (encodeList sparseTermWord) S)++rest)=_
  simp only [decoderPair,decoderBind,List.append_assoc,decodeNat_code,Option.elim_some]
  rw [hAll]
  rfl
end APSCounting893.Main
end Component_62

section Component_63
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma zip_idx_of_fn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx=List.ofFn (fun i : Fin n => (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp
lemma raw_affine_basis_typed {r : ℕ} (i : Fin r) :
    rawAffineBasis r i.val=List.ofFn (fun k : Fin r => if k=i then 1 else 0) := by
  apply List.ext_getElem
  · simp [rawAffineBasis]
  · intro k hk hk'
    simp [rawAffineBasis,Fin.ext_iff]
lemma raw_affine_linear_term_typed {r : ℕ} (a : ℚ) (i : Fin r) :
    rawAffineLinearTerm r (rationalEncodingData a,i.val)=
      rawSparseTermOfTyped
        ({coefficient := [a],exponent := fun k : Fin r => if k=i then 1 else 0} : SparseTerm r) := by
  simp only [rawAffineLinearTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_affine_basis_typed]
lemma raw_affine_row_typed {r : ℕ} (a : Fin r → ℚ) (b : ℚ) :
    rawAffineRow r (rationalEncodingData b::List.ofFn (fun i => rationalEncodingData (a i)))=
      (({coefficient := [b],exponent := fun _ => 0} : SparseTerm r)::
        List.ofFn (fun i : Fin r =>
          ({coefficient := [a i],exponent := fun k => if k=i then 1 else 0} : SparseTerm r))).map
            rawSparseTermOfTyped := by
  simp only [rawAffineRow,List.headD_cons,List.tail_cons,zip_idx_of_fn,List.map_cons,
    List.map_ofFn,Function.comp_def,raw_affine_linear_term_typed,rawSparseTermOfTyped,
    List.map_nil,List.ofFn_const]
lemma raw_affine_sparse_system_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseSystem (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      rawSparseSystemOfTyped (rationalAffineSparse a b) := by
  simp only [rawAffineSparseSystem,rawSparseSystemOfTyped,rationalAffineSparse,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact raw_affine_row_typed (fun i => a (j,i)) (b j)
lemma full_raw_rational_word_typed (q : ℚ) :
    fullRawRationalWord (rationalEncodingData q)=encodeRat q := by
  simp [fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
lemma raw_sparse_term_word_typed {n : ℕ} (t : SparseTerm n) :
    rawSparseTermWord (rawSparseTermOfTyped t)=sparseTermWord t := by
  simp only [rawSparseTermWord,rawSparseTermOfTyped,sparseTermWord,encodeList,
    List.length_map,List.flatMap_map,Function.comp_def,full_raw_rational_word_typed]
lemma raw_affine_sparse_word_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseWord (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      encodeSparse (rationalAffineSparse a b) := by
  unfold rawAffineSparseWord
  rw [raw_affine_sparse_system_typed]
  simp only [encodeSparse,rawSparseSystemOfTyped,encodeList,List.length_map,
    List.flatMap_map,Function.comp_def,raw_sparse_term_word_typed]
  rfl
end APSCounting893.Main
end Component_63

section Component_64
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawPowerBasisExponents (n k : ℕ) : List ℕ :=
  (List.range (n+1)).map (fun i => if i=n then k else 0)
def rawPowerBasisTerm (n : ℕ) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawPowerBasisExponents n p.2)
def rawPowerBasisSparse (n : ℕ) (cs : List RawRational) : List RawSparseTerm :=
  cs.zipIdx.map (rawPowerBasisTerm n)
def rawCoefficientParameterSparse (x : ℕ × List (List RawRational)) : RawSparseSystem :=
  (List.range x.1).map (fun i =>
    [rawAffineLinearTerm (x.1+1) (((false,1),1),i)])++
    (x.2++[[]]).map (rawPowerBasisSparse x.1)
def encRawCoefficientParameters : (ℕ × List (List RawRational)) ↪ Word :=
  encPair encUnary (encList (encList encFullRawRational))
lemma native_raw_power_basis_exponents :
    ComputableTidilyInPolyTime (fun p : ℕ × ℕ => rawPowerBasisExponents p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hi := id' (encIn := encPair encUnary encUnary)
  have hTest : ComputableTidilyInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => if p.2=p.1.1 then p.1.2 else 0)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    ite_decide
      (decide_eq' (snd (encPair encUnary encUnary) encUnary)
        (fst encUnary encUnary |>.comp (fst (encPair encUnary encUnary) encUnary)))
      (unary_to_binary.comp (snd encUnary encUnary |>.comp (fst (encPair encUnary encUnary) encUnary)))
      (const 0)
  have hRange := range.comp (unary_add.comp (hi.fst'.prod (const (1 : ℕ))))
  exact mapWith hTest hi hRange
lemma native_raw_power_basis_term :
    ComputableTidilyInPolyTime
      (fun p : ℕ × (RawRational × ℕ) => rawPowerBasisTerm p.1 p.2)
      (encPair encUnary (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn := encPair encUnary (encPair encFullRawRational encUnary))
  exact (cons' hi.snd'.fst' (const [])).prod
    (native_raw_power_basis_exponents.comp (hi.fst'.prod hi.snd'.snd'))
lemma native_raw_power_basis_sparse :
    ComputableTidilyInPolyTime (fun p : ℕ × List RawRational => rawPowerBasisSparse p.1 p.2)
      (encPair encUnary (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn := encPair encUnary (encList encFullRawRational))
  exact mapWith native_raw_power_basis_term hi.fst'
    ((zipIdx encFullRawRational).comp hi.snd')
lemma native_raw_coefficient_parameter_sparse :
    ComputableTidilyInPolyTime rawCoefficientParameterSparse encRawCoefficientParameters encRawSparseSystem := by
  have hi := id' (encIn := encRawCoefficientParameters)
  have hN := hi.fst'
  have hSucc := unary_add.comp (hN.prod (const (1 : ℕ)))
  have hOld : ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ => [rawAffineLinearTerm p.1 (((false,1),1),p.2)])
      (encPair encUnary encUnary) (encList encRawSparseTerm) := by
    have hj := id' (encIn := encPair encUnary encUnary)
    have hOne : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ => (((false,1),1) : RawRational))
        (encPair encUnary encUnary) encFullRawRational := const _
    have hTerm := native_raw_affine_linear_term.comp (hj.fst'.prod (hOne.prod hj.snd'))
    exact cons' hTerm (const [])
  have hInputs := mapWith hOld hSucc (range.comp hN)
  have hLabels := listAppend' hi.snd' (const [[]])
  have hParameters := mapWith native_raw_power_basis_sparse hN hLabels
  exact listAppend' hInputs hParameters
end APSCounting893.Main
end Component_64

section Component_65
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_power_basis_exponents_typed (n k : ℕ) :
    rawPowerBasisExponents n k=List.ofFn
      (fun i : Fin (n+1) => if i=Fin.last n then k else 0) := by
  apply List.ext_getElem
  · simp [rawPowerBasisExponents]
  · intro i hi hi'
    simp only [rawPowerBasisExponents,List.getElem_map,List.getElem_range,List.getElem_ofFn,
      Fin.ext_iff,Fin.val_last,Fin.val_mk]
lemma raw_power_basis_sparse_typed (n : ℕ) (cs : List ℚ) :
    rawPowerBasisSparse n (cs.map rationalEncodingData)=
      (powerBasisSparse cs (Fin.last n)).map rawSparseTermOfTyped := by
  have hCs : cs.map rationalEncodingData=List.ofFn
      (fun k : Fin cs.length => rationalEncodingData cs[k]) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_ofFn,Fin.getElem_fin]
  rw [hCs]
  simp only [rawPowerBasisSparse,zip_idx_of_fn,List.map_ofFn,powerBasisSparse,Function.comp_def]
  apply congrArg List.ofFn
  funext k
  simp only [rawPowerBasisTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_power_basis_exponents_typed]
lemma range_map_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f=List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp
lemma labels_with_default_ofFn (labels : List (List ℚ)) :
    labels++[[]]=List.ofFn (fun k : Fin (labels.length+1) => (labels[k.val]?).getD []) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn,Fin.val_mk]
    by_cases h : i<labels.length
    · simp [List.getElem_append_left h,List.getElem?_eq_getElem h]
    · have he : i=labels.length := by simpa using Nat.eq_of_lt_succ_of_not_lt (by simpa using hi') h
      subst i
      simp
lemma raw_coefficient_parameter_sparse_typed (n : ℕ) (labels : List (List ℚ)) :
    rawCoefficientParameterSparse (n,labels.map (List.map rationalEncodingData))=
      rawSparseSystemOfTyped (coefficientParameterSparse n labels) := by
  have hDefault : labels.map (List.map rationalEncodingData)++[[]]=
      (labels++[[]]).map (List.map rationalEncodingData) := by simp
  simp only [rawCoefficientParameterSparse,hDefault,List.map_map,Function.comp_def,
    raw_power_basis_sparse_typed]
  rw [range_map_eq_ofFn,labels_with_default_ofFn,List.map_ofFn]
  have hSplit {α : Type} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
      List.ofFn (Fin.addCases f g)=List.ofFn f++List.ofFn g := by
    exact List.ofFn_fin_append f g
  simp only [rawSparseSystemOfTyped,coefficientParameterSparse,hSplit,List.map_append,List.map_ofFn]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext i
    exact congrArg (fun t => [t]) (raw_affine_linear_term_typed (r:=n+1) (1 : ℚ) i.castSucc)
  · apply congrArg List.ofFn
    funext k
    rfl
end APSCounting893.Main
end Component_65

section Component_66
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma raw_parametric_projection_term_typed (m n B : ℕ) (i : Fin (n+2)) (j : Fin (m+(n+1))) :
    rawParametricProjectionTerm (((m,n),B),(i.val,j.val))=
      rawSparseTermOfTyped (parametricProjectionTerm m n (B^(finProdFinEquiv (i,j.succ)).val) j) := by
  have hE : (m+n+2)*i.val+j.val+1=(finProdFinEquiv (i,j.succ)).val := by
    change (m+n+2)*i.val+j.val+1=(j.val+1)+(m+(n+1)+1)*i.val
    have hSize : m+(n+1)+1=m+n+2 := by omega
    rw [hSize]
    omega
  have hExp (v : Fin (m+(n+2))) :
      rawParametricProjectionExponent ((((m,n),B),(i.val,j.val)),v.val)=
        (parametricProjectionTerm m n (B^(finProdFinEquiv (i,j.succ)).val) j).exponent v := by
    dsimp only [rawParametricProjectionExponent]
    rw [hE]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hNot : ¬m < j.val := by omega
      simp [parametricProjectionTerm,Fin.ext_iff,j.isLt,hNot]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [parametricProjectionTerm,Fin.ext_iff]
      · have hFirst : ¬m+(j.val+1) < m := by omega
        have hLast : m < m+(j.val+1) := by omega
        simp [parametricProjectionTerm,Fin.ext_iff,hFirst,hLast,Nat.add_assoc]
  have hCoeff : (parametricProjectionTerm m n (B^(finProdFinEquiv (i,j.succ)).val) j).coefficient=[1] := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [parametricProjectionTerm]
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [parametricProjectionTerm]
  apply Prod.ext
  · change [((false,1),1)]=List.map rationalEncodingData
      (parametricProjectionTerm m n (B^(finProdFinEquiv (i,j.succ)).val) j).coefficient
    rw [hCoeff]
    rfl
  · apply List.ext_getElem
    · simp [rawParametricProjectionTerm,rawSparseTermOfTyped]
    · intro v hv hv'
      have hvBound : v < m+(n+2) := by
        simpa only [rawSparseTermOfTyped,List.length_ofFn] using hv'
      simpa only [rawParametricProjectionTerm,rawSparseTermOfTyped,List.getElem_map,List.getElem_range,
        List.getElem_ofFn] using hExp ⟨v,hvBound⟩
lemma raw_parametric_projection_sparse_typed (m n B : ℕ) :
    rawParametricProjectionSparse ((m,n),B)=rawSparseSystemOfTyped (parametricProjectionSparse m n B) := by
  simp only [rawParametricProjectionSparse,rawParametricProjectionRow,range_map_eq_ofFn,
    rawSparseSystemOfTyped,parametricProjectionSparse,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact raw_parametric_projection_term_typed m n B i j
lemma raw_parametric_projection_sparse_word_typed (m n B : ℕ) :
    rawParametricProjectionSparseWord ((m,n),B)=encodeSparse (parametricProjectionSparse m n B) := by
  unfold rawParametricProjectionSparseWord
  rw [raw_parametric_projection_sparse_typed]
  simp only [encodeSparse,rawSparseSystemOfTyped,encodeList,List.length_map,List.flatMap_map,
    Function.comp_def,raw_sparse_term_word_typed]
  rfl
end APSCounting893.Main
end Component_66

section Component_67
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_67

section Component_68
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_68

section Component_69
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def gateListPolynomials (P : CoefficientPresentation) {n : ℕ}
    (gs : List (ArithmeticGate n)) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  gs.foldl (polynomialCircuitStep P) (some [])
lemma gate_list_append_value {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (g : ArithmeticGate n)
    (values : List (MvPolynomial (Fin n) P.Field)) (v : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hGate : polynomialGateValue P values g=some v) :
    gateListPolynomials P (gs++[g])=some (values++[v]) := by
  simp only [gateListPolynomials,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
  rw [hRun]
  simp [polynomialCircuitStep,hGate]
lemma gate_list_append_mul {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.mul a b])=some (values++[x*y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_add {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.add a b])=some (values++[x+y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_constant {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (cs : List ℚ) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.constant cs])=some (values++[MvPolynomial.C (P.scalar cs)]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma gate_list_append_variable {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (i : Fin n) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.variable i])=some (values++[MvPolynomial.X i]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma prefix_get_some {α : Type} {xs ys : List α} (h : xs <+: ys)
    {i : ℕ} {v : α} (hi : xs[i]?=some v) : ys[i]?=some v := by
  obtain ⟨tail,rfl⟩ := h
  have hBound : i < xs.length := List.getElem?_eq_some_iff.mp hi |>.1
  rw [List.getElem?_append_left hBound]
  exact hi
lemma append_lookup_last {α : Type} (xs : List α) (v : α) :
    (xs++[v])[xs.length]?=some v := by simp
lemma valid_circuit_of_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (outputs : List ℕ)
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values)
    (hNoDiv : ∀ g∈gs, match g with | .div _ _ => False | _ => True)
    (hScalar : ∀ g∈gs, match g with | .constant cs => P.ValidScalar cs | _ => True)
    (hOutput : ∀ o∈outputs, ∃ v, values[o]?=some v) :
    ValidCircuit P ⟨gs,outputs⟩ := by
  classical
  have hFraction := polynomialCircuitValues_fraction P (⟨gs,outputs⟩ : ArithmeticCircuit n) hNoDiv
  change circuitValues P ⟨gs,outputs⟩=(gateListPolynomials P gs).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  refine ⟨hScalar,_,hFraction,?_⟩
  intro o ho
  obtain ⟨v,hv⟩ := hOutput o ho
  exact ⟨_,v,by simpa only [List.getElem?_map,hv,Option.map_some],rfl⟩
end APSCounting893.Main
end Component_69

section Component_70
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma appended_shift_lookup {α : Type} (xs ys : List α) (a : ℕ) :
    (xs++ys)[xs.length+a]?=ys[a]? := by
  rw [List.getElem?_append_right (by omega)]
  simp
lemma polynomial_gate_value_substitute_inputs {n r : ℕ} (P : CoefficientPresentation)
    (U : Fin n → MvPolynomial (Fin r) P.Field)
    (base : List (MvPolynomial (Fin r) P.Field))
    (prior : List (MvPolynomial (Fin n) P.Field)) (inputs : List ℕ) (zeroWire : ℕ)
    (hZero : base[zeroWire]?=some 0)
    (hInputs : ∀ i : Fin n,base[inputs[i.val]?.getD 0]?=some (U i))
    (g : ArithmeticGate n) :
    polynomialGateValue P (base++prior.map (MvPolynomial.eval₂Hom MvPolynomial.C U))
      (g.substituteInputWires base.length zeroWire inputs)=
      (polynomialGateValue P prior g).map (MvPolynomial.eval₂Hom MvPolynomial.C U) := by
  have hZ : (base++prior.map (MvPolynomial.eval₂Hom MvPolynomial.C U))[zeroWire]?=some 0 :=
    prefix_get_some ⟨_,rfl⟩ hZero
  cases g with
  | «variable» i =>
    have hI : (base++prior.map (MvPolynomial.eval₂Hom MvPolynomial.C U))[inputs[i.val]?.getD 0]?=some (U i) := prefix_get_some ⟨_,rfl⟩ (hInputs i)
    simp only [ArithmeticGate.substituteInputWires,polynomialGateValue,hI,hZ,Option.map_some]
    simp
  | constant cs => simp [ArithmeticGate.substituteInputWires,polynomialGateValue]
  | div a b => rfl
  | add a b | sub a b | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [ArithmeticGate.substituteInputWires,polynomialGateValue,appended_shift_lookup,
        List.getElem?_map,ha,hb,map_add,map_sub,map_mul]
lemma polynomial_step_substitute_inputs {n r : ℕ} (P : CoefficientPresentation)
    (U : Fin n → MvPolynomial (Fin r) P.Field)
    (base : List (MvPolynomial (Fin r) P.Field))
    (prior : Option (List (MvPolynomial (Fin n) P.Field))) (inputs : List ℕ) (zeroWire : ℕ)
    (hZero : base[zeroWire]?=some 0)
    (hInputs : ∀ i : Fin n,base[inputs[i.val]?.getD 0]?=some (U i))
    (g : ArithmeticGate n) :
    polynomialCircuitStep P
      (prior.map (fun ps => base++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)))
      (g.substituteInputWires base.length zeroWire inputs)=
      (polynomialCircuitStep P prior g).map
        (fun ps => base++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)) := by
  cases prior with
  | none => rfl
  | some values =>
    change (polynomialGateValue P (base++values.map (MvPolynomial.eval₂Hom MvPolynomial.C U))
      (g.substituteInputWires base.length zeroWire inputs)).bind
        (fun value => some ((base++values.map (MvPolynomial.eval₂Hom MvPolynomial.C U))++[value]))=_
    rw [polynomial_gate_value_substitute_inputs P U base values inputs zeroWire hZero hInputs]
    cases hValue : polynomialGateValue P values g <;>
      simp [polynomialCircuitStep,hValue,List.map_append,List.append_assoc]
lemma gate_list_substitute_inputs {n r : ℕ} (P : CoefficientPresentation)
    (U : Fin n → MvPolynomial (Fin r) P.Field)
    (base : List (ArithmeticGate r)) (values : List (MvPolynomial (Fin r) P.Field))
    (hBase : gateListPolynomials P base=some values) (hLen : values.length=base.length)
    (inputs : List ℕ) (zeroWire : ℕ)
    (hZero : values[zeroWire]?=some 0)
    (hInputs : ∀ i : Fin n,values[inputs[i.val]?.getD 0]?=some (U i))
    (gs : List (ArithmeticGate n)) :
    gateListPolynomials P (base++gs.map (ArithmeticGate.substituteInputWires base.length zeroWire inputs))=
      (gateListPolynomials P gs).map
        (fun ps => values++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)) := by
  have hFold (xs : List (ArithmeticGate n)) (prior : Option (List (MvPolynomial (Fin n) P.Field))) :
      (xs.map (ArithmeticGate.substituteInputWires values.length zeroWire inputs)).foldl
        (polynomialCircuitStep P)
        (prior.map (fun ps => values++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)))=
      (xs.foldl (polynomialCircuitStep P) prior).map
        (fun ps => values++ps.map (MvPolynomial.eval₂Hom MvPolynomial.C U)) := by
    induction xs generalizing prior with
    | nil => rfl
    | cons g xs ih =>
      simp only [List.map_cons,List.foldl_cons,
        polynomial_step_substitute_inputs P U values prior inputs zeroWire hZero hInputs g]
      exact ih _
  change (base++gs.map _).foldl (polynomialCircuitStep P) (some [])=_
  rw [List.foldl_append]
  change (gs.map _).foldl (polynomialCircuitStep P) (gateListPolynomials P base)=_
  rw [hBase,←hLen]
  simpa only [Option.map_some,List.map_nil,List.append_nil,gateListPolynomials] using hFold gs (some [])
end APSCounting893.Main
end Component_70

section Component_71
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def circuitValueStep {n : ℕ} (P : CoefficientPresentation)
    (acc : Option (List (CircuitFunctionField P n))) (g : ArithmeticGate n) :
    Option (List (CircuitFunctionField P n)):=do
  let prior←acc
  let value←gateValue P prior g
  return prior++[value]
lemma division_free_fold_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior : List (CircuitFunctionField P n))
    (hBound : ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i])
    (hNoDiv : ∀ g∈gs,circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ out,gs.foldl (circuitValueStep P) (some prior)=some out ∧
      out.length=prior.length+gs.length ∧
      ∀ v∈out,∃ p : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  induction gs generalizing prior with
  | nil=>exact ⟨prior,rfl,by simp,hPrior⟩
  | cons g gs ih=>
    have hHead : circuitGateReferencesBelow prior.length g:=by
      have hh:=hBound ⟨0,by simp⟩
      change circuitGateReferencesBelow (prior.length+0) g at hh
      simpa only [Nat.add_zero] using hh
    obtain ⟨v,hValue,p,hPoly⟩:=division_free_gate_polynomial_value P prior g hHead
      (hNoDiv g (by simp)) hPrior
    have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by
      simp [circuitValueStep,hValue]
    have hPriorNext : ∀ w∈prior++[v],∃ q : MvPolynomial (Fin n) P.Field,
        algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) q=w:=by
      intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact hPrior w hw
      · have he : w=v:=List.mem_singleton.mp hw
        subst w
        exact ⟨p,hPoly⟩
    have hTail : ∀ i : Fin gs.length,
        circuitGateReferencesBelow ((prior++[v]).length+i.val) gs[i]:=by
      intro i
      have hh:=hBound ⟨i.val+1,by simpa only [List.length_cons] using Nat.add_lt_add_right i.isLt 1⟩
      change circuitGateReferencesBelow (prior.length+(i.val+1)) gs[i] at hh
      simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
    obtain ⟨out,hOut,hLen,hOutPoly⟩:=ih (prior++[v]) hTail
      (fun g hg=>hNoDiv g (by simp [hg])) hPriorNext
    refine ⟨out,?_,?_,hOutPoly⟩
    · rw [List.foldl_cons,hStep,hOut]
    · simp only [List.length_append,List.length_singleton] at hLen
      simp only [List.length_cons]
      omega
lemma wellformed_division_free_circuit_valid {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n)
    (hScalar : ∀ g∈C.gates,match g with | .constant cs=>P.ValidScalar cs | _=>True)
    (hBound : ∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i])
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g)
    (hOutput : ∀ o∈C.outputs,o < C.gates.length) : ValidCircuit P C := by
  classical
  obtain ⟨out,hFold,hLen,hPoly⟩:=division_free_fold_polynomial_values P C.gates []
    (by simpa only [List.length_nil,Nat.zero_add] using hBound) hNoDiv (by simp)
  have hValues : circuitValues P C=some out:=hFold
  have hLength : out.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  refine ⟨hScalar,out,hValues,?_⟩
  intro o ho
  have hO : o < out.length:=by rw [hLength];exact hOutput o ho
  obtain ⟨p,hP⟩:=hPoly out[o] (List.getElem_mem hO)
  exact ⟨out[o],p,List.getElem?_eq_getElem hO,hP⟩
end APSCounting893.Main
end Component_71

section Component_72
set_option autoImplicit false
namespace APSCounting893.Main
lemma gate_value_success_references_below {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n) (v : CircuitFunctionField P n)
    (hValue : gateValue P prior g=some v) : circuitGateReferencesBelow prior.length g := by
  classical
  cases g with
  | «variable» i | constant cs => trivial
  | add a b | sub a b | mul a b | div a b =>
    constructor
    · by_contra hBound
      have hNone : prior[a]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      simp [gateValue,hNone] at hValue
    · by_contra hBound
      have hNone : prior[b]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      cases hA : prior[a]? <;> simp [gateValue,hNone,hA] at hValue
lemma circuit_value_fold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (circuitValueStep P) none=none := by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>
    rw [List.foldl_cons,show circuitValueStep P none g=none from rfl,ih]
lemma circuit_value_fold_success_bounds {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (prior out : List (CircuitFunctionField P n))
    (hFold : gs.foldl (circuitValueStep P) (some prior)=some out) :
    out.length=prior.length+gs.length ∧
      ∀ i : Fin gs.length,circuitGateReferencesBelow (prior.length+i.val) gs[i] := by
  classical
  induction gs generalizing prior out with
  | nil=>
    have he : prior=out:=Option.some.inj hFold
    subst out
    exact ⟨by simp,fun i=>Fin.elim0 i⟩
  | cons g gs ih=>
    cases hGate : gateValue P prior g with
    | none=>
      have hStep : circuitValueStep P (some prior) g=none:=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep,circuit_value_fold_none] at hFold
      cases hFold
    | some v=>
      have hStep : circuitValueStep P (some prior) g=some (prior++[v]):=by simp [circuitValueStep,hGate]
      rw [List.foldl_cons,hStep] at hFold
      obtain ⟨hLen,hTail⟩:=ih (prior++[v]) out hFold
      constructor
      · simp only [List.length_append,List.length_singleton] at hLen
        simp only [List.length_cons]
        omega
      · intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · change circuitGateReferencesBelow (prior.length+0) g
          simpa only [Nat.add_zero] using gate_value_success_references_below P prior g v hGate
        · have hh:=hTail j
          change circuitGateReferencesBelow (prior.length+(j.val+1)) gs[j]
          simpa only [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
lemma valid_circuit_reference_bounds {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C) :
    (∀ i : Fin C.gates.length,circuitGateReferencesBelow i.val C.gates[i]) ∧
      (∀ o∈C.outputs,o < C.gates.length) := by
  obtain ⟨values,hValues,hOutputs⟩:=hValid.2
  obtain ⟨hLen,hRefs⟩:=circuit_value_fold_success_bounds P C.gates [] values hValues
  have hLength : values.length=C.gates.length:=by simpa only [List.length_nil,Nat.zero_add] using hLen
  constructor
  · simpa only [List.length_nil,Nat.zero_add] using hRefs
  · intro o ho
    obtain ⟨v,p,hGet,hPoly⟩:=hOutputs o ho
    have hBound : o < values.length:=by
      by_contra hBad
      have hNone : values[o]?=none:=List.getElem?_eq_none_iff.mpr (by omega)
      rw [hNone] at hGet
      cases hGet
    simpa only [hLength] using hBound
end APSCounting893.Main
end Component_72

section Component_73
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma circuit_output_polynomial_values {n m : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (F : Fin m → MvPolynomial (Fin n) P.Field) (hCount : C.outputs.length=m)
    (hFamily : ∀ j : Fin m,circuitPolynomials P C (Fin.cast hCount.symm j)=F j) :
    ∃ values : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P C.gates=some values ∧ values.length=C.gates.length ∧
      List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) C.outputs (List.ofFn F) := by
  obtain ⟨values,hRun,hPolys⟩ := polynomialCircuitValues_exists_of_valid_divisionFree P C hValid hNoDiv
  have hFraction := polynomialCircuitValues_fraction P C hNoDiv
  rw [hRun,Option.map_some] at hFraction
  have hOutputs : ∀ o∈C.outputs,∃ p,values[o]?=some p := by
    intro o ho
    obtain ⟨source,hSource,hSourceOutputs⟩ := hValid.2
    have he := Option.some.inj (hSource.symm.trans hFraction)
    subst source
    obtain ⟨v,f,hGet,hf⟩ := hSourceOutputs o ho
    simp only [List.getElem?_map] at hGet
    cases hp : values[o]? with
    | none => simp [hp] at hGet
    | some p => exact ⟨p,rfl⟩
  have hFold : C.gates.foldl (circuitValueStep P) (some [])=
      some (values.map (algebraMap _ (CircuitFunctionField P n))) := hFraction
  have hLength := (circuit_value_fold_success_bounds P C.gates [] _ hFold).1
  have hLen : values.length=C.gates.length := by
    simpa only [List.length_map,List.length_nil,Nat.zero_add] using hLength
  refine ⟨values,hRun,hLen,?_⟩
  apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_ofFn] using hCount)
  intro i hi hj
  have hiM : i < m := by simpa only [List.length_ofFn] using hj
  obtain ⟨p,hp⟩ := hOutputs C.outputs[i] (List.getElem_mem _)
  have hPoly := hPolys ⟨i,hi⟩
  have hF := hFamily ⟨i,hiM⟩
  simp only [Fin.getElem_fin,hp,Option.getD_some] at hPoly
  have he : p=F ⟨i,hiM⟩ := hPoly.symm.trans hF
  simpa only [List.get_eq_getElem,List.getElem_ofFn,he] using hp
end APSCounting893.Main
end Component_73

section Component_74
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma valid_circuit_output_lookup {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ∃ values : List (MvPolynomial (Fin n) P.Field),
      gateListPolynomials P C.gates=some values ∧ values.length=C.gates.length ∧
      ∀ j : Fin C.outputs.length,values[C.outputs[j]]?=some (circuitPolynomials P C j) := by
  obtain ⟨values,hRun,hLen,hOut⟩ := circuit_output_polynomial_values P C hValid hNoDiv
    (circuitPolynomials P C) rfl (fun _ => rfl)
  refine ⟨values,hRun,hLen,?_⟩
  intro j
  have h := hOut.get j.isLt (by simpa using j.isLt)
  simpa only [List.get_eq_getElem,List.getElem_ofFn,Fin.getElem_fin] using h
end APSCounting893.Main
end Component_74

section Component_75
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_variable_gate_fold {n : ℕ} (P : CoefficientPresentation)
    (is : List (Fin n)) (values : List (MvPolynomial (Fin n) P.Field)) :
    (is.map ArithmeticGate.variable).foldl (polynomialCircuitStep P) (some values)=
      some (values++is.map MvPolynomial.X) := by
  induction is generalizing values with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.foldl_cons]
    change (is.map ArithmeticGate.variable).foldl (polynomialCircuitStep P)
      (some (values++[MvPolynomial.X i]))=_
    rw [ih]
    simp only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
lemma circuit_input_output_run {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P C.gates=some values) :
    gateListPolynomials P (circuitWithInputOutputs C).gates=
      some (values++List.ofFn MvPolynomial.X) := by
  have hVariables : List.ofFn (ArithmeticGate.variable : Fin n → ArithmeticGate n)=
      (List.ofFn id).map ArithmeticGate.variable := by simp only [List.map_ofFn,Function.comp_def,id_eq]
  change (C.gates++List.ofFn ArithmeticGate.variable).foldl (polynomialCircuitStep P) (some [])=_
  rw [List.foldl_append]
  have hSource : C.gates.foldl (polynomialCircuitStep P) (some [])=some values := hRun
  rw [hSource]
  change (List.ofFn ArithmeticGate.variable).foldl (polynomialCircuitStep P) (some values)=_
  rw [hVariables,polynomial_variable_gate_fold]
  simp only [List.map_ofFn,Function.comp_def,id_eq]
end APSCounting893.Main
end Component_75

section Component_76
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma circuit_polynomial_family_from_run {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (values polys : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P C.gates=some values)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hRelation : List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) C.outputs polys) :
    ∃ hCount : C.outputs.length=polys.length,
      ∀ j : Fin polys.length,
        circuitPolynomials P C (Fin.cast hCount.symm j)=polys[j] := by
  have hFraction := polynomialCircuitValues_fraction P C hNoDiv
  change circuitValues P C=(gateListPolynomials P C.gates).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  have hCount := hRelation.length_eq
  refine ⟨hCount,?_⟩
  intro j
  rw [circuitPolynomials_eq_of_polynomial_values P C values hFraction]
  have hj : j.val<C.outputs.length := by rw [hCount];exact j.isLt
  have hVal := hRelation.get hj j.isLt
  simp only [List.get_eq_getElem] at hVal
  change values[C.outputs[j.val]]?.getD 0=polys[j.val]
  rw [hVal]
  rfl
lemma circuit_outputs_exist_of_forall_two_values {α : Type} (values : List α)
    (outputs : List ℕ) (polys : List α)
    (hRel : List.Forall₂ (fun (w : ℕ) p => values[w]?=some p) outputs polys) :
    ∀ w∈outputs,∃ p,values[w]?=some p := by
  intro w hw
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hw
  have hj : i<polys.length := by rw [←hRel.length_eq];exact hi
  exact ⟨_,by simpa only [List.get_eq_getElem,he] using hRel.get hi hj⟩
end APSCounting893.Main
end Component_76

section Component_77
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma circuit_input_output_correctness_proof {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit P (circuitWithInputOutputs C) ∧
      (∀ g∈(circuitWithInputOutputs C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (circuitWithInputOutputs C).outputs.length=C.outputs.length+n,
        ∀ j : Fin (C.outputs.length+n),
          circuitPolynomials P (circuitWithInputOutputs C) (Fin.cast hCount.symm j)=
            Fin.addCases (circuitPolynomials P C) MvPolynomial.X j := by
  classical
  obtain ⟨values,hRun,hLen,hRelation⟩ := circuit_output_polynomial_values P C hValid (by
    intro g hg
    have h := hNoDiv g hg
    cases g <;> first | trivial | exact h)
    (circuitPolynomials P C) rfl (fun _ => rfl)
  let D := circuitWithInputOutputs C
  let out := values++List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field)
  have hDRun : gateListPolynomials P D.gates=some out := circuit_input_output_run P C values hRun
  have hDNoDiv : ∀ g∈D.gates,match g with | .div _ _ => False | _ => True := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · have h := hNoDiv g hg
      cases g <;> first | trivial | exact h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      trivial
  have hScalar : ∀ g∈D.gates,match g with | .constant cs => P.ValidScalar cs | _ => True := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · have h := hValid.1 g hg
      cases g <;> first | trivial | exact h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      trivial
  have hOld : List.Forall₂ (fun (w : ℕ) p => out[w]?=some p)
      C.outputs (List.ofFn (circuitPolynomials P C)) := by
    apply hRelation.imp
    intro w p h
    exact prefix_get_some ⟨_,rfl⟩ h
  have hNew : List.Forall₂ (fun (w : ℕ) p => out[w]?=some p)
      (List.ofFn (fun i : Fin n => C.gates.length+i.val))
      (List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field)) := by
    apply List.forall₂_of_length_eq_of_get (by simp only [List.length_ofFn])
    intro i hi hj
    have hiN : i<n := by simpa only [List.length_ofFn] using hi
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    change (values++List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field))[C.gates.length+i]?=some (MvPolynomial.X ⟨i,hiN⟩)
    rw [←hLen]
    simp [List.getElem?_append_right,hiN]
  let F : Fin (C.outputs.length+n) → MvPolynomial (Fin n) P.Field := Fin.addCases (circuitPolynomials P C) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field)
  have hRel : List.Forall₂ (fun (w : ℕ) p => out[w]?=some p) D.outputs (List.ofFn F) := by
    have he : List.ofFn F=List.ofFn (circuitPolynomials P C)++
        List.ofFn (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P.Field) :=
      List.ofFn_fin_append _ _
    rw [he]
    exact List.rel_append hOld hNew
  have hOutputs := circuit_outputs_exist_of_forall_two_values out D.outputs (List.ofFn F) hRel
  have hDValid : ValidCircuit P D := valid_circuit_of_polynomial_run P D.gates D.outputs out
    hDRun (by
      intro g hg
      have h := hDNoDiv g hg
      cases g <;> first | trivial | exact h) hScalar hOutputs
  obtain ⟨hCount,hFamily⟩ := circuit_polynomial_family_from_run P D out (List.ofFn F) hDRun
    (by
      intro g hg
      have h := hDNoDiv g hg
      cases g <;> first | trivial | exact h) hRel
  have hCount' : D.outputs.length=C.outputs.length+n := hCount.trans (List.length_ofFn ..)
  refine ⟨hDValid,?_,hCount',?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have he := hFamily (Fin.cast (List.length_ofFn (f:=F)).symm j)
    have hIndex : Fin.cast hCount.symm (Fin.cast (List.length_ofFn (f:=F)).symm j)=
        Fin.cast hCount'.symm j := Fin.ext rfl
    rw [hIndex] at he
    have hValue : (List.ofFn F)[Fin.cast (List.length_ofFn (f:=F)).symm j]=F j := by
      simp only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast]
    rw [hValue] at he
    exact he
end APSCounting893.Main
end Component_77

section Component_78
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_gate_value_map_variables {n k : ℕ} (P : CoefficientPresentation)
    (e : Fin n → Fin k) (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n) :
    polynomialGateValue P (prior.map (MvPolynomial.rename e)) (g.mapVariables e)=
      (polynomialGateValue P prior g).map (MvPolynomial.rename e) := by
  cases g with
  | «variable» i => simp [ArithmeticGate.mapVariables,polynomialGateValue]
  | constant cs => simp [ArithmeticGate.mapVariables,polynomialGateValue]
  | div a b => rfl
  | add a b | sub a b | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [ArithmeticGate.mapVariables,polynomialGateValue,List.getElem?_map,ha,hb,
        map_add,map_sub,map_mul]
lemma polynomial_step_map_variables {n k : ℕ} (P : CoefficientPresentation)
    (e : Fin n → Fin k) (prior : Option (List (MvPolynomial (Fin n) P.Field)))
    (g : ArithmeticGate n) :
    polynomialCircuitStep P (prior.map (List.map (MvPolynomial.rename e))) (g.mapVariables e)=
      (polynomialCircuitStep P prior g).map (List.map (MvPolynomial.rename e)) := by
  cases prior with
  | none => rfl
  | some values =>
    change (polynomialGateValue P (values.map (MvPolynomial.rename e)) (g.mapVariables e)).bind
      (fun value => some (values.map (MvPolynomial.rename e)++[value]))=_
    rw [polynomial_gate_value_map_variables]
    cases hValue : polynomialGateValue P values g <;> simp [polynomialCircuitStep,hValue]

lemma gate_list_map_variables {n k : ℕ} (P : CoefficientPresentation)
    (e : Fin n → Fin k) (gs : List (ArithmeticGate n)) :
    gateListPolynomials P (gs.map (ArithmeticGate.mapVariables e))=
      (gateListPolynomials P gs).map (List.map (MvPolynomial.rename e)) := by
  have hFold (input : List (ArithmeticGate n)) (prior : Option (List (MvPolynomial (Fin n) P.Field))) :
      (input.map (ArithmeticGate.mapVariables e)).foldl (polynomialCircuitStep P)
        (prior.map (List.map (MvPolynomial.rename e)))=
        (input.foldl (polynomialCircuitStep P) prior).map (List.map (MvPolynomial.rename e)) := by
    induction input generalizing prior with
    | nil => rfl
    | cons g input ih =>
      simp only [List.map_cons,List.foldl_cons,polynomial_step_map_variables]
      exact ih _
  exact hFold gs (some [])
end APSCounting893.Main
end Component_78

section Component_79
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma division_free_circuit_map_variables_correct {n k : ℕ} (P : CoefficientPresentation)
    (e : Fin n → Fin k) (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit P (C.mapVariables e) ∧
      ∀ j : Fin C.outputs.length,
        circuitPolynomials P (C.mapVariables e) j=MvPolynomial.rename e (circuitPolynomials P C j) := by
  obtain ⟨values,hRun,hPolys⟩ := polynomialCircuitValues_exists_of_valid_divisionFree P C hValid hNoDiv
  have hSourceFraction := polynomialCircuitValues_fraction P C hNoDiv
  rw [hRun,Option.map_some] at hSourceFraction
  have hMappedRun := gate_list_map_variables P e C.gates
  change gateListPolynomials P ((C.mapVariables e).gates)=
    (polynomialCircuitValues P C).map (List.map (MvPolynomial.rename e)) at hMappedRun
  rw [hRun,Option.map_some] at hMappedRun
  have hMappedNoDiv : ∀ g∈(C.mapVariables e).gates,
      match g with | .div _ _ => False | _ => True := by
    intro g hg
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
    cases h <;> simp only [ArithmeticGate.mapVariables] <;> first | trivial | exact hNoDiv _ hh
  have hMappedScalar : ∀ g∈(C.mapVariables e).gates,
      match g with | .constant cs => P.ValidScalar cs | _ => True := by
    intro g hg
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
    cases h <;> simp only [ArithmeticGate.mapVariables] <;> first | trivial | exact hValid.1 _ hh
  have hOut : ∀ o∈(C.mapVariables e).outputs,
      ∃ p,(values.map (MvPolynomial.rename e))[o]?=some p := by
    intro o ho
    obtain ⟨source,hSource,hSourceOutputs⟩ := hValid.2
    have he := Option.some.inj (hSource.symm.trans hSourceFraction)
    subst source
    obtain ⟨v,f,hGet,hf⟩ := hSourceOutputs o ho
    simp only [List.getElem?_map] at hGet
    cases hp : values[o]? with
    | none => simp [hp] at hGet
    | some p => exact ⟨MvPolynomial.rename e p,by simp [List.getElem?_map,hp]⟩
  have hMappedValid := valid_circuit_of_polynomial_run P (C.mapVariables e).gates
    (C.mapVariables e).outputs _ hMappedRun hMappedNoDiv hMappedScalar hOut
  have hFraction := polynomialCircuitValues_fraction P (C.mapVariables e) hMappedNoDiv
  change circuitValues P (C.mapVariables e)=(gateListPolynomials P ((C.mapVariables e).gates)).map _ at hFraction
  rw [hMappedRun,Option.map_some] at hFraction
  refine ⟨hMappedValid,?_⟩
  intro j
  rw [circuitPolynomials_eq_of_polynomial_values P (C.mapVariables e) _ hFraction,hPolys j]
  simp only [ArithmeticCircuit.mapVariables,List.getElem?_map]
  cases values[C.outputs[j]]? <;> simp
end APSCounting893.Main
end Component_79

section Component_80
set_option autoImplicit false
namespace APSCounting893.Main
def rawUnitScalar : List RawRational := [((false,1),1)]
def rawCompileFractionGate (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    List FullRawGate × (ℕ × ℕ) :=
  let A := wires[g.2.1]?.getD (0,0)
  let B := wires[g.2.2.1]?.getD (0,0)
  if g.1=0 then (gs++[fullRawVariable g.2.1],(gs.length,0)) else
  if g.1=1 then (gs++[fullRawConstant g.2.2.2],(gs.length,0)) else
  if g.1=2 then
    (gs++[fullRawOperation 4 (A.1,B.2),fullRawOperation 4 (B.1,A.2),
      fullRawOperation 2 (gs.length,gs.length+1),fullRawOperation 4 (A.2,B.2)],
      (gs.length+2,gs.length+3)) else
  if g.1=3 then
    (gs++[fullRawOperation 4 (A.1,B.2),fullRawOperation 4 (B.1,A.2),
      fullRawOperation 3 (gs.length,gs.length+1),fullRawOperation 4 (A.2,B.2)],
      (gs.length+2,gs.length+3)) else
  if g.1=4 then
    (gs++[fullRawOperation 4 (A.1,B.1),fullRawOperation 4 (A.2,B.2)],
      (gs.length,gs.length+1)) else
    (gs++[fullRawOperation 4 (A.1,B.2),fullRawOperation 4 (A.2,B.1)],
      (gs.length,gs.length+1))
def rawCompileFractionGates (input : List FullRawGate) (gs : List FullRawGate)
    (wires : List (ℕ × ℕ)) : List FullRawGate × List (ℕ × ℕ) :=
  input.foldl (fun state g =>
    let next := rawCompileFractionGate state.1 state.2 g
    (next.1,state.2++[next.2])) (gs,wires)
def rawCompileWireProduct : List ℕ → List FullRawGate → ℕ → List FullRawGate × ℕ
  | [],gs,a => (gs,a)
  | b::rest,gs,a => rawCompileWireProduct rest (gs++[fullRawOperation 4 (a,b)]) gs.length
def rawCompileCommonNumerators (all : List (ℕ × ℕ)) :
    List (ℕ × (ℕ × ℕ)) → List FullRawGate → List FullRawGate × List ℕ
  | [],gs => (gs,[])
  | (j,p)::rest,gs =>
    let next := rawCompileWireProduct ((all.eraseIdx j).map Prod.snd) gs p.1
    let tail := rawCompileCommonNumerators all rest next.1
    (tail.1,next.2::tail.2)
def rawCommonDenominatorCircuit (C : FullRawCircuit) : FullRawCircuit :=
  let data := rawCompileFractionGates C.2.1 [fullRawConstant rawUnitScalar] []
  let selected := C.2.2.map (fun o => data.2[o]?.getD (0,0))
  let common := rawCompileWireProduct (selected.map Prod.snd) data.1 0
  let nums := rawCompileCommonNumerators selected (selected.zipIdx.map (fun q => (q.2,q.1))) common.1
  (C.1,(nums.1,common.2::nums.2))
def rawShiftGateVariable (g : FullRawGate) : FullRawGate :=
  if g.1=0 then fullRawVariable (g.2.1+1) else g
def rawCompileScaleOutputs (u : ℕ) :
    List ℕ → List FullRawGate → List FullRawGate × List ℕ
  | [],gs => (gs,[])
  | o::outputs,gs =>
    let tail := rawCompileScaleOutputs u outputs (gs++[fullRawOperation 4 (u,o)])
    (tail.1,gs.length::tail.2)
def rawWithDenominatorVariable (B : FullRawCircuit) : FullRawCircuit :=
  let gs := B.2.1.map rawShiftGateVariable
  let initial := gs++[fullRawVariable 0,fullRawConstant rawUnitScalar,
    fullRawOperation 4 (gs.length,B.2.2.headD 0),
    fullRawOperation 3 (gs.length+2,gs.length+1)]
  let tail := rawCompileScaleOutputs gs.length B.2.2.tail initial
  (B.1+1,(tail.1,(gs.length+3)::tail.2))
def rawDivisionRemovedCircuit (C : FullRawCircuit) : FullRawCircuit :=
  rawWithDenominatorVariable (rawCommonDenominatorCircuit C)
end APSCounting893.Main
end Component_80

section Component_81
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawFractionBuildState := List FullRawGate × List (ℕ × ℕ)
def encRawFractionBuildState : RawFractionBuildState ↪ Word :=
  encPair (encList encFullRawGate) (encList (encPair encNat encNat))
lemma native_raw_compile_fraction_gate :
    ComputableTidilyInPolyTime
      (fun q : RawFractionBuildState × FullRawGate => rawCompileFractionGate q.1.1 q.1.2 q.2)
      (encPair encRawFractionBuildState encFullRawGate)
      (encPair (encList encFullRawGate) (encPair encNat encNat)) := by
  have hi := id' (encIn := encPair encRawFractionBuildState encFullRawGate)
  have hGs := hi.fst'.fst'
  have hWs := hi.fst'.snd'
  have hG := hi.snd'
  have hTag := hG.fst'
  have hA := listGetD_binary (encA := encPair encNat encNat) ((0,0) : ℕ × ℕ) hWs hG.snd'.fst'
  have hB := listGetD_binary (encA := encPair encNat encNat) ((0,0) : ℕ × ℕ) hWs hG.snd'.snd'.fst'
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  have hK1 := binary_add' hK (const 1)
  have hK2 := binary_add' hK (const 2)
  have hK3 := binary_add' hK (const 3)
  have hVar := native_full_raw_variable.comp hG.snd'.fst'
  have hConst := native_full_raw_constant.comp hG.snd'.snd'.snd'
  have h0 := (listAppend' hGs (cons' hVar (const []))).prod (hK.prod (const (encMid := encNat) 0))
  have h1 := (listAppend' hGs (cons' hConst (const []))).prod (hK.prod (const (encMid := encNat) 0))
  have hAD := native_full_raw_operation.comp ((const 4).prod (hA.fst'.prod hB.snd'))
  have hCB := native_full_raw_operation.comp ((const 4).prod (hB.fst'.prod hA.snd'))
  have hBD := native_full_raw_operation.comp ((const 4).prod (hA.snd'.prod hB.snd'))
  have hAC := native_full_raw_operation.comp ((const 4).prod (hA.fst'.prod hB.fst'))
  have hBC := native_full_raw_operation.comp ((const 4).prod (hA.snd'.prod hB.fst'))
  have hAdd := native_full_raw_operation.comp ((const 2).prod (hK.prod hK1))
  have hSub := native_full_raw_operation.comp ((const 3).prod (hK.prod hK1))
  have h2 := (listAppend' hGs
    (cons' hAD (cons' hCB (cons' hAdd (cons' hBD (const [])))))).prod (hK2.prod hK3)
  have h3 := (listAppend' hGs
    (cons' hAD (cons' hCB (cons' hSub (cons' hBD (const [])))))).prod (hK2.prod hK3)
  have h4 := (listAppend' hGs (cons' hAC (cons' hBD (const [])))).prod (hK.prod hK1)
  have h5 := (listAppend' hGs (cons' hAD (cons' hBC (const [])))).prod (hK.prod hK1)
  have h := ite_decide (decide_eq' hTag (const 0)) h0
    (ite_decide (decide_eq' hTag (const 1)) h1
      (ite_decide (decide_eq' hTag (const 2)) h2
        (ite_decide (decide_eq' hTag (const 3)) h3
          (ite_decide (decide_eq' hTag (const 4)) h4 h5))))
  apply h.of_enc_eq
  intro q
  simp only [List.getD_eq_getElem?_getD]
  rfl
lemma native_raw_fraction_step :
    ComputableTidilyInPolyTime (fun q : RawFractionBuildState × FullRawGate =>
      let next := rawCompileFractionGate q.1.1 q.1.2 q.2
      (next.1,q.1.2++[next.2]))
      (encPair encRawFractionBuildState encFullRawGate) encRawFractionBuildState := by
  have hi := id' (encIn := encPair encRawFractionBuildState encFullRawGate)
  exact native_raw_compile_fraction_gate.fst'.prod
    (listAppend' hi.fst'.snd' (cons' native_raw_compile_fraction_gate.snd' (const [])))
end APSCounting893.Main
end Component_81

section Component_82
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
def rawFractionStateStep (s : RawFractionBuildState) (g : FullRawGate) : RawFractionBuildState :=
  let next := rawCompileFractionGate s.1 s.2 g
  (next.1,s.2++[next.2])
def rawFractionInitialState : RawFractionBuildState :=
  ([fullRawConstant rawUnitScalar],[])
def rawFractionWireBound (s : RawFractionBuildState) : Prop :=
  ∀ w∈s.2,w.1 ≤ s.1.length ∧ w.2 ≤ s.1.length
lemma raw_fraction_gate_count (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    (rawCompileFractionGate gs wires g).1.length ≤ gs.length+4 ∧
      gs.length ≤ (rawCompileFractionGate gs wires g).1.length := by
  unfold rawCompileFractionGate
  split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
lemma raw_fraction_gate_prefix (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    gs <+: (rawCompileFractionGate gs wires g).1 := by
  unfold rawCompileFractionGate
  split_ifs <;> exact List.prefix_append _ _
lemma raw_fraction_gate_result_wires (gs : List FullRawGate) (wires : List (ℕ × ℕ)) (g : FullRawGate) :
    (rawCompileFractionGate gs wires g).2.1 ≤ (rawCompileFractionGate gs wires g).1.length ∧
      (rawCompileFractionGate gs wires g).2.2 ≤ (rawCompileFractionGate gs wires g).1.length := by
  unfold rawCompileFractionGate
  split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil] <;>
    constructor <;> omega
lemma raw_fraction_lookup_bound (wires : List (ℕ × ℕ)) (k i : ℕ)
    (h : ∀ w∈wires,w.1 ≤ k ∧ w.2 ≤ k) :
    (wires[i]?.getD (0,0)).1 ≤ k ∧ (wires[i]?.getD (0,0)).2 ≤ k := by
  cases hi : wires[i]? with
  | none => simp [hi]
  | some w => simpa only [hi,Option.getD_some] using h w (List.mem_of_getElem? hi)
lemma raw_fraction_step_wire_bound (s : RawFractionBuildState) (g : FullRawGate)
    (h : rawFractionWireBound s) : rawFractionWireBound (rawFractionStateStep s g) := by
  intro w hw
  change w∈s.2++[(rawCompileFractionGate s.1 s.2 g).2] at hw
  rcases List.mem_append.mp hw with hw|hw
  · have hOld := h w hw
    have hMono := (raw_fraction_gate_count s.1 s.2 g).2
    exact ⟨hOld.1.trans hMono,hOld.2.trans hMono⟩
  · have he := List.mem_singleton.mp hw
    subst w
    exact raw_fraction_gate_result_wires s.1 s.2 g
end APSCounting893.Main
end Component_82

section Component_83
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseInstruction := ℕ × (ℕ × (List RawRational × Bool))
def encRawSparseInstruction : RawSparseInstruction ↪ Word :=
  encPair encNat (encPair encNat (encPair (encList encFullRawRational) encBool))
def rawSparseBeginOutput : RawSparseInstruction := (0,(0,([],false)))
def rawSparseBeginTerm (cs : List RawRational) : RawSparseInstruction := (1,(0,(cs,false)))
def rawSparseBeginVariable (i : ℕ) : RawSparseInstruction := (2,(i,([],false)))
def rawSparseExponentBit (b : Bool) : RawSparseInstruction := (3,(0,([],b)))
def rawSparseFinishTerm : RawSparseInstruction := (4,(0,([],false)))
def rawSparseFinishOutput : RawSparseInstruction := (5,(0,([],false)))
def rawSparseVariableInstructions (p : ℕ × ℕ) : List RawSparseInstruction :=
  rawSparseBeginVariable p.2 :: p.1.bits.map rawSparseExponentBit
def rawSparseTermInstructions (t : RawSparseTerm) : List RawSparseInstruction :=
  rawSparseBeginTerm t.1 ::
    ((t.2.zipIdx.flatMap rawSparseVariableInstructions)++[rawSparseFinishTerm])
def rawSparseOutputInstructions (terms : List RawSparseTerm) : List RawSparseInstruction :=
  rawSparseBeginOutput::((terms.flatMap rawSparseTermInstructions)++[rawSparseFinishOutput])
def rawSparseSystemInstructions (S : RawSparseSystem) : List RawSparseInstruction :=
  S.flatMap rawSparseOutputInstructions
abbrev RawSparseBuildState := List FullRawGate × (ℕ × (ℕ × (ℕ × List ℕ)))
def encRawSparseBuildState : RawSparseBuildState ↪ Word :=
  encPair (encList encFullRawGate) (encPair encNat (encPair encNat (encPair encNat (encList encNat))))
def rawSparseInitialState : RawSparseBuildState := ([],(0,(0,(0,[]))))
def rawSparseInstructionStep (state : RawSparseBuildState) (i : RawSparseInstruction) :
    RawSparseBuildState :=
  let gs := state.1
  let sumWire := state.2.1
  let termWire := state.2.2.1
  let baseWire := state.2.2.2.1
  let outputs := state.2.2.2.2
  let k := gs.length
  if i.1=0 then (gs++[fullRawConstant []],(k,(termWire,(baseWire,outputs))))
  else if i.1=1 then (gs++[fullRawConstant i.2.2.1],(sumWire,(k,(baseWire,outputs))))
  else if i.1=2 then (gs++[fullRawVariable i.2.1],(sumWire,(termWire,(k,outputs))))
  else if i.1=3 then
    let next := if i.2.2.2 then gs++[fullRawOperation 4 (termWire,baseWire)] else gs
    let termWire' := if i.2.2.2 then k else termWire
    (next++[fullRawOperation 4 (baseWire,baseWire)],(sumWire,(termWire',(next.length,outputs))))
  else if i.1=4 then (gs++[fullRawOperation 2 (sumWire,termWire)],(k,(termWire,(baseWire,outputs))))
  else if i.1=5 then (gs,(sumWire,(termWire,(baseWire,outputs++[sumWire]))))
  else state
def rawSparseInstructionRun (instructions : List RawSparseInstruction) : RawSparseBuildState :=
  instructions.foldl rawSparseInstructionStep rawSparseInitialState
end APSCounting893.Main
end Component_83

section Component_84
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_sparse_bits_length_le_self (n : ℕ) : n.bits.length ≤ n := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))
lemma full_raw_gate_encoded_length (g : FullRawGate) :
    (encFullRawGate g).length=
      2*g.1.bits.length+1+(2*g.2.1.bits.length+1+
        (2*g.2.2.1.bits.length+1+(encList encFullRawRational g.2.2.2).length)) := by
  simp only [encFullRawGate,encPair_apply,List.length_append,length_frame,encNat_apply]
lemma raw_sparse_instruction_payload_bounds (i : RawSparseInstruction) (N : ℕ)
    (h : (encRawSparseInstruction i).length ≤ N) :
    i.2.1.bits.length ≤ N ∧ (encList encFullRawRational i.2.2.1).length ≤ N := by
  simp only [encRawSparseInstruction,encPair_apply,List.length_append,length_frame,
    encNat_apply,encBool_apply,List.length_singleton] at h
  constructor <;> omega
lemma full_raw_constant_frame_bound (cs : List RawRational) (N : ℕ)
    (h : (encList encFullRawRational cs).length ≤ N) :
    (frame (encFullRawGate (fullRawConstant cs))).length ≤ 32*(N+1) := by
  simp only [length_frame,full_raw_gate_encoded_length,fullRawConstant,encList_nil]
  have h0 : (0 : ℕ).bits.length=0 := by decide
  have h1 : (1 : ℕ).bits.length=1 := by decide
  simp only [h0,h1]
  omega
lemma full_raw_variable_frame_bound (i N : ℕ) (h : i.bits.length ≤ N) :
    (frame (encFullRawGate (fullRawVariable i))).length ≤ 32*(N+1) := by
  simp only [length_frame,full_raw_gate_encoded_length,fullRawVariable,encList_nil,List.length_nil]
  have h0 : (0 : ℕ).bits.length=0 := by decide
  simp only [h0]
  omega
lemma full_raw_operation_frame_bound (tag a b N : ℕ) (ht : tag ≤ 4)
    (ha : a ≤ 2*N) (hb : b ≤ 2*N) :
    (frame (encFullRawGate (fullRawOperation tag (a,b)))).length ≤ 32*(N+1) := by
  have haBits := (raw_sparse_bits_length_le_self a).trans ha
  have hbBits := (raw_sparse_bits_length_le_self b).trans hb
  have htBits : tag.bits.length ≤ 3 := by
    have hh : tag < 2^3 := by omega
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hh
  simp only [length_frame,full_raw_gate_encoded_length,fullRawOperation,encList_nil,List.length_nil]
  omega
lemma member_encoded_length_le {α : Type} (enc : α ↪ Word) (xs : List α) (a : α)
    (ha : a∈xs) : (enc a).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [encList_cons,List.length_append,length_frame]
      omega
    · have h := ih ha
      simp only [encList_cons,List.length_append,length_frame]
      omega
end APSCounting893.Main
end Component_84

section Component_85
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_fraction_gate_payload_bounds (g : FullRawGate) (N : ℕ)
    (h : (encFullRawGate g).length ≤ N) :
    g.2.1.bits.length ≤ N ∧ (encList encFullRawRational g.2.2.2).length ≤ N := by
  rw [full_raw_gate_encoded_length] at h
  constructor <;> omega
lemma raw_fraction_gate_encoding_growth (s : RawFractionBuildState) (g : FullRawGate)
    (N : ℕ) (hWire : rawFractionWireBound s) (hCount : s.1.length ≤ 1+4*N)
    (hGate : (encFullRawGate g).length ≤ N) :
    (encList encFullRawGate (rawCompileFractionGate s.1 s.2 g).1).length ≤
      (encList encFullRawGate s.1).length+512*(N+1) := by
  let A := s.2[g.2.1]?.getD (0,0)
  let B := s.2[g.2.2.1]?.getD (0,0)
  have hA : A.1 ≤ s.1.length ∧ A.2 ≤ s.1.length :=
    raw_fraction_lookup_bound s.2 s.1.length g.2.1 hWire
  have hB : B.1 ≤ s.1.length ∧ B.2 ≤ s.1.length :=
    raw_fraction_lookup_bound s.2 s.1.length g.2.2.1 hWire
  have hOp (tag a b : ℕ) (ht : tag ≤ 4)
      (ha : a ≤ s.1.length+1) (hb : b ≤ s.1.length+1) :
      (frame (encFullRawGate (fullRawOperation tag (a,b)))).length ≤ 128*(N+1) := by
    have ha' : a ≤ 2*(3*(N+1)) := by omega
    have hb' : b ≤ 2*(3*(N+1)) := by omega
    have h := full_raw_operation_frame_bound tag a b (3*(N+1)) ht ha' hb'
    omega
  have hAD := hOp 4 A.1 B.2 (by decide) (by omega) (by omega)
  have hCB := hOp 4 B.1 A.2 (by decide) (by omega) (by omega)
  have hBD := hOp 4 A.2 B.2 (by decide) (by omega) (by omega)
  have hAC := hOp 4 A.1 B.1 (by decide) (by omega) (by omega)
  have hBC := hOp 4 A.2 B.1 (by decide) (by omega) (by omega)
  have hAdd := hOp 2 s.1.length (s.1.length+1) (by decide) (by omega) (by omega)
  have hSub := hOp 3 s.1.length (s.1.length+1) (by decide) (by omega) (by omega)
  have hPayload := raw_fraction_gate_payload_bounds g N hGate
  have hVar := full_raw_variable_frame_bound g.2.1 N hPayload.1
  have hConst := full_raw_constant_frame_bound g.2.2.2 N hPayload.2
  unfold rawCompileFractionGate
  split_ifs <;> simp_all only [A,B,encList_append,encList_cons,encList_nil,
    List.length_append,List.length_nil] <;> omega
lemma raw_fraction_step_table_growth (s : RawFractionBuildState) (g : FullRawGate)
    (N : ℕ) (hCount : s.1.length ≤ 1+4*N) :
    (encList (encPair encNat encNat) (rawFractionStateStep s g).2).length ≤
      (encList (encPair encNat encNat) s.2).length+64*(N+1) := by
  let p := (rawCompileFractionGate s.1 s.2 g).2
  have hP := raw_fraction_gate_result_wires s.1 s.2 g
  have hNewCount := (raw_fraction_gate_count s.1 s.2 g).1
  have ha : p.1 ≤ 5+4*N := by dsimp only [p];omega
  have hb : p.2 ≤ 5+4*N := by dsimp only [p];omega
  have haBits := (raw_sparse_bits_length_le_self p.1).trans ha
  have hbBits := (raw_sparse_bits_length_le_self p.2).trans hb
  have hFrame : (frame (encPair encNat encNat p)).length ≤ 64*(N+1) := by
    simp only [length_frame,encPair_apply,List.length_append,encNat_apply]
    omega
  change (encList (encPair encNat encNat) (s.2++[p])).length ≤ _
  simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil]
  omega
lemma raw_fraction_state_encoded_length (s : RawFractionBuildState) :
    (encRawFractionBuildState s).length =
      2*(encList encFullRawGate s.1).length+1+(encList (encPair encNat encNat) s.2).length := by
  simp only [encRawFractionBuildState,encPair_apply,List.length_append,length_frame]
lemma raw_fraction_initial_gate_encoding :
    (encList encFullRawGate rawFractionInitialState.1).length ≤ 512 := by decide
end APSCounting893.Main
end Component_85

section Component_86
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawFractionFoldInvariant (input consumed : List FullRawGate) (s : RawFractionBuildState) : Prop :=
  s.1.length ≤ 1+4*consumed.length ∧ rawFractionWireBound s ∧
    (encList encFullRawGate s.1).length ≤
      512*(consumed.length+1)*((encList encFullRawGate input).length+1) ∧
    (encList (encPair encNat encNat) s.2).length ≤
      64*consumed.length*((encList encFullRawGate input).length+1)
lemma raw_fraction_fold_initial (input : List FullRawGate) :
    rawFractionFoldInvariant input [] rawFractionInitialState := by
  refine ⟨by simp [rawFractionInitialState],by simp [rawFractionWireBound,rawFractionInitialState],?_,?_⟩
  · have h := raw_fraction_initial_gate_encoding
    change _ ≤ 512*(0+1)*((encList encFullRawGate input).length+1)
    omega
  · simp [rawFractionInitialState,encList_nil]
lemma raw_fraction_fold_preserve (input consumed : List FullRawGate)
    (s : RawFractionBuildState) (g : FullRawGate)
    (hPrefix : consumed++[g] <+: input) (hI : rawFractionFoldInvariant input consumed s) :
    rawFractionFoldInvariant input (consumed++[g]) (rawFractionStateStep s g) := by
  rcases hI with ⟨hCount,hWire,hGs,hWs⟩
  let N := (encList encFullRawGate input).length
  have hInput := length_le_length_encList encFullRawGate input
  have hPrefixLength := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hPrefixLength
  have hConsumed : consumed.length ≤ N := by dsimp only [N];omega
  have hCountN : s.1.length ≤ 1+4*N := by omega
  have hMem : g∈input := hPrefix.subset (by simp)
  have hGate : (encFullRawGate g).length ≤ N :=
    member_encoded_length_le encFullRawGate input g hMem
  have hGrowGs := raw_fraction_gate_encoding_growth s g N hWire hCountN hGate
  have hGrowWs := raw_fraction_step_table_growth s g N hCountN
  refine ⟨?_,raw_fraction_step_wire_bound s g hWire,?_,?_⟩
  · have h := (raw_fraction_gate_count s.1 s.2 g).1
    change (rawCompileFractionGate s.1 s.2 g).1.length ≤ _
    simp only [List.length_append,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_singleton]
    change (encList encFullRawGate (rawCompileFractionGate s.1 s.2 g).1).length ≤
      512*(consumed.length+1+1)*(N+1)
    calc
      _ ≤ (encList encFullRawGate s.1).length+512*(N+1) := hGrowGs
      _ ≤ 512*(consumed.length+1)*(N+1)+512*(N+1) := Nat.add_le_add_right hGs _
      _ = _ := by ring
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList (encPair encNat encNat) s.2).length+64*(N+1) := hGrowWs
      _ ≤ 64*consumed.length*(N+1)+64*(N+1) := Nat.add_le_add_right hWs _
      _ = 64*(consumed.length+1)*(N+1) := by ring
lemma raw_fraction_fold_encoded_bound (input consumed : List FullRawGate)
    (s : RawFractionBuildState) (hPrefix : consumed <+: input)
    (hI : rawFractionFoldInvariant input consumed s) :
    (encRawFractionBuildState s).length ≤
      4096*((encList encFullRawGate input).length+1)^2 := by
  rcases hI with ⟨hCount,hWire,hGs,hWs⟩
  let N := (encList encFullRawGate input).length
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans (length_le_length_encList encFullRawGate input)
  have hGsScale : 512*(consumed.length+1)*(N+1) ≤ 512*(N+1)*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 512 (Nat.add_le_add_right hc 1))
  have hWsScale : 64*consumed.length*(N+1) ≤ 64*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 64 hc)
  have hGs' := hGs.trans hGsScale
  have hWs' := hWs.trans hWsScale
  rw [raw_fraction_state_encoded_length]
  change _ ≤ 4096*(N+1)^2
  nlinarith
end APSCounting893.Main
end Component_86

section Component_87
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_fraction_gates :
    ComputableTidilyInPolyTime
      (fun input => rawCompileFractionGates input [fullRawConstant rawUnitScalar] [])
      (encList encFullRawGate) encRawFractionBuildState := by
  have hStep : ComputableTidilyInPolyTime
      (fun q : RawFractionBuildState × FullRawGate => rawFractionStateStep q.1 q.2)
      (encPair encRawFractionBuildState encFullRawGate) encRawFractionBuildState := by
    simpa only [rawFractionStateStep] using native_raw_fraction_step
  have h := foldl_spec (list := id) (init := fun _ : List FullRawGate => rawFractionInitialState)
    (step := rawFractionStateStep) (id' (encIn := encList encFullRawGate))
    (const rawFractionInitialState) hStep rawFractionFoldInvariant
    raw_fraction_fold_initial raw_fraction_fold_preserve
    (PolyBounded.of_forall_le 4096 2 (fun _ => le_rfl)) raw_fraction_fold_encoded_bound
  exact h.1
end APSCounting893.Main
end Component_87

section Component_88
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawWireProductState := List FullRawGate × ℕ
def encRawWireProductState : RawWireProductState ↪ Word :=
  encPair (encList encFullRawGate) encNat
abbrev RawWireProductInput := List ℕ × RawWireProductState
def encRawWireProductInput : RawWireProductInput ↪ Word :=
  encPair (encList encNat) encRawWireProductState
def rawWireProductStep (s : RawWireProductState) (b : ℕ) : RawWireProductState :=
  (s.1++[fullRawOperation 4 (s.2,b)],s.1.length)
lemma native_raw_wire_product_step :
    ComputableTidilyInPolyTime
      (fun q : RawWireProductState × ℕ => rawWireProductStep q.1 q.2)
      (encPair encRawWireProductState encNat) encRawWireProductState := by
  have hs := fst encRawWireProductState encNat
  have hb := snd encRawWireProductState encNat
  have hGate := native_full_raw_operation.comp ((const 4).prod (hs.snd'.prod hb))
  have hGs := listAppend' hs.fst' (cons' hGate (const []))
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hs.fst')
  exact hGs.prod hK
lemma raw_compile_wire_product_fold (factors : List ℕ) (gs : List FullRawGate) (a : ℕ) :
    rawCompileWireProduct factors gs a=factors.foldl rawWireProductStep (gs,a) := by
  induction factors generalizing gs a with
  | nil => rfl
  | cons b factors ih =>
    exact ih (gs++[fullRawOperation 4 (a,b)]) gs.length
lemma raw_wire_product_input_payload (x : RawWireProductInput) :
    (encList encNat x.1).length ≤ (encRawWireProductInput x).length ∧
      (encList encFullRawGate x.2.1).length ≤ (encRawWireProductInput x).length ∧
      x.2.2.bits.length ≤ (encRawWireProductInput x).length := by
  simp only [encRawWireProductInput,encRawWireProductState,encPair_apply,
    List.length_append,length_frame,encNat_apply]
  constructor
  · omega
  · constructor <;> omega
lemma raw_wire_product_state_encoded_length (s : RawWireProductState) :
    (encRawWireProductState s).length=
      2*(encList encFullRawGate s.1).length+1+s.2.bits.length := by
  simp only [encRawWireProductState,encPair_apply,List.length_append,length_frame,encNat_apply]
end APSCounting893.Main
end Component_88

section Component_89
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma full_raw_operation_frame_bits_bound (tag a b K : ℕ) (ht : tag ≤ 4)
    (ha : a.bits.length ≤ K) (hb : b.bits.length ≤ K) :
    (frame (encFullRawGate (fullRawOperation tag (a,b)))).length ≤ 32*(K+1) := by
  have htBits : tag.bits.length ≤ 3 := by
    have h : tag<2^3 := by omega
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr h
  simp only [length_frame,full_raw_gate_encoded_length,fullRawOperation,encList_nil,List.length_nil]
  omega
lemma raw_wire_product_count (factors : List ℕ) (gs : List FullRawGate) (a : ℕ) :
    (rawCompileWireProduct factors gs a).1.length=gs.length+factors.length := by
  induction factors generalizing gs a with
  | nil => simp [rawCompileWireProduct]
  | cons b factors ih =>
    have h := ih (gs++[fullRawOperation 4 (a,b)]) gs.length
    simp only [List.length_append,List.length_singleton] at h
    change (rawCompileWireProduct factors (gs++[fullRawOperation 4 (a,b)]) gs.length).1.length=_
    simp only [List.length_cons]
    omega
lemma raw_wire_product_encoding_growth (factors : List ℕ) (gs : List FullRawGate) (a K : ℕ)
    (hCount : gs.length+factors.length ≤ K) (hA : a.bits.length ≤ K)
    (hFactors : ∀ b∈factors,b.bits.length ≤ K) :
    (encList encFullRawGate (rawCompileWireProduct factors gs a).1).length ≤
        (encList encFullRawGate gs).length+32*factors.length*(K+1) ∧
      (rawCompileWireProduct factors gs a).2.bits.length ≤ K := by
  induction factors generalizing gs a with
  | nil => simpa only [rawCompileWireProduct,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using
      And.intro (le_refl (encList encFullRawGate gs).length) hA
  | cons b factors ih =>
    have hNewCount : (gs++[fullRawOperation 4 (a,b)]).length+factors.length ≤ K := by
      simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
      omega
    have hNewA : gs.length.bits.length ≤ K :=
      (raw_sparse_bits_length_le_self gs.length).trans (by simp only [List.length_cons] at hCount;omega)
    obtain ⟨hGrow,hBits⟩ := ih (gs++[fullRawOperation 4 (a,b)]) gs.length hNewCount hNewA
      (fun c hc => hFactors c (by simp [hc]))
    have hFrame := full_raw_operation_frame_bits_bound 4 a b K (by decide) hA
      (hFactors b (by simp))
    refine ⟨?_,hBits⟩
    change (encList encFullRawGate (rawCompileWireProduct factors
      (gs++[fullRawOperation 4 (a,b)]) gs.length).1).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil] at hGrow
    simp only [List.length_cons]
    calc
      _ ≤ (encList encFullRawGate gs).length+
          (frame (encFullRawGate (fullRawOperation 4 (a,b)))).length+32*factors.length*(K+1) := by
            simpa only [Nat.add_zero] using hGrow
      _ ≤ (encList encFullRawGate gs).length+32*(K+1)+32*factors.length*(K+1) := by omega
      _ = _ := by ring
end APSCounting893.Main
end Component_89

section Component_90
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawWireProductFoldInvariant (input : RawWireProductInput) (consumed : List ℕ)
    (s : RawWireProductState) : Prop :=
  s.1.length ≤ input.2.1.length+consumed.length ∧
    s.2.bits.length ≤ 2*((encRawWireProductInput input).length+1) ∧
    (encList encFullRawGate s.1).length ≤ (encList encFullRawGate input.2.1).length+
      128*consumed.length*((encRawWireProductInput input).length+1)
lemma raw_wire_product_fold_initial (input : RawWireProductInput) :
    rawWireProductFoldInvariant input [] input.2 := by
  have h := (raw_wire_product_input_payload input).2.2
  refine ⟨by simp,?_,by simp⟩
  omega
lemma raw_wire_product_fold_preserve (input : RawWireProductInput) (consumed : List ℕ)
    (s : RawWireProductState) (b : ℕ) (hPrefix : consumed++[b] <+: input.1)
    (hI : rawWireProductFoldInvariant input consumed s) :
    rawWireProductFoldInvariant input (consumed++[b]) (rawWireProductStep s b) := by
  rcases hI with ⟨hCount,hAcc,hGs⟩
  let N := (encRawWireProductInput input).length
  rcases raw_wire_product_input_payload input with ⟨hListEnc,hGsEnc,hAccEnc⟩
  have hListLength := (length_le_length_encList encNat input.1).trans hListEnc
  have hGsLength := (length_le_length_encList encFullRawGate input.2.1).trans hGsEnc
  have hConsumed := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hConsumed
  have hc : consumed.length ≤ N := by dsimp only [N];omega
  have hCountN : s.1.length ≤ 2*N := by dsimp only [N];omega
  have hMem : b∈input.1 := hPrefix.subset (by simp)
  have hb := (member_encoded_length_le encNat input.1 b hMem).trans hListEnc
  simp only [encNat_apply] at hb
  have hFrame := full_raw_operation_frame_bits_bound 4 s.2 b (2*(N+1)) (by decide)
    hAcc (by dsimp only [N];omega)
  have hFrame' : (frame (encFullRawGate (fullRawOperation 4 (s.2,b)))).length ≤ 128*(N+1) := by
    omega
  have hNewAcc : s.1.length.bits.length ≤ 2*(N+1) :=
    (raw_sparse_bits_length_le_self s.1.length).trans (by omega)
  refine ⟨?_,hNewAcc,?_⟩
  · change (s.1++[fullRawOperation 4 (s.2,b)]).length ≤ _
    simp only [List.length_append,List.length_singleton]
    omega
  · change (encList encFullRawGate (s.1++[fullRawOperation 4 (s.2,b)])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil,
      List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.1).length+128*(N+1) := by omega
      _ ≤ (encList encFullRawGate input.2.1).length+
          128*consumed.length*(N+1)+128*(N+1) := Nat.add_le_add_right hGs _
      _ = (encList encFullRawGate input.2.1).length+
          128*(consumed.length+1)*(N+1) := by ring
lemma raw_wire_product_fold_encoded_bound (input : RawWireProductInput) (consumed : List ℕ)
    (s : RawWireProductState) (hPrefix : consumed <+: input.1)
    (hI : rawWireProductFoldInvariant input consumed s) :
    (encRawWireProductState s).length ≤ 2048*((encRawWireProductInput input).length+1)^2 := by
  rcases hI with ⟨hCount,hAcc,hGs⟩
  let N := (encRawWireProductInput input).length
  have hp := raw_wire_product_input_payload input
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans ((length_le_length_encList encNat input.1).trans hp.1)
  have hScale : 128*consumed.length*(N+1) ≤ 128*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 128 hc)
  have hGsBound : (encList encFullRawGate s.1).length ≤ N+128*N*(N+1) :=
    hGs.trans (Nat.add_le_add hp.2.1 hScale)
  rw [raw_wire_product_state_encoded_length]
  change _ ≤ 2048*(N+1)^2
  nlinarith
end APSCounting893.Main
end Component_90

section Component_91
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_wire_product :
    ComputableTidilyInPolyTime
      (fun input : RawWireProductInput => rawCompileWireProduct input.1 input.2.1 input.2.2)
      encRawWireProductInput encRawWireProductState := by
  have hList := fst (encList encNat) encRawWireProductState
  have hInit := snd (encList encNat) encRawWireProductState
  have h := foldl_spec (list := fun input : RawWireProductInput => input.1)
    (init := fun input : RawWireProductInput => input.2) (step := rawWireProductStep)
    hList hInit native_raw_wire_product_step rawWireProductFoldInvariant
    raw_wire_product_fold_initial raw_wire_product_fold_preserve
    (PolyBounded.of_forall_le 2048 2 (fun _ => le_rfl)) raw_wire_product_fold_encoded_bound
  apply h.1.of_enc_eq
  intro input
  rw [raw_compile_wire_product_fold]
end APSCounting893.Main
end Component_91

section Component_92
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def indexedEraseProgram {α : Type} (l : List α) (k i : ℕ) : List α :=
  ((l.zipIdx k).filter (fun q => decide (q.2≠i))).map Prod.fst
lemma indexed_erase_program_cons {α : Type} (a : α) (l : List α) (k i : ℕ) :
    indexedEraseProgram (a::l) k i=
      if k=i then indexedEraseProgram l (k+1) i else a::indexedEraseProgram l (k+1) i := by
  unfold indexedEraseProgram
  by_cases h : k=i <;> simp [List.zipIdx_cons,h]
lemma indexed_erase_program_eq {α : Type} (l : List α) (k i : ℕ) :
    indexedEraseProgram l k i=if i<k then l else l.eraseIdx (i-k) := by
  induction l generalizing k i with
  | nil => simp [indexedEraseProgram]
  | cons a l ih =>
    rw [indexed_erase_program_cons,ih]
    by_cases hLow : i<k
    · have hEq : k≠i := by omega
      have hTail : i<k+1 := by omega
      simp only [if_neg hEq,if_pos hTail,if_pos hLow]
    · by_cases hEq : k=i
      · subst k
        simp
      · have hTail : ¬i<k+1 := by omega
        have hSub : i-k=(i-(k+1))+1 := by omega
        rw [if_neg hEq,if_neg hTail,if_neg hLow,hSub]
        rfl
lemma indexed_erase_program_zero {α : Type} (l : List α) (i : ℕ) :
    indexedEraseProgram l 0 i=l.eraseIdx i := by
  simp [indexed_erase_program_eq]
lemma native_list_eraseIdx_binary {α : Type} (encA : α ↪ Word) :
    ComputableTidilyInPolyTime (fun x : List α × ℕ => x.1.eraseIdx x.2)
      (encPair (encList encA) encNat) (encList encA) := by
  have hi := fst encNat (encPair encA encUnary)
  have hj := unary_to_binary.comp (snd encNat (encPair encA encUnary)).snd'
  have hEq := decide_eq' hj hi
  have hTest : ComputableTidilyInPolyTime
      (fun q : ℕ × (α × ℕ) => decide (q.2.2≠q.1))
      (encPair encNat (encPair encA encUnary)) encBool := by
    have h := decide_eq' hEq (const false)
    apply h.of_enc_eq
    intro q
    by_cases he : q.2.2=q.1 <;> simp [he]
  have hList := fst (encList encA) encNat
  have hIndex := snd (encList encA) encNat
  have hZip := (zipIdx encA).comp hList
  have hFiltered := filterWith hTest hIndex hZip
  have h := (map (fst encA encUnary)).comp hFiltered
  apply h.of_enc_eq
  intro x
  exact congrArg (encList encA) (indexed_erase_program_zero x.1 x.2).symm
end APSCounting893.Main
end Component_92

section Component_93
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawIndexedWirePair := ℕ × (ℕ × ℕ)
def encRawIndexedWirePair : RawIndexedWirePair ↪ Word := encPair encNat (encPair encNat encNat)
abbrev RawCommonNumeratorState := List (ℕ × ℕ) × (List FullRawGate × List ℕ)
def encRawCommonNumeratorState : RawCommonNumeratorState ↪ Word :=
  encPair (encList (encPair encNat encNat)) (encPair (encList encFullRawGate) (encList encNat))
abbrev RawCommonNumeratorInput := List (ℕ × ℕ) × (List RawIndexedWirePair × List FullRawGate)
def encRawCommonNumeratorInput : RawCommonNumeratorInput ↪ Word :=
  encPair (encList (encPair encNat encNat)) (encPair (encList encRawIndexedWirePair) (encList encFullRawGate))
def rawCommonNumeratorStep (s : RawCommonNumeratorState) (p : RawIndexedWirePair) :
    RawCommonNumeratorState :=
  let factors := (s.1.eraseIdx p.1).map Prod.snd
  let next := rawCompileWireProduct factors s.2.1 p.2.1
  (s.1,(next.1,s.2.2++[next.2]))
lemma native_raw_common_numerator_step :
    ComputableTidilyInPolyTime
      (fun q : RawCommonNumeratorState × RawIndexedWirePair => rawCommonNumeratorStep q.1 q.2)
      (encPair encRawCommonNumeratorState encRawIndexedWirePair) encRawCommonNumeratorState := by
  have hs := fst encRawCommonNumeratorState encRawIndexedWirePair
  have hp := snd encRawCommonNumeratorState encRawIndexedWirePair
  have hAll := hs.fst'
  have hGs := hs.snd'.fst'
  have hOut := hs.snd'.snd'
  have hErase := (native_list_eraseIdx_binary (encPair encNat encNat)).comp (hAll.prod hp.fst')
  have hFactors := (map (snd encNat encNat)).comp hErase
  have hNext := native_raw_compile_wire_product.comp (hFactors.prod (hGs.prod hp.snd'.fst'))
  exact hAll.prod (hNext.fst'.prod (listAppend' hOut (cons' hNext.snd' (const []))))
lemma raw_common_numerator_fold (all : List (ℕ × ℕ)) (input : List RawIndexedWirePair)
    (gs : List FullRawGate) (outputs : List ℕ) :
    input.foldl rawCommonNumeratorStep (all,(gs,outputs))=
      (all,((rawCompileCommonNumerators all input gs).1,
        outputs++(rawCompileCommonNumerators all input gs).2)) := by
  induction input generalizing gs outputs with
  | nil => simp [rawCompileCommonNumerators]
  | cons p input ih =>
    simp only [List.foldl_cons,rawCommonNumeratorStep]
    rw [ih]
    simp only [rawCompileCommonNumerators,List.append_assoc,List.singleton_append]
lemma raw_common_numerator_input_payload (x : RawCommonNumeratorInput) :
    (encList (encPair encNat encNat) x.1).length ≤ (encRawCommonNumeratorInput x).length ∧
      (encList encRawIndexedWirePair x.2.1).length ≤ (encRawCommonNumeratorInput x).length ∧
      (encList encFullRawGate x.2.2).length ≤ (encRawCommonNumeratorInput x).length := by
  simp only [encRawCommonNumeratorInput,encPair_apply,List.length_append,length_frame]
  constructor
  · omega
  · constructor <;> omega
lemma raw_indexed_wire_numerator_bits (p : RawIndexedWirePair) :
    p.2.1.bits.length ≤ (encRawIndexedWirePair p).length := by
  simp only [encRawIndexedWirePair,encPair_apply,List.length_append,length_frame,encNat_apply]
  omega
lemma raw_wire_denominator_bits (p : ℕ × ℕ) :
    p.2.bits.length ≤ (encPair encNat encNat p).length := by
  simp only [encPair_apply,List.length_append,length_frame,encNat_apply]
  omega
lemma raw_common_numerator_state_encoded_length (s : RawCommonNumeratorState) :
    (encRawCommonNumeratorState s).length=
      2*(encList (encPair encNat encNat) s.1).length+1+
        (2*(encList encFullRawGate s.2.1).length+1+(encList encNat s.2.2).length) := by
  simp only [encRawCommonNumeratorState,encPair_apply,List.length_append,length_frame]
end APSCounting893.Main
end Component_93

section Component_94
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_common_numerator_step_bounds (s : RawCommonNumeratorState) (p : RawIndexedWirePair)
    (N : ℕ) (hDens : ∀ w∈s.1,w.2.bits.length ≤ N) (hNum : p.2.1.bits.length ≤ N)
    (hCount : s.2.1.length+s.1.length ≤ (N+1)^2) :
    (rawCommonNumeratorStep s p).2.1.length ≤ s.2.1.length+s.1.length ∧
      (encList encFullRawGate (rawCommonNumeratorStep s p).2.1).length ≤
        (encList encFullRawGate s.2.1).length+64*s.1.length*(N+1)^2 ∧
      (encList encNat (rawCommonNumeratorStep s p).2.2).length ≤
        (encList encNat s.2.2).length+16*(N+1)^2 := by
  let K := (N+1)^2
  let factors := (s.1.eraseIdx p.1).map Prod.snd
  have hK : 1 ≤ K := by dsimp only [K];nlinarith
  have hNK : N ≤ K := by dsimp only [K];nlinarith
  have hFactorsLength : factors.length ≤ s.1.length := by
    simpa only [factors,List.length_map] using List.length_eraseIdx_le s.1 p.1
  have hFactorsBits : ∀ b∈factors,b.bits.length ≤ K := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    exact (hDens w (List.mem_of_mem_eraseIdx hw)).trans hNK
  have hCap : s.2.1.length+factors.length ≤ K := by dsimp only [K];omega
  obtain ⟨hGrowth,hOutBits⟩ := raw_wire_product_encoding_growth factors s.2.1 p.2.1 K
    hCap (hNum.trans hNK) hFactorsBits
  have hScale : 32*factors.length*(K+1) ≤ 64*s.1.length*K := by
    calc
      _ ≤ 32*s.1.length*(K+1) :=
        Nat.mul_le_mul_right (K+1) (Nat.mul_le_mul_left 32 hFactorsLength)
      _ ≤ 32*s.1.length*(2*K) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hCountOut := raw_wire_product_count factors s.2.1 p.2.1
  have hFrame : (frame (encNat (rawCompileWireProduct factors s.2.1 p.2.1).2)).length ≤ 16*K := by
    simp only [length_frame,encNat_apply]
    omega
  refine ⟨?_,?_,?_⟩
  · change (rawCompileWireProduct factors s.2.1 p.2.1).1.length ≤ _
    rw [hCountOut]
    omega
  · exact hGrowth.trans (Nat.add_le_add_left hScale _)
  · change (encList encNat (s.2.2++[(rawCompileWireProduct factors s.2.1 p.2.1).2])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil]
    omega
end APSCounting893.Main
end Component_94

section Component_95
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawCommonNumeratorFoldInvariant (input : RawCommonNumeratorInput)
    (consumed : List RawIndexedWirePair) (s : RawCommonNumeratorState) : Prop :=
  s.1=input.1 ∧
    s.2.1.length ≤ input.2.2.length+consumed.length*input.1.length ∧
    (encList encFullRawGate s.2.1).length ≤ (encList encFullRawGate input.2.2).length+
      64*consumed.length*input.1.length*((encRawCommonNumeratorInput input).length+1)^2 ∧
    (encList encNat s.2.2).length ≤
      16*consumed.length*((encRawCommonNumeratorInput input).length+1)^2
lemma raw_common_numerator_fold_initial (input : RawCommonNumeratorInput) :
    rawCommonNumeratorFoldInvariant input [] (input.1,(input.2.2,[])) := by
  simp [rawCommonNumeratorFoldInvariant,encList_nil]
lemma raw_common_numerator_fold_preserve (input : RawCommonNumeratorInput)
    (consumed : List RawIndexedWirePair) (s : RawCommonNumeratorState) (p : RawIndexedWirePair)
    (hPrefix : consumed++[p] <+: input.2.1)
    (hI : rawCommonNumeratorFoldInvariant input consumed s) :
    rawCommonNumeratorFoldInvariant input (consumed++[p]) (rawCommonNumeratorStep s p) := by
  rcases hI with ⟨hAll,hCount,hGs,hOut⟩
  let N := (encRawCommonNumeratorInput input).length
  have hp := raw_common_numerator_input_payload input
  have hInputLength := (length_le_length_encList encRawIndexedWirePair input.2.1).trans hp.2.1
  have hAllLength := (length_le_length_encList (encPair encNat encNat) input.1).trans hp.1
  have hGsLength := (length_le_length_encList encFullRawGate input.2.2).trans hp.2.2
  have hConsumed := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hConsumed
  have ht : consumed.length+1 ≤ N := hConsumed.trans hInputLength
  have hMul : (consumed.length+1)*input.1.length ≤ N*N :=
    Nat.mul_le_mul ht hAllLength
  have hCap : s.2.1.length+s.1.length ≤ (N+1)^2 := by
    rw [hAll]
    nlinarith
  have hDens : ∀ w∈s.1,w.2.bits.length ≤ N := by
    intro w hw
    have hw' : w∈input.1 := by simpa only [hAll] using hw
    exact (raw_wire_denominator_bits w).trans
      ((member_encoded_length_le (encPair encNat encNat) input.1 w hw').trans hp.1)
  have hMem : p∈input.2.1 := hPrefix.subset (by simp)
  have hNum : p.2.1.bits.length ≤ N :=
    (raw_indexed_wire_numerator_bits p).trans
      ((member_encoded_length_le encRawIndexedWirePair input.2.1 p hMem).trans hp.2.1)
  obtain ⟨hNewCount,hGrowGs,hGrowOut⟩ :=
    raw_common_numerator_step_bounds s p N hDens hNum hCap
  refine ⟨hAll,?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul]
    have hAllLengthEq := congrArg List.length hAll
    omega
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.2.1).length+64*s.1.length*(N+1)^2 := hGrowGs
      _ = (encList encFullRawGate s.2.1).length+64*input.1.length*(N+1)^2 := by rw [hAll]
      _ ≤ (encList encFullRawGate input.2.2).length+
          64*consumed.length*input.1.length*(N+1)^2+64*input.1.length*(N+1)^2 :=
        Nat.add_le_add_right hGs _
      _ = (encList encFullRawGate input.2.2).length+
          64*(consumed.length+1)*input.1.length*(N+1)^2 := by ring
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encNat s.2.2).length+16*(N+1)^2 := hGrowOut
      _ ≤ 16*consumed.length*(N+1)^2+16*(N+1)^2 := Nat.add_le_add_right hOut _
      _ = 16*(consumed.length+1)*(N+1)^2 := by ring
lemma raw_common_numerator_fold_encoded_bound (input : RawCommonNumeratorInput)
    (consumed : List RawIndexedWirePair) (s : RawCommonNumeratorState)
    (hPrefix : consumed <+: input.2.1) (hI : rawCommonNumeratorFoldInvariant input consumed s) :
    (encRawCommonNumeratorState s).length ≤ 4096*((encRawCommonNumeratorInput input).length+1)^4 := by
  rcases hI with ⟨hAll,hCount,hGs,hOut⟩
  let N := (encRawCommonNumeratorInput input).length
  let K := (N+1)^2
  have hp := raw_common_numerator_input_payload input
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans ((length_le_length_encList encRawIndexedWirePair input.2.1).trans hp.2.1)
  have hm : input.1.length ≤ N :=
    (length_le_length_encList (encPair encNat encNat) input.1).trans hp.1
  have hK : 1 ≤ K := by dsimp only [K];nlinarith
  have hNK : N ≤ K := by dsimp only [K];nlinarith
  have hNNK : N*N ≤ K := by dsimp only [K];nlinarith
  have hKK : K ≤ K*K := by nlinarith
  have hMul : consumed.length*input.1.length ≤ K := (Nat.mul_le_mul hc hm).trans hNNK
  have hGsScale : 64*consumed.length*input.1.length*K ≤ 64*K*K := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right K (Nat.mul_le_mul_left 64 hMul)
  have hOutScale : 16*consumed.length*K ≤ 16*K*K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_left 16 (hc.trans hNK))
  have hGsBound : (encList encFullRawGate s.2.1).length ≤ N+64*K*K :=
    hGs.trans (Nat.add_le_add hp.2.2 hGsScale)
  have hOutBound := hOut.trans hOutScale
  have hAllBound : (encList (encPair encNat encNat) s.1).length ≤ N := by
    rw [hAll]
    exact hp.1
  rw [raw_common_numerator_state_encoded_length]
  have hPow : (N+1)^4=K*K := by dsimp only [K];ring
  change _ ≤ 4096*(N+1)^4
  rw [hPow]
  nlinarith
end APSCounting893.Main
end Component_95

section Component_96
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_common_numerators :
    ComputableTidilyInPolyTime
      (fun input : RawCommonNumeratorInput =>
        rawCompileCommonNumerators input.1 input.2.1 input.2.2)
      encRawCommonNumeratorInput (encPair (encList encFullRawGate) (encList encNat)) := by
  have hi := id' (encIn := encRawCommonNumeratorInput)
  have hList := hi.snd'.fst'
  have hInit := hi.fst'.prod (hi.snd'.snd'.prod (const (encMid := encList encNat) ([] : List ℕ)))
  have h := foldl_spec (list := fun input : RawCommonNumeratorInput => input.2.1)
    (init := fun input : RawCommonNumeratorInput => (input.1,(input.2.2,[])))
    (step := rawCommonNumeratorStep) hList hInit native_raw_common_numerator_step
    rawCommonNumeratorFoldInvariant raw_common_numerator_fold_initial raw_common_numerator_fold_preserve
    (PolyBounded.of_forall_le 4096 4 (fun _ => le_rfl)) raw_common_numerator_fold_encoded_bound
  have hout := h.1.snd'
  apply hout.of_enc_eq
  intro input
  rw [raw_common_numerator_fold]
  simp only [List.nil_append]
end APSCounting893.Main
end Component_96

section Component_97
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_common_denominator_circuit :
    ComputableTidilyInPolyTime rawCommonDenominatorCircuit encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn := encFullRawCircuit)
  have hData := native_raw_compile_fraction_gates.comp hi.snd'.fst'
  have hLookup : ComputableTidilyInPolyTime
      (fun q : List (ℕ × ℕ) × ℕ => q.1[q.2]?.getD (0,0))
      (encPair (encList (encPair encNat encNat)) encNat) (encPair encNat encNat) := by
    have h := listGetD_binary (encA := encPair encNat encNat) ((0,0) : ℕ × ℕ)
      (fst (encList (encPair encNat encNat)) encNat) (snd (encList (encPair encNat encNat)) encNat)
    apply h.of_enc_eq
    intro q
    simp only [List.getD_eq_getElem?_getD]
  have hSelected := mapWith hLookup hData.snd' hi.snd'.snd'
  have hDens := (map (snd encNat encNat)).comp hSelected
  have hCommon := native_raw_compile_wire_product.comp
    (hDens.prod (hData.fst'.prod (const (encMid := encNat) 0)))
  have hIndexMap := (unary_to_binary.comp (snd (encPair encNat encNat) encUnary)).prod
    (fst (encPair encNat encNat) encUnary)
  have hIndexed := (map hIndexMap).comp ((zipIdx (encPair encNat encNat)).comp hSelected)
  have hNums := native_raw_compile_common_numerators.comp
    (hSelected.prod (hIndexed.prod hCommon.fst'))
  have h := hi.fst'.prod (hNums.fst'.prod (cons' hCommon.snd' hNums.snd'))
  apply h.of_enc_eq
  intro C
  rfl
end APSCounting893.Main
end Component_97

section Component_98
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev RawScaleState := ℕ × (List FullRawGate × List ℕ)
def encRawScaleState : RawScaleState ↪ Word :=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
abbrev RawScaleInput := ℕ × (List ℕ × List FullRawGate)
def encRawScaleInput : RawScaleInput ↪ Word :=
  encPair encNat (encPair (encList encNat) (encList encFullRawGate))
def rawScaleStep (s : RawScaleState) (o : ℕ) : RawScaleState :=
  (s.1,(s.2.1++[fullRawOperation 4 (s.1,o)],s.2.2++[s.2.1.length]))
lemma native_raw_scale_step :
    ComputableTidilyInPolyTime (fun q : RawScaleState × ℕ => rawScaleStep q.1 q.2)
      (encPair encRawScaleState encNat) encRawScaleState := by
  have hs := fst encRawScaleState encNat
  have ho := snd encRawScaleState encNat
  have hU := hs.fst'
  have hGs := hs.snd'.fst'
  have hOutputs := hs.snd'.snd'
  have hGate := native_full_raw_operation.comp ((const 4).prod (hU.prod ho))
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  exact hU.prod ((listAppend' hGs (cons' hGate (const []))).prod
    (listAppend' hOutputs (cons' hK (const []))))
lemma raw_scale_fold (u : ℕ) (input : List ℕ) (gs : List FullRawGate) (outputs : List ℕ) :
    input.foldl rawScaleStep (u,(gs,outputs))=
      (u,((rawCompileScaleOutputs u input gs).1,outputs++(rawCompileScaleOutputs u input gs).2)) := by
  induction input generalizing gs outputs with
  | nil => simp [rawCompileScaleOutputs]
  | cons o input ih =>
    simp only [List.foldl_cons,rawScaleStep]
    rw [ih]
    simp only [rawCompileScaleOutputs,List.append_assoc,List.singleton_append]
lemma raw_scale_input_payload (x : RawScaleInput) :
    x.1.bits.length ≤ (encRawScaleInput x).length ∧
      (encList encNat x.2.1).length ≤ (encRawScaleInput x).length ∧
      (encList encFullRawGate x.2.2).length ≤ (encRawScaleInput x).length := by
  simp only [encRawScaleInput,encPair_apply,List.length_append,length_frame,encNat_apply]
  constructor
  · omega
  · constructor <;> omega
lemma raw_scale_state_encoded_length (s : RawScaleState) :
    (encRawScaleState s).length=2*s.1.bits.length+1+
      (2*(encList encFullRawGate s.2.1).length+1+(encList encNat s.2.2).length) := by
  simp only [encRawScaleState,encPair_apply,List.length_append,length_frame,encNat_apply]
end APSCounting893.Main
end Component_98

section Component_99
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawScaleFoldInvariant (input : RawScaleInput) (consumed : List ℕ) (s : RawScaleState) : Prop :=
  s.1=input.1 ∧ s.2.1.length ≤ input.2.2.length+consumed.length ∧
    (encList encFullRawGate s.2.1).length ≤ (encList encFullRawGate input.2.2).length+
      32*consumed.length*((encRawScaleInput input).length+1) ∧
    (encList encNat s.2.2).length ≤ 8*consumed.length*((encRawScaleInput input).length+1)
lemma raw_scale_fold_initial (input : RawScaleInput) :
    rawScaleFoldInvariant input [] (input.1,(input.2.2,[])) := by
  simp [rawScaleFoldInvariant,encList_nil]
lemma raw_scale_fold_preserve (input : RawScaleInput) (consumed : List ℕ)
    (s : RawScaleState) (o : ℕ) (hPrefix : consumed++[o] <+: input.2.1)
    (hI : rawScaleFoldInvariant input consumed s) :
    rawScaleFoldInvariant input (consumed++[o]) (rawScaleStep s o) := by
  rcases hI with ⟨hU,hCount,hGs,hOut⟩
  let N := (encRawScaleInput input).length
  have hp := raw_scale_input_payload input
  have hInputCount := (length_le_length_encList encNat input.2.1).trans hp.2.1
  have hGsCount := (length_le_length_encList encFullRawGate input.2.2).trans hp.2.2
  have hConsumed := hPrefix.length_le
  simp only [List.length_append,List.length_singleton] at hConsumed
  have hc : consumed.length ≤ N := by dsimp only [N];omega
  have hCountN : s.2.1.length ≤ 2*N := by dsimp only [N];omega
  have hUBits : s.1.bits.length ≤ N := by rw [hU];exact hp.1
  have hMem : o∈input.2.1 := hPrefix.subset (by simp)
  have hoBits := (member_encoded_length_le encNat input.2.1 o hMem).trans hp.2.1
  simp only [encNat_apply] at hoBits
  have hGateFrame := full_raw_operation_frame_bits_bound 4 s.1 o N (by decide) hUBits hoBits
  have hWireBits := (raw_sparse_bits_length_le_self s.2.1.length).trans hCountN
  have hOutputFrame : (frame (encNat s.2.1.length)).length ≤ 8*(N+1) := by
    simp only [length_frame,encNat_apply]
    omega
  refine ⟨hU,?_,?_,?_⟩
  · change (s.2.1++[fullRawOperation 4 (s.1,o)]).length ≤ _
    simp only [List.length_append,List.length_singleton]
    omega
  · change (encList encFullRawGate (s.2.1++[fullRawOperation 4 (s.1,o)])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil,
      List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.2.1).length+32*(N+1) := by omega
      _ ≤ (encList encFullRawGate input.2.2).length+
          32*consumed.length*(N+1)+32*(N+1) := Nat.add_le_add_right hGs _
      _ = (encList encFullRawGate input.2.2).length+
          32*(consumed.length+1)*(N+1) := by ring
  · change (encList encNat (s.2.2++[s.2.1.length])).length ≤ _
    simp only [encList_append,encList_cons,encList_nil,List.length_append,List.length_nil,
      List.length_singleton]
    calc
      _ ≤ (encList encNat s.2.2).length+8*(N+1) := by omega
      _ ≤ 8*consumed.length*(N+1)+8*(N+1) := Nat.add_le_add_right hOut _
      _ = 8*(consumed.length+1)*(N+1) := by ring
lemma raw_scale_fold_encoded_bound (input : RawScaleInput) (consumed : List ℕ)
    (s : RawScaleState) (hPrefix : consumed <+: input.2.1)
    (hI : rawScaleFoldInvariant input consumed s) :
    (encRawScaleState s).length ≤ 1024*((encRawScaleInput input).length+1)^2 := by
  rcases hI with ⟨hU,hCount,hGs,hOut⟩
  let N := (encRawScaleInput input).length
  have hp := raw_scale_input_payload input
  have hc : consumed.length ≤ N :=
    hPrefix.length_le.trans ((length_le_length_encList encNat input.2.1).trans hp.2.1)
  have hGsScale : 32*consumed.length*(N+1) ≤ 32*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 32 hc)
  have hOutScale : 8*consumed.length*(N+1) ≤ 8*N*(N+1) :=
    Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 8 hc)
  have hGsBound := hGs.trans (Nat.add_le_add hp.2.2 hGsScale)
  have hOutBound := hOut.trans hOutScale
  have hUBits : s.1.bits.length ≤ N := by rw [hU];exact hp.1
  rw [raw_scale_state_encoded_length]
  change _ ≤ 1024*(N+1)^2
  nlinarith
end APSCounting893.Main
end Component_99

section Component_100
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_compile_scale_outputs :
    ComputableTidilyInPolyTime
      (fun input : RawScaleInput => rawCompileScaleOutputs input.1 input.2.1 input.2.2)
      encRawScaleInput (encPair (encList encFullRawGate) (encList encNat)) := by
  have hi := id' (encIn := encRawScaleInput)
  have hInit := hi.fst'.prod (hi.snd'.snd'.prod (const (encMid := encList encNat) ([] : List ℕ)))
  have h := foldl_spec (list := fun input : RawScaleInput => input.2.1)
    (init := fun input : RawScaleInput => (input.1,(input.2.2,[]))) (step := rawScaleStep)
    hi.snd'.fst' hInit native_raw_scale_step rawScaleFoldInvariant
    raw_scale_fold_initial raw_scale_fold_preserve
    (PolyBounded.of_forall_le 1024 2 (fun _ => le_rfl)) raw_scale_fold_encoded_bound
  have hout := h.1.snd'
  apply hout.of_enc_eq
  intro input
  rw [raw_scale_fold]
  simp only [List.nil_append]
end APSCounting893.Main
end Component_100

section Component_101
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_shift_gate_variable :
    ComputableTidilyInPolyTime rawShiftGateVariable encFullRawGate encFullRawGate := by
  have hi := id' (encIn := encFullRawGate)
  exact ite_decide (decide_eq' hi.fst' (const 0))
    (native_full_raw_variable.comp (binary_add' hi.snd'.fst' (const 1))) hi
lemma native_raw_with_denominator_variable :
    ComputableTidilyInPolyTime rawWithDenominatorVariable encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn := encFullRawCircuit)
  have hGs := (map native_raw_shift_gate_variable).comp hi.snd'.fst'
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  have hHead := (headD (encA := encNat) (encL := encList encNat) (0 : ℕ)).comp hi.snd'.snd'
  have hTail := (tail (encA := encNat) (encL := encList encNat)).comp hi.snd'.snd'
  have hVar := const (encIn := encFullRawCircuit) (encMid := encFullRawGate) (fullRawVariable 0)
  have hOne := const (encIn := encFullRawCircuit) (encMid := encFullRawGate) (fullRawConstant rawUnitScalar)
  have hMul := native_full_raw_operation.comp ((const 4).prod (hK.prod hHead))
  have hSub := native_full_raw_operation.comp ((const 3).prod
    ((binary_add' hK (const 2)).prod (binary_add' hK (const 1))))
  have hInitial := listAppend' hGs (cons' hVar (cons' hOne (cons' hMul (cons' hSub (const [])))))
  have hScaled := native_raw_compile_scale_outputs.comp (hK.prod (hTail.prod hInitial))
  have h := (binary_add' hi.fst' (const 1)).prod
    (hScaled.fst'.prod (cons' (binary_add' hK (const 3)) hScaled.snd'))
  apply h.of_enc_eq
  intro B
  rfl
lemma native_raw_division_removed_circuit :
    ComputableTidilyInPolyTime rawDivisionRemovedCircuit encFullRawCircuit encFullRawCircuit :=
  native_raw_with_denominator_variable.comp native_raw_common_denominator_circuit
end APSCounting893.Main
end Component_101

section Component_102
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawCircuitInputOutputs (C : FullRawCircuit) : FullRawCircuit :=
  let r := min C.1 (C.2.1.length+1)
  (C.1,(C.2.1++(List.range r).map fullRawVariable,
    C.2.2++(List.range r).map (fun i => C.2.1.length+i)))
lemma native_raw_circuit_input_outputs :
    ComputableTidilyInPolyTime rawCircuitInputOutputs encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hLength := (length_list encFullRawGate).comp hi.snd'.fst'
  have hBound := unary_add.comp (hLength.prod (const (1 : ℕ)))
  have hBoundB := unary_to_binary.comp hBound
  have hMin0 := ite_decide (binary_le' hi.fst' hBoundB) hi.fst' hBoundB
  have hMin : ComputableTidilyInPolyTime
      (fun C : FullRawCircuit => min C.1 (C.2.1.length+1)) encFullRawCircuit encNat := by
    apply hMin0.of_enc_eq
    intro C
    split_ifs with h
    · exact congrArg encNat (min_eq_left h)
    · exact congrArg encNat (min_eq_right (Nat.le_of_not_ge h))
  have hUnary := binary_to_unary_bounded hMin hBound (fun _ => Nat.min_le_right _ _)
  have hRange := range.comp hUnary
  have hVariable := native_full_raw_variable.comp unary_to_binary
  have hVars := (map hVariable).comp hRange
  have hWire : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1+p.2)
      (encPair encUnary encUnary) encNat :=
    binary_add' (unary_to_binary.comp (fst encUnary encUnary))
      (unary_to_binary.comp (snd encUnary encUnary))
  have hWires := mapWith hWire hLength hRange
  exact hi.fst'.prod ((listAppend' hi.snd'.fst' hVars).prod
    (listAppend' hi.snd'.snd' hWires))
end APSCounting893.Main
end Component_102

section Component_103
set_option autoImplicit false
namespace APSCounting893.Main
def decodeAllRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤5 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeAllRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeAllRawGateBody (tag,w))
def decodeAllRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeAllRawGate) (decoderList decodeNat))
end APSCounting893.Main
end Component_103

section Component_104
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_decode_all_raw_gate_body :
    ComputableTidilyInPolyTime decodeAllRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 5)) hOperation (const none)))
lemma native_decode_all_raw_gate :
    ComputableTidilyInPolyTime decodeAllRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_all_raw_gate_body
lemma native_decode_all_raw_circuit :
    ComputableTidilyInPolyTime decodeAllRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeAllRawGate native_decode_all_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
end APSCounting893.Main
end Component_104

section Component_105
set_option autoImplicit false
namespace APSCounting893.Main
lemma decode_all_raw_gate_code {n : ℕ} (g : ArithmeticGate n)
    (rest : Word) :
    decodeAllRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderWith,decoderPair]
lemma decode_all_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (rest : Word) :
    decodeAllRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeAllRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeAllRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_all_raw_gate_code g tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeAllRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeAllRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_105

section Component_106
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma raw_circuit_input_outputs_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) :
    rawCircuitInputOutputs C.fullRaw=(circuitWithInputOutputs C).fullRaw := by
  simp only [rawCircuitInputOutputs,ArithmeticCircuit.fullRaw,circuitWithInputOutputs,
    List.length_map,min_eq_left hCompact,List.map_append,List.map_ofFn]
  simp only [range_map_eq_ofFn]
  rfl
def circuitInputOutputWordConverter (x : Word) : Word :=
  fullRawCircuitWord (rawCircuitInputOutputs
    (((decodeAllRawCircuit x).getD ((0,([],[])),[])).1))
lemma native_circuit_input_output_word_converter :
    ComputableTidilyInPolyTime circuitInputOutputWordConverter encBits encBits := by
  have hC := (optionGetDWithInput native_decode_all_raw_circuit
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
  exact native_full_raw_circuit_word.comp (native_raw_circuit_input_outputs.comp hC)
lemma circuit_input_output_word_converter_code {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) :
    circuitInputOutputWordConverter C.encode=(circuitWithInputOutputs C).encode := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  simp only [circuitInputOutputWordConverter,hDecode,Option.getD_some]
  rw [raw_circuit_input_outputs_typed C hCompact,full_raw_circuit_word_typed]
end APSCounting893.Main
end Component_106

section Component_107
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def shiftExposeCircuit {n : ℕ} (C : ArithmeticCircuit n) : ArithmeticCircuit (n+2) :=
  circuitWithInputOutputs (C.mapVariables (fun i => i.succ.succ))
def rawShiftExposeCircuit (C : FullRawCircuit) : FullRawCircuit :=
  let q := min (C.1+2) (C.2.1.length+3)
  let gs := C.2.1.map (rawShiftGateVariable ∘ rawShiftGateVariable)
  (C.1+2,(gs++(List.range q).map fullRawVariable,
    C.2.2++(List.range q).map (fun i => C.2.1.length+i)))
lemma native_raw_shift_expose_circuit :
    ComputableTidilyInPolyTime rawShiftExposeCircuit encFullRawCircuit encFullRawCircuit := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hArity := binary_add' hi.fst' (const 2)
  have hLength := (length_list encFullRawGate).comp hi.snd'.fst'
  have hBound := unary_add.comp (hLength.prod (const (3 : ℕ)))
  have hBoundB := unary_to_binary.comp hBound
  have hMin0 := ite_decide (binary_le' hArity hBoundB) hArity hBoundB
  have hMin : ComputableTidilyInPolyTime
      (fun C : FullRawCircuit => min (C.1+2) (C.2.1.length+3)) encFullRawCircuit encNat := by
    apply hMin0.of_enc_eq
    intro C
    split_ifs with h
    · exact congrArg encNat (min_eq_left h)
    · exact congrArg encNat (min_eq_right (Nat.le_of_not_ge h))
  have hRange := range.comp (binary_to_unary_bounded hMin hBound (fun _ => Nat.min_le_right _ _))
  have hVars := (map (native_full_raw_variable.comp unary_to_binary)).comp hRange
  have hGs := (map (native_raw_shift_gate_variable.comp native_raw_shift_gate_variable)).comp hi.snd'.fst'
  have hWire : ComputableTidilyInPolyTime (fun p : ℕ×ℕ => p.1+p.2)
      (encPair encUnary encUnary) encNat :=
    binary_add' (unary_to_binary.comp (fst encUnary encUnary)) (unary_to_binary.comp (snd encUnary encUnary))
  have hWires := mapWith hWire hLength hRange
  exact hArity.prod ((listAppend' hGs hVars).prod (listAppend' hi.snd'.snd' hWires))
lemma raw_shift_expose_circuit_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) : rawShiftExposeCircuit C.fullRaw=(shiftExposeCircuit C).fullRaw := by
  have hGate (g : ArithmeticGate n) : rawShiftGateVariable (rawShiftGateVariable g.fullRaw)=
      (g.mapVariables (fun i => i.succ.succ)).fullRaw := by
    cases g <;> simp [rawShiftGateVariable,ArithmeticGate.fullRaw,ArithmeticGate.mapVariables,
      fullRawVariable,fullRawConstant,fullRawOperation]
  simp only [rawShiftExposeCircuit,ArithmeticCircuit.fullRaw,List.length_map,
    min_eq_left (by omega : n+2≤C.gates.length+3),shiftExposeCircuit,circuitWithInputOutputs,
    ArithmeticCircuit.mapVariables,List.map_append,List.map_map,List.map_ofFn]
  rw [range_map_eq_ofFn,range_map_eq_ofFn]
  congr 2
  apply congrArg₂ List.append
  · exact List.map_congr_left (fun g hg => hGate g)
  · rfl
def shiftExposeCircuitWord (x : Word) : Word :=
  fullRawCircuitWord (rawShiftExposeCircuit (((decodeAllRawCircuit x).getD ((0,([],[])),[])).1))
lemma native_shift_expose_circuit_word : ComputableTidilyInPolyTime shiftExposeCircuitWord encBits encBits := by
  have hC := (optionGetDWithInput native_decode_all_raw_circuit
    (const (((0,([],[])),[]) : FullRawCircuit×Word))).fst'
  exact native_full_raw_circuit_word.comp (native_raw_shift_expose_circuit.comp hC)
lemma shift_expose_circuit_word_code {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) : shiftExposeCircuitWord C.encode=(shiftExposeCircuit C).encode := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  simp only [shiftExposeCircuitWord,hDecode,Option.getD_some]
  rw [raw_shift_expose_circuit_typed C hCompact,full_raw_circuit_word_typed]
end APSCounting893.Main
end Component_107

section Component_108
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def parametricProjectionCircuit {n : ℕ} (C : ArithmeticCircuit n) (B : ℕ) : ArithmeticCircuit (n+2) :=
  composeCircuit (sparseToArithmeticCircuit (parametricProjectionSparse C.outputs.length n B)) (shiftExposeCircuit C)
def rawParametricProjectionCircuitData (q : Word×ℕ) : RawParametricProjectionInput :=
  let C := (((decodeAllRawCircuit q.1).getD ((0,([],[])),[])).1)
  ((C.2.2.length,min C.1 (C.2.1.length+1)),q.2)
lemma native_raw_parametric_projection_circuit_data :
    ComputableTidilyInPolyTime rawParametricProjectionCircuitData
      (encPair encBits encNat) encRawParametricProjectionInput := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hC := (optionGetDWithInput (native_decode_all_raw_circuit.comp hi.fst')
    (const (((0,([],[])),[]) : FullRawCircuit×Word))).fst'
  have hM := (length_list encNat).comp hC.snd'.snd'
  have hBound := unary_add.comp (((length_list encFullRawGate).comp hC.snd'.fst').prod (const (1 : ℕ)))
  have hBoundB := unary_to_binary.comp hBound
  have hMin0 := ite_decide (binary_le' hC.fst' hBoundB) hC.fst' hBoundB
  have hMin : ComputableTidilyInPolyTime
      (fun q : Word×ℕ =>
        let C := (((decodeAllRawCircuit q.1).getD ((0,([],[])),[])).1)
        min C.1 (C.2.1.length+1)) (encPair encBits encNat) encNat := by
    apply hMin0.of_enc_eq
    intro q
    split_ifs with h
    · exact congrArg encNat (min_eq_left h)
    · exact congrArg encNat (min_eq_right (Nat.le_of_not_ge h))
  have hN := binary_to_unary_bounded hMin hBound (fun _ => Nat.min_le_right _ _)
  exact (hM.prod hN).prod hi.snd'
lemma raw_parametric_projection_circuit_data_typed {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) (B : ℕ) :
    rawParametricProjectionCircuitData (C.encode,B)=((C.outputs.length,n),B) := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  simp only [rawParametricProjectionCircuitData,hDecode,Option.getD_some,ArithmeticCircuit.fullRaw,
    List.length_map,min_eq_left hCompact]
lemma native_parametric_projection_circuit_queries :
    ∃ query : Word×ℕ → Word,
      ComputableTidilyInPolyTime query (encPair encBits encNat) encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),n≤C.gates.length+1 →
        ∀ B,query (C.encode,B)=(parametricProjectionCircuit C B).encode := by
  obtain ⟨sparse,hSparse,hSparseCode⟩ := uniform_sparse_circuit_encoding
  obtain ⟨compose,hCompose,hComposeCode⟩ := uniform_circuit_composition_encoding
  let query : Word×ℕ → Word := fun q => (compose (pairWord
    (sparse ([true,false,false]++rawParametricProjectionSparseWord (rawParametricProjectionCircuitData q)))
    ([false,false,false]++shiftExposeCircuitWord q.1))).drop 3
  have hi := id' (encIn:=encPair encBits encNat)
  have hSparseWord := hSparse.comp (bitsAppend (const [true,false,false])
    (native_raw_parametric_projection_sparse_word.comp native_raw_parametric_projection_circuit_data))
  have hShift := bitsAppend (const [false,false,false]) (native_shift_expose_circuit_word.comp hi.fst')
  have hPair := bitsAppend ((bitsFrame encBits).comp hSparseWord) hShift
  have hQuery : ComputableTidilyInPolyTime query (encPair encBits encNat) encBits :=
    bitsDropWithInput (hCompose.comp hPair) (const (3 : ℕ))
  refine ⟨query,hQuery,?_⟩
  intro n C hCompact B
  dsimp only [query]
  rw [raw_parametric_projection_circuit_data_typed C hCompact B,raw_parametric_projection_sparse_word_typed,
    shift_expose_circuit_word_code C hCompact]
  have hSparseRat := hSparseCode .rational (C.outputs.length+(n+2)) (parametricProjectionSparse C.outputs.length n B)
  simp only [CoefficientPresentation.encode,List.cons_append,List.nil_append] at hSparseRat
  simp only [List.cons_append,List.nil_append]
  rw [hSparseRat]
  have hComposeRat := hComposeCode .rational (C.outputs.length+(n+2)) (n+2)
    (sparseToArithmeticCircuit (parametricProjectionSparse C.outputs.length n B)) (shiftExposeCircuit C)
  simp only [CoefficientPresentation.encode,List.cons_append,List.nil_append] at hComposeRat
  rw [hComposeRat]
  simp only [List.drop_succ_cons,List.drop_zero]
  rfl
end APSCounting893.Main
end Component_108

section Component_109
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma shift_expose_circuit_semantics (P : CoefficientPresentation) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit P (shiftExposeCircuit C) ∧
      (∀ g∈(shiftExposeCircuit C).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (shiftExposeCircuit C).outputs.length=C.outputs.length+(n+2),
        ∀ j : Fin (C.outputs.length+(n+2)),
          circuitPolynomials P (shiftExposeCircuit C) (Fin.cast hCount.symm j)=
            Fin.addCases
              (fun j => MvPolynomial.rename (fun i : Fin n => i.succ.succ) (circuitPolynomials P C j))
              MvPolynomial.X j := by
  let D := C.mapVariables (fun i => i.succ.succ)
  obtain ⟨hD,hDPolys⟩ := division_free_circuit_map_variables_correct P (fun i : Fin n => i.succ.succ) C hValid (by
    intro g hg
    cases g <;> try trivial
    exact hNoDiv _ hg)
  have hDN : ∀ g∈D.gates,match g with | .div _ _ => False | _ => True := by
    intro g hg
    change g∈C.gates.map (ArithmeticGate.mapVariables (fun i : Fin n => i.succ.succ)) at hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    cases a with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact hNoDiv (.div a b) ha
  obtain ⟨hA,hAN,hCount,hPolys⟩ := circuit_input_output_correctness_proof P D hD (by
    intro g hg
    have h := hDN g hg
    cases g <;> first | trivial | exact h)
  have hCountActual : (shiftExposeCircuit C).outputs.length=C.outputs.length+(n+2) := hCount
  refine ⟨hA,?_,hCountActual,?_⟩
  · intro g hg
    have h := hAN g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact h
  · intro j
    have h := hPolys j
    change circuitPolynomials P (shiftExposeCircuit C) (Fin.cast hCountActual.symm j)=_ at h
    rw [h]
    apply congrArg (fun v : Fin C.outputs.length → MvPolynomial (Fin (n+2)) P.Field =>
      Fin.addCases (m:=C.outputs.length) (n:=n+2)
        (motive:=fun _ => MvPolynomial (Fin (n+2)) P.Field) v MvPolynomial.X j)
    funext k
    exact hDPolys k
end APSCounting893.Main
end Component_109

section Component_110
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def fullDimensionAugmentation {R : Type} [CommRing R] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) : Fin (m+(n+1)) → MvPolynomial (Fin (n+1)) R :=
  Fin.addCases (fun j => MvPolynomial.rename Fin.succ (F j))
    (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X 0*MvPolynomial.X i.succ))
end APSCounting893.Main
end Component_110

section Component_111
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma exposed_augmentation_substitution {K : Type} [Field K] {m n : ℕ}
    (F : Fin m → MvPolynomial (Fin n) K) (j : Fin (m+(n+1))) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases (fun j => MvPolynomial.rename (fun i : Fin n => i.succ.succ) (F j)) MvPolynomial.X))
      (exposedAugmentationCoordinates (K:=K) m n j)=
        MvPolynomial.rename Fin.succ (fullDimensionAugmentation F j) := by
  classical
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [exposedAugmentationCoordinates,fullDimensionAugmentation,MvPolynomial.rename_rename,Function.comp_def]
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [exposedAugmentationCoordinates,fullDimensionAugmentation]
lemma parametric_projection_circuit_correctness (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) (B : ℕ) :
    ValidCircuit P (parametricProjectionCircuit C B) ∧
      (∀ g∈(parametricProjectionCircuit C B).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hCount : (parametricProjectionCircuit C B).outputs.length=n+2,
        ∀ i : Fin (n+2),
          circuitPolynomials P (parametricProjectionCircuit C B) (Fin.cast hCount.symm i)=
            ∑ j : Fin (C.outputs.length+(n+1)),MvPolynomial.X 0^(B^(finProdFinEquiv (i,j.succ)).val)*
              MvPolynomial.rename Fin.succ (fullDimensionAugmentation (circuitPolynomials P C) j) := by
  classical
  let S := parametricProjectionSparse C.outputs.length n B
  let A := shiftExposeCircuit C
  let T := sparseToArithmeticCircuit S
  obtain ⟨hA,hAN,hACount,hAPolys⟩ := shift_expose_circuit_semantics P C hValid (by
    intro g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact hNoDiv (.div a b) hg)
  obtain ⟨hT,hTN,hAPS,hTCount,hTPolys⟩ := sparse_circuit_correctness P S
    (parametric_projection_sparse_valid P C.outputs.length n B)
  obtain ⟨hW,hWN,hWCount,hWPolys⟩ := compose_circuit_correctness P T A hT hA (by
    intro g hg
    have h := hTN g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact h) (by
    intro g hg
    have h := hAN g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact h) hACount
  have hTC : T.outputs.length=n+2 := hTCount.trans (parametric_projection_sparse_length C.outputs.length n B)
  have hCount : (parametricProjectionCircuit C B).outputs.length=n+2 := hWCount.trans hTC
  let U : Fin (C.outputs.length+(n+2)) → MvPolynomial (Fin (n+2)) P.Field :=
    fun j => circuitPolynomials P A (Fin.cast hACount.symm j)
  have hU : U=Fin.addCases (fun j => MvPolynomial.rename (fun i : Fin n => i.succ.succ)
      (circuitPolynomials P C j)) MvPolynomial.X := funext hAPolys
  let phi := MvPolynomial.eval₂Hom (MvPolynomial.C : P.Field →+* MvPolynomial (Fin (n+2)) P.Field) U
  have hTheta : phi (MvPolynomial.X ((0 : Fin (n+2)).natAdd C.outputs.length))=MvPolynomial.X 0 := by
    simp [phi,hU]
  have hAug (j : Fin (C.outputs.length+(n+1))) :
      phi (exposedAugmentationCoordinates (K:=P.Field) C.outputs.length n j)=
        MvPolynomial.rename Fin.succ (fullDimensionAugmentation (circuitPolynomials P C) j) := by
    simpa only [phi,hU] using exposed_augmentation_substitution (circuitPolynomials P C) j
  refine ⟨hW,?_,hCount,?_⟩
  · intro g hg
    have h := hWN g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact h
  · intro i
    let a : Fin S.length := Fin.cast (parametric_projection_sparse_length C.outputs.length n B).symm i
    let b : Fin T.outputs.length := Fin.cast hTCount.symm a
    have hIndex : Fin.cast hWCount.symm b=Fin.cast hCount.symm i := Fin.ext rfl
    have hWRow := hWPolys b
    rw [hIndex] at hWRow
    have hTRow := hTPolys a
    have hSparse := parametric_projection_sparse_polynomial P C.outputs.length n B i
    have hTFinal := hTRow.trans hSparse
    have hMapped := congrArg phi hTFinal
    apply hWRow.trans (hMapped.trans ?_)
    simp only [map_sum,map_mul,map_pow,hTheta,hAug]
end APSCounting893.Main
end Component_111

section Component_112
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finsupp_map_succ_eq_cons_zero {n : ℕ} (e : Fin n →₀ ℕ) :
    e.mapDomain Fin.succ=e.cons 0 := by
  classical
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Finsupp.mapDomain_of_notMem_range e 0 (by
      rintro ⟨j,hj⟩
      exact Fin.succ_ne_zero j hj)]
    simp
  · rw [Finsupp.mapDomain_apply (Fin.succ_injective n)]
    simp
lemma dummy_polynomial_coefficient {R : Type} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ) (r : ℕ) :
    (MvPolynomial.rename Fin.succ p).coeff (e.cons r)=if r=0 then p.coeff e else 0 := by
  classical
  by_cases hr : r=0
  · subst r
    rw [if_pos rfl,←finsupp_map_succ_eq_cons_zero]
    exact MvPolynomial.coeff_rename_mapDomain Fin.succ (Fin.succ_injective n) p e
  · rw [if_neg hr]
    apply MvPolynomial.coeff_rename_eq_zero
    intro f hf
    have hZero := Finsupp.mapDomain_of_notMem_range (f:=Fin.succ) f 0 (by
      rintro ⟨j,hj⟩
      exact Fin.succ_ne_zero j hj)
    have h := congrArg (fun a : Fin (n+1) →₀ ℕ => a 0) hf
    rw [hZero] at h
    have hR : 0=r := by simpa only [Finsupp.cons_zero] using h
    exact False.elim (hr hR.symm)
end APSCounting893.Main
end Component_112

section Component_113
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma option_right_monomial {R σ:Type} [CommSemiring R] (m:Option σ →₀ ℕ) (r:R) :
    optionEquivRight R σ (monomial m r)=monomial m.some (Polynomial.monomial (m none) r) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [MvPolynomial.monomial_eq,←Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Option.elim_none,
      Option.elim_some,map_mul,mul_assoc]
    simp only [mul_comm,map_finsuppProd,map_pow]
    rfl
  · simp
  · intros;rw [pow_add]
lemma option_right_coefficient {R σ:Type} [CommSemiring R]
    (n:Option σ →₀ ℕ) (P:MvPolynomial (Option σ) R) :
    ((optionEquivRight R σ P).coeff n.some).coeff (n none)=P.coeff n := by
  induction P using MvPolynomial.induction_on' generalizing n with
  | monomial m r=>
    classical
    rw [option_right_monomial]
    simp only [MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,apply_ite,Polynomial.coeff_zero]
    by_cases hm:m=n
    · simp [hm]
    · rw [if_neg hm]
      by_cases hSome:m.some=n.some
      · rw [if_pos hSome,Polynomial.coeff_monomial]
        have hNone:m none≠n none := by
          intro hNone
          apply hm
          apply Finsupp.ext
          intro i
          cases i with
          | none=>exact hNone
          | some i=>exact congrArg (fun e:σ →₀ ℕ=>e i) hSome
        simp only [hNone,ite_false]
      · rw [if_neg hSome,Polynomial.coeff_zero]
  | add P Q hP hQ=>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hP,hQ]
lemma option_right_coefficient_aux {R σ:Type} [CommSemiring R]
    (e:σ →₀ ℕ) (P:MvPolynomial (Option σ) R) (k:ℕ) :
    ((optionEquivRight R σ P).coeff e).coeff k=P.coeff (e.optionElim k) := by
  simpa using option_right_coefficient (e.optionElim k) P
end APSCounting893.Main
end Component_113

section Component_114
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def finitePolynomialCoefficientEquiv (R:Type) [CommSemiring R] (n:ℕ) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (MvPolynomial.renameEquiv R (_root_.finSuccEquiv n)).trans (MvPolynomial.optionEquivRight R (Fin n))
lemma finite_polynomial_coefficient_equiv_coeff {R:Type} [CommSemiring R] (n:ℕ)
    (P:MvPolynomial (Fin (n+1)) R) (e:Fin n →₀ ℕ) (k:ℕ) :
    ((finitePolynomialCoefficientEquiv R n P).coeff e).coeff k=P.coeff (e.cons k) := by
  change ((optionEquivRight R (Fin n) (rename (_root_.finSuccEquiv n) P)).coeff e).coeff k=_
  rw [option_right_coefficient_aux]
  have hMap:(e.cons k).mapDomain (_root_.finSuccEquiv n)=e.optionElim k := by
    apply Finsupp.ext
    intro i
    cases i <;> simp
  rw [←hMap,MvPolynomial.coeff_rename_mapDomain _ (_root_.finSuccEquiv n).injective]
lemma finite_polynomial_coefficient_degree_lt (n B:ℕ) (hB:0 < B)
    (P:MvPolynomial (Fin (n+1)) ℤ)
    (hSupport:∀m∈P.support,∀i,m i < B) (e:Fin n →₀ ℕ) :
    ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree < B := by
  by_cases hZero:(finitePolynomialCoefficientEquiv ℤ n P).coeff e=0
  · simpa only [hZero,Polynomial.natDegree_zero] using hB
  · have hCoeff:((finitePolynomialCoefficientEquiv ℤ n P).coeff e).coeff
        ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree≠0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hZero
    rw [finite_polynomial_coefficient_equiv_coeff] at hCoeff
    have hh:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) 0
    simpa using hh
end APSCounting893.Main
end Component_114

section Component_115
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftPolynomial_pderiv {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    MvPolynomial.pderiv i (shiftPolynomial r p)=shiftPolynomial r (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [shiftPolynomial] at *
    change MvPolynomial.pderiv i ((MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) p)=
      (MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) (MvPolynomial.pderiv i p) at hp
    obtain rfl|h:=eq_or_ne j i
    · simp [hp,Derivation.leibniz,smul_eq_mul]
    · simp [hp,Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne h]
lemma eval_zero_shiftPolynomial {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (fun _=>0) (shiftPolynomial r p)=MvPolynomial.eval r p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>simpa [shiftPolynomial,map_mul] using congrArg (fun a=>a*r j) hp
end APSCounting893.Main
end Component_115

section Component_116
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_zero_eq_eval_zero {K σ : Type} [CommRing K] (p : MvPolynomial σ K) :
    p.coeff 0=MvPolynomial.eval (fun _=>0) p := by
  simpa only [MvPolynomial.eval_zero'] using (show p.coeff 0=MvPolynomial.constantCoeff p from rfl)
lemma coefficient_single_eq_eval_zero_pderiv {K σ : Type} [CommRing K]
    (p : MvPolynomial σ K) (i : σ) :
    p.coeff (Finsupp.single i 1)=MvPolynomial.eval (fun _=>0) (MvPolynomial.pderiv i p) := by
  classical
  rw [←coefficient_zero_eq_eval_zero,MvPolynomial.coeff_pderiv]
  simp
lemma shiftPolynomial_constant_coefficient {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    (shiftPolynomial r p).coeff 0=MvPolynomial.eval r p := by
  rw [coefficient_zero_eq_eval_zero,eval_zero_shiftPolynomial]
lemma shiftPolynomial_linear_coefficient {K σ : Type} [CommRing K]
    (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    (shiftPolynomial r p).coeff (Finsupp.single i 1)=MvPolynomial.eval r (MvPolynomial.pderiv i p) := by
  rw [coefficient_single_eq_eval_zero_pderiv,shiftPolynomial_pderiv,eval_zero_shiftPolynomial]
end APSCounting893.Main
end Component_116

section Component_117
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
lemma polynomialAtParameter_pderiv_succ {K : Type} [CommRing K] {n : ℕ} (p : Polynomial K) (i : Fin n) :
    MvPolynomial.pderiv i.succ (polynomialAtParameter n p)=0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,hp,hq,add_zero]
  | monomial k a=>
    simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
    simp [Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero i))]
end APSCounting893.Main
end Component_117

section Component_118
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_monomial {K : Type} [CommRing K] {n : ℕ}
    (u : Fin n →₀ ℕ) (r : ℕ) (a : K) :
    flattenPolynomialParameter (MvPolynomial.monomial u (Polynomial.monomial r a)) =
      MvPolynomial.monomial (u.cons r) a := by
  classical
  rw [flattenPolynomialParameter,MvPolynomial.eval₂Hom_monomial]
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    MvPolynomial.monomial_eq,Finsupp.prod_pow]
  rw [Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero,Finsupp.cons_succ]
  ring
lemma flatten_polynomial_parameter_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (u : Fin n →₀ ℕ) (r : ℕ) :
    (flattenPolynomialParameter p).coeff (u.cons r) = (p.coeff u).coeff r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,
        Polynomial.coeff_add] at ha hb ⊢
      rw [ha,hb]
    | monomial j a =>
      rw [flatten_polynomial_parameter_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases huv : v = u
      · subst v
        by_cases hj : j = r
        · subst j
          simp
        · have hne : u.cons j ≠ u.cons r := by
            intro h
            exact hj (congrArg (fun e : Fin (n+1) →₀ ℕ => e 0) h)
          simp [hne,hj,Ne.symm hj,Polynomial.coeff_monomial]
      · have hne : v.cons j ≠ u.cons r := by
          intro h
          apply huv
          ext i
          exact congrArg (fun e : Fin (n+1) →₀ ℕ => e i.succ) h
        simp [hne,huv,Ne.symm huv]
end APSCounting893.Main
end Component_118

section Component_119
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_polynomial_coefficient_equiv_flatten {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    finitePolynomialCoefficientEquiv R n (flattenPolynomialParameter p) = p := by
  ext u r
  rw [finite_polynomial_coefficient_equiv_coeff,flatten_polynomial_parameter_coeff]
lemma generator_auxiliary_flatten_eq_equiv_symm {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter p = (finitePolynomialCoefficientEquiv R n).symm p := by
  apply (finitePolynomialCoefficientEquiv R n).injective
  rw [finite_polynomial_coefficient_equiv_flatten,AlgEquiv.apply_symm_apply]
end APSCounting893.Main
end Component_119

section Component_120
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma finite_polynomial_parameter_dummy {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    finitePolynomialCoefficientEquiv R n (MvPolynomial.rename Fin.succ p)=MvPolynomial.map Polynomial.C p := by
  ext e r
  rw [finite_polynomial_coefficient_equiv_coeff,dummy_polynomial_coefficient,MvPolynomial.coeff_map,Polynomial.coeff_C]
end APSCounting893.Main
end Component_120

section Component_121
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_constant_map {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) :
    flattenPolynomialParameter (MvPolynomial.map Polynomial.C p)=MvPolynomial.rename Fin.succ p := by
  apply (finitePolynomialCoefficientEquiv K n).injective
  rw [finite_polynomial_coefficient_equiv_flatten,finite_polynomial_parameter_dummy]
noncomputable def parametricProjectionFamily {K : Type} [CommRing K] {r m : ℕ}
    (F : Fin (m+1) → MvPolynomial (Fin r) K) (B : ℕ) :
    Fin (r+1) → MvPolynomial (Fin r) (Polynomial K) :=
  fun i => ∑ j : Fin (m+1),MvPolynomial.C (Polynomial.X^(B^(finProdFinEquiv (i,j.succ)).val))*
    MvPolynomial.map Polynomial.C (F j)
lemma flatten_parametric_projection_family {K : Type} [CommRing K] {r m : ℕ}
    (F : Fin (m+1) → MvPolynomial (Fin r) K) (B : ℕ) (i : Fin (r+1)) :
    flattenPolynomialParameter (parametricProjectionFamily F B i)=
      ∑ j : Fin (m+1),MvPolynomial.X 0^(B^(finProdFinEquiv (i,j.succ)).val)*
        MvPolynomial.rename Fin.succ (F j) := by
  let flat : MvPolynomial (Fin r) (Polynomial K) →+* MvPolynomial (Fin (r+1)) K :=
    MvPolynomial.eval₂Hom (polynomialAtParameter r) (fun i => MvPolynomial.X i.succ)
  change flat (∑ j : Fin (m+1),MvPolynomial.C (Polynomial.X^(B^(finProdFinEquiv (i,j.succ)).val))*
    MvPolynomial.map Polynomial.C (F j))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  change flat (MvPolynomial.C (Polynomial.X^(B^(finProdFinEquiv (i,j.succ)).val)))*
    flattenPolynomialParameter (MvPolynomial.map Polynomial.C (F j))=_
  rw [flatten_polynomial_parameter_constant_map]
  congr 1
  simp [flat,polynomialAtParameter]
lemma map_parametric_projection_family {K L : Type} [CommRing K] [CommRing L]
    (iota : Polynomial K →+* L) {r m : ℕ}
    (F : Fin (m+1) → MvPolynomial (Fin r) K) (B : ℕ) (i : Fin (r+1)) :
    MvPolynomial.map iota (parametricProjectionFamily F B i)=
      ∑ j : Fin (m+1),MvPolynomial.C ((iota Polynomial.X)^(B^(finProdFinEquiv (i,j.succ)).val))*
        MvPolynomial.map (iota.comp Polynomial.C) (F j) := by
  simp [parametricProjectionFamily,map_sum,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_map]
end APSCounting893.Main
end Component_121

section Component_122

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

end APSCounting893.Main
end Component_122

section Component_123
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma imageClosure_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (imageClosure F) = RingHom.ker (MvPolynomial.aeval F).toRingHom := by
  rw [imageClosure,vanishingIdeal_zClosure,image_vanishingIdeal_eq_kernel]
  rfl

end APSCounting893.Main
end Component_123

section Component_124
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma image_closure_output_algebra_dimension {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (F : PolynomialMap k n m) :
    RSCapacity.algDim (imageClosure F)=ringKrullDim (Algebra.adjoin k (Set.range F)) := by
  change ringKrullDim (MvPolynomial (Fin m) k ⧸ vanishingIdeal k (imageClosure F))=_
  rw [imageClosure_vanishingIdeal_eq_kernel]
  rw [←MvPolynomial.aeval_range]
  exact (Ideal.quotientKerEquivRange (MvPolynomial.aeval (R:=k) F)).toRingEquiv.ringKrullDim
end APSCounting893.Main
end Component_124

section Component_125
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
open MvPolynomial
noncomputable def outputAlgebraBaseChangeMap (k E : Type) [Field k] [Field E]
    [Algebra k E] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) k) :
    E ⊗[k] (Algebra.adjoin k (Set.range F)) →ₐ[E] MvPolynomial (Fin n) E :=
  (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k E).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id E E) (Algebra.adjoin k (Set.range F)).val)
lemma outputAlgebraBaseChangeMap_tmul (k E : Type) [Field k] [Field E]
    [Algebra k E] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) k)
    (a : E) (p : Algebra.adjoin k (Set.range F)) :
    outputAlgebraBaseChangeMap k E F (a ⊗ₜ[k] p) =
      a • MvPolynomial.map (algebraMap k E) p.val := by
  simp [outputAlgebraBaseChangeMap,MvPolynomial.algebraTensorAlgEquiv_tmul]
lemma outputAlgebraBaseChangeMap_injective (k E : Type) [Field k] [Field E]
    [Algebra k E] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) k) :
    Function.Injective (outputAlgebraBaseChangeMap k E F) := by
  apply (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k E).injective.comp
  change Function.Injective (TensorProduct.AlgebraTensorModule.lTensor E E
    (Algebra.adjoin k (Set.range F)).val.toLinearMap)
  exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
lemma outputAlgebraBaseChangeMap_range (k E : Type) [Field k] [Field E]
    [Algebra k E] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) k) :
    (outputAlgebraBaseChangeMap k E F).range =
      Algebra.adjoin E (Set.range (fun j => MvPolynomial.map (algebraMap k E) (F j))) := by
  classical
  let A := Algebra.adjoin k (Set.range F)
  let B := Algebra.adjoin E (Set.range (fun j => MvPolynomial.map (algebraMap k E) (F j)))
  have hMap : ∀ p : A, MvPolynomial.map (algebraMap k E) p.val ∈ B := by
    intro p
    obtain ⟨p,hp⟩ := p
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨j,rfl⟩ := hp
      exact Algebra.subset_adjoin ⟨j,rfl⟩
    | algebraMap a =>
      simp only [MvPolynomial.algebraMap_eq,MvPolynomial.map_C]
      exact B.algebraMap_mem _
    | add p q hp hq ihp ihq => simpa only [map_add] using B.add_mem ihp ihq
    | mul p q hp hq ihp ihq => simpa only [map_mul] using B.mul_mem ihp ihq
  apply le_antisymm
  · rintro p ⟨u,rfl⟩
    induction u using TensorProduct.induction_on with
    | zero => simpa using B.zero_mem
    | tmul a p =>
      change outputAlgebraBaseChangeMap k E F (a ⊗ₜ[k] p) ∈ B
      rw [outputAlgebraBaseChangeMap_tmul]
      exact B.smul_mem (hMap p) a
    | add u v hu hv => simpa only [map_add] using B.add_mem hu hv
  · apply Algebra.adjoin_le
    rintro p ⟨j,rfl⟩
    refine ⟨1 ⊗ₜ[k] (⟨F j,Algebra.subset_adjoin ⟨j,rfl⟩⟩ : A),?_⟩
    change outputAlgebraBaseChangeMap k E F (1 ⊗ₜ[k] (⟨F j,Algebra.subset_adjoin ⟨j,rfl⟩⟩ : A)) = _
    simp only [outputAlgebraBaseChangeMap_tmul,one_smul]
lemma output_algebra_field_base_change_dimension
    (k E : Type) [Field k] [Field E] [Algebra k E] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    ringKrullDim (Algebra.adjoin E (Set.range (fun j => MvPolynomial.map (algebraMap k E) (F j)))) =
      ringKrullDim (Algebra.adjoin k (Set.range F)) := by
  let A := Algebra.adjoin k (Set.range F)
  letI : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range F)
  let h := outputAlgebraBaseChangeMap k E F
  let e := AlgEquiv.ofInjective h (outputAlgebraBaseChangeMap_injective k E F)
  have hd := e.toRingEquiv.ringKrullDim
  rw [outputAlgebraBaseChangeMap_range] at hd
  rw [← hd]
  exact finite_type_field_base_change_dimension k E A
end APSCounting893.Main
end Component_125

section Component_126
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma augmentation_output_algebra_dimension (K : Type) [Field K] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) K) :
    ringKrullDim (Algebra.adjoin K (Set.range (fullDimensionAugmentation F)))=
      ((n+1 : ℕ∞) : WithBot ℕ∞) := by
  have h := (full_dimension_aps_augmentation K F).2
  change RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map
    (algebraMap K (AlgebraicClosure K)) (fullDimensionAugmentation F j)))=
      ((n+1 : ℕ∞) : WithBot ℕ∞) at h
  rw [image_closure_output_algebra_dimension] at h
  exact (output_algebra_field_base_change_dimension K (AlgebraicClosure K)
    (fullDimensionAugmentation F)).symm.trans h
lemma augmentation_degree_bound {K : Type} [Field K] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) K) (d : ℕ) (hd : 2≤d)
    (hF : ∀ j,(F j).totalDegree≤d) (j : Fin (m+(n+1))) :
    (fullDimensionAugmentation F j).totalDegree≤d := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [fullDimensionAugmentation,Fin.addCases_left]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hF j)
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [fullDimensionAugmentation,Fin.addCases_right,Fin.cases_zero,totalDegree_X] using (by omega : 1≤d)
    · simp only [fullDimensionAugmentation,Fin.addCases_right,Fin.cases_succ]
      change (MvPolynomial.X 0*MvPolynomial.X j.succ : MvPolynomial (Fin (n+1)) K).totalDegree≤d
      exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_X] using hd)
lemma parametric_augmentation_projection_geometry (K : Type) [Field K] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) K) (d B : ℕ) (hd : 2≤d)
    (hF : ∀ j,(F j).totalDegree≤d) (hB : (n+2)*d^(n+1)<B) :
    let E := FractionRing (Polynomial K)
    let G : Fin (n+2) → MvPolynomial (Fin (n+1)) E := fun i =>
      MvPolynomial.map (algebraMap (Polynomial K) E)
        (parametricProjectionFamily (r:=n+1) (m:=m+n) (fullDimensionAugmentation F) B i)
    RSCapacity.algDim (imageClosure (fun i => MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G i)))=
      ((n+1 : ℕ∞) : WithBot ℕ∞) ∧
    (((0 : Affine (AlgebraicClosure K) m)∈imageClosure (fun j =>
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j))) ↔
      ((0 : Affine (AlgebraicClosure E) (n+2))∈imageClosure (fun j =>
        MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G j)))) := by
  let E := FractionRing (Polynomial K)
  let A := fullDimensionAugmentation F
  have hGood := deterministic_full_source_output_projection (r:=n+1) (m:=m+n) A (augmentation_output_algebra_dimension K F)
    d B (by omega) (augmentation_degree_bound F d hd hF) hB
  have hC : (algebraMap (Polynomial K) E).comp (Polynomial.C : K →+* Polynomial K)=algebraMap K E := by
    ext a
    rfl
  have hProj (i : Fin (n+2)) :
      MvPolynomial.map (algebraMap (Polynomial K) E) (parametricProjectionFamily (r:=n+1) (m:=m+n) A B i)=
        ∑ j : Fin (m+(n+1)),MvPolynomial.C ((algebraMap (Polynomial K) E Polynomial.X)^
          (B^(finProdFinEquiv (i,j.succ)).val))*MvPolynomial.map (algebraMap K E) (A j) := by
    rw [map_parametric_projection_family,hC]
    rfl
  dsimp only at hGood
  dsimp only
  have hImage : imageClosure (fun i : Fin (n+2) =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E))
        (MvPolynomial.map (algebraMap (Polynomial K) E)
          (parametricProjectionFamily (r:=n+1) (m:=m+n) A B i)))=
      imageClosure (fun i : Fin (n+2) => MvPolynomial.map (algebraMap E (AlgebraicClosure E))
        (∑ j : Fin (m+(n+1)),MvPolynomial.C ((algebraMap (Polynomial K) E Polynomial.X)^
          (B^(finProdFinEquiv (i,j.succ)).val))*MvPolynomial.map (algebraMap K E) (A j))) := by
    congr 1
    funext i
    exact congrArg (MvPolynomial.map (algebraMap E (AlgebraicClosure E))) (hProj i)
  constructor
  · apply (congrArg RSCapacity.algDim hImage).trans
    convert hGood.1 using 1
    · rfl
    · simp only [Nat.cast_add,Nat.cast_one]
  · have hAug := (full_dimension_aps_augmentation K F).1
    change ((0 : Affine (AlgebraicClosure K) (m+(n+1)))∈imageClosure (fun j =>
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (A j))) ↔
      ((0 : Affine (AlgebraicClosure K) m)∈imageClosure (fun j =>
        MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j))) at hAug
    exact hAug.symm.trans (hGood.2.trans (Iff.of_eq
      (congrArg (fun S : Set (Affine (AlgebraicClosure E) (n+2)) => (0 : Affine (AlgebraicClosure E) (n+2))∈S) hImage.symm)))
end APSCounting893.Main
end Component_126

section Component_127
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_127

section Component_128
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_128

section Component_129
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_129

section Component_130
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_130

section Component_131
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_131

section Component_132
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_132

section Component_133
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma division_free_exponential_degree (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    ∀ k,(circuitPolynomials P C k).totalDegree≤2^C.gates.length := by
  intro k
  exact (divisionFree_circuitPolynomials_totalDegree_le P C hValid (by
    intro gate hgate
    have h := hNoDiv gate hgate
    cases gate <;> first | trivial | exact h) k).trans
      (outputFormalDegree_le_exponential C k)
end APSCounting893.Main
end Component_133

section Component_134
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawGeometricProjectionBase (C : FullRawCircuit) : ℕ :=
  let n := min C.1 (C.2.1.length+1)
  (n+2)*(2^(C.2.1.length+1)+2)^(n+1)+1
lemma native_raw_geometric_projection_base :
    ComputableTidilyInPolyTime rawGeometricProjectionBase encFullRawCircuit encNat := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hLength := (length_list encFullRawGate).comp hi.snd'.fst'
  have hBound := unary_add.comp (hLength.prod (const (1 : ℕ)))
  have hBoundB := unary_to_binary.comp hBound
  have hMin0 := ite_decide (binary_le' hi.fst' hBoundB) hi.fst' hBoundB
  have hMin : ComputableTidilyInPolyTime (fun C : FullRawCircuit => min C.1 (C.2.1.length+1))
      encFullRawCircuit encNat := by
    apply hMin0.of_enc_eq
    intro C
    split_ifs with h
    · exact congrArg encNat (min_eq_left h)
    · exact congrArg encNat (min_eq_right (Nat.le_of_not_ge h))
  have hn := binary_to_unary_bounded hMin hBound (fun _ => Nat.min_le_right _ _)
  have hd := binary_add' (binary_pow' (const 2) hBound) (const 2)
  have hPower := binary_pow' hd (unary_add.comp (hn.prod (const (1 : ℕ))))
  exact binary_add' (binary_mul' (binary_add' hMin (const 2)) hPower) (const 1)
def geometricProjectionBaseWord (x : Word) : ℕ :=
  rawGeometricProjectionBase (((decodeAllRawCircuit x).getD ((0,([],[])),[])).1)
lemma native_geometric_projection_base_word :
    ComputableTidilyInPolyTime geometricProjectionBaseWord encBits encNat := by
  have hC := (optionGetDWithInput native_decode_all_raw_circuit
    (const (((0,([],[])),[]) : FullRawCircuit×Word))).fst'
  exact native_raw_geometric_projection_base.comp hC
lemma geometric_projection_base_word_code {n : ℕ} (C : ArithmeticCircuit n)
    (hCompact : n≤C.gates.length+1) :
    geometricProjectionBaseWord C.encode=(n+2)*(2^(C.gates.length+1)+2)^(n+1)+1 := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  simp only [geometricProjectionBaseWord,hDecode,Option.getD_some,rawGeometricProjectionBase,
    ArithmeticCircuit.fullRaw,List.length_map,min_eq_left hCompact]
end APSCounting893.Main
end Component_134

section Component_135
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma polynomial_aps_image_closure_model (P : CoefficientPresentation) {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) P.Field) :
    PolynomialAPS P F ↔
      (0 : Affine (AlgebraicClosure P.Field) m) ∈ imageClosure
        (fun i => MvPolynomial.map (algebraMap P.Field (AlgebraicClosure P.Field)) (F i)) := by
  have he : evaluate (fun i => MvPolynomial.map
      (algebraMap P.Field (AlgebraicClosure P.Field)) (F i))=
      (fun x i => MvPolynomial.eval₂ (algebraMap P.Field (AlgebraicClosure P.Field)) x (F i)) := by
    funext x i
    exact MvPolynomial.eval_map _ _ _
  unfold PolynomialAPS imageClosure
  rw [he]
end APSCounting893.Main
end Component_135

section Component_136
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma parametric_projection_circuit_split (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) (B : ℕ)
    (hCount : (parametricProjectionCircuit C B).outputs.length=n+2) (i : Fin (n+2)) :
    finitePolynomialCoefficientEquiv P.Field (n+1)
      (circuitPolynomials P (parametricProjectionCircuit C B) (Fin.cast hCount.symm i))=
        parametricProjectionFamily (r:=n+1) (m:=C.outputs.length+n)
          (fullDimensionAugmentation (circuitPolynomials P C)) B i := by
  obtain ⟨_,_,hCount',hPolys⟩ := parametric_projection_circuit_correctness P C hValid hNoDiv B
  have hFlat := flatten_parametric_projection_family (r:=n+1) (m:=C.outputs.length+n)
    (fullDimensionAugmentation (circuitPolynomials P C)) B i
  exact (congrArg (finitePolynomialCoefficientEquiv P.Field (n+1)) (hPolys i)).trans
    ((congrArg (finitePolynomialCoefficientEquiv P.Field (n+1)) hFlat.symm).trans
      (finite_polynomial_coefficient_equiv_flatten _))
lemma parametric_projection_circuit_geometry (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hCompact : n≤C.gates.length+1) :
    let B := geometricProjectionBaseWord C.encode
    let T := parametricProjectionCircuit C B
    ∃ hCount : T.outputs.length=n+2,
      let E := FractionRing (Polynomial P.Field)
      let F : Fin (n+2) → MvPolynomial (Fin (n+1)) E := fun j =>
        MvPolynomial.map (algebraMap (Polynomial P.Field) E)
          (finitePolynomialCoefficientEquiv P.Field (n+1) (circuitPolynomials P T (Fin.cast hCount.symm j)))
      RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (F j)))=
        ((n+1 : ℕ∞) : WithBot ℕ∞) ∧
      (PolynomialAPS P (circuitPolynomials P C) ↔
        (0 : Affine (AlgebraicClosure E) (n+2))∈imageClosure (fun j =>
          MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (F j))) := by
  let B := geometricProjectionBaseWord C.encode
  obtain ⟨_,_,hCount,_⟩ := parametric_projection_circuit_correctness P C hValid hNoDiv B
  refine ⟨hCount,?_⟩
  dsimp only
  have hSplit := fun i => parametric_projection_circuit_split P C hValid hNoDiv B hCount i
  dsimp only [B] at hSplit
  simp only [hSplit]
  have hDegrees := division_free_exponential_degree P C hValid hNoDiv
  have hGeom := parametric_augmentation_projection_geometry P.Field (circuitPolynomials P C)
    (2^(C.gates.length+1)+2) B (Nat.le_add_left _ _)
    (fun j => (hDegrees j).trans (by
      have h := Nat.pow_le_pow_right (n:=2) (by omega) (by omega : C.gates.length≤C.gates.length+1)
      omega)) (by
      dsimp only [B]
      rw [geometric_projection_base_word_code C hCompact]
      omega)
  refine ⟨hGeom.1,?_⟩
  exact (polynomial_aps_image_closure_model P (circuitPolynomials P C)).trans hGeom.2
end APSCounting893.Main
end Component_136

section Component_137
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def finiteCircuitInputData (x : Word) : ℕ × (List ℕ × Word) :=
  let characteristic := (decodeNat (x.drop 2)).getD (0,[])
  (characteristic.1,(decoderList decodeNat characteristic.2).getD ([],[]))
lemma native_finite_circuit_input_data :
    ComputableTidilyInPolyTime finiteCircuitInputData encBits
      (encPair encNat (encPair (encList encNat) encBits)) := by
  have hDrop := bitsDropWithInput (id' (encIn:=encBits)) (const (2 : ℕ))
  have hChar := optionGetDWithInput (native_decodeNat.comp hDrop) (const (0,[]))
  have hList := native_decoderList encNat decodeNat native_decodeNat
  exact hChar.fst'.prod (optionGetDWithInput (hList.comp hChar.snd') (const ([],[])))
lemma finite_circuit_input_data_typed
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    {n : ℕ} (C : ArithmeticCircuit n) :
    finiteCircuitInputData ([false]++(CoefficientPresentation.finite p hp f hf).encode++C.encode)=
      (p,((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val),C.encode)) := by
  simp only [finiteCircuitInputData,CoefficientPresentation.encode,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero,List.append_assoc]
  rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
  rfl
def finiteNaturalRationalData (a : ℕ) : RawRational := ((false,a),1)
lemma native_finite_natural_rational_data :
    ComputableTidilyInPolyTime finiteNaturalRationalData encNat encFullRawRational :=
  ((const false).prod (id' (encIn:=encNat))).prod (const 1)
lemma native_finite_natural_rational_list :
    ComputableTidilyInPolyTime (fun cs : List ℕ => cs.map finiteNaturalRationalData)
      (encList encNat) (encList encFullRawRational) := by
  have hTerm : ComputableTidilyInPolyTime
      (fun z : ℕ × ℕ => finiteNaturalRationalData z.2)
      (encPair encNat encNat) encFullRawRational :=
    native_finite_natural_rational_data.comp (snd encNat encNat)
  exact mapWith hTerm (const (0 : ℕ)) (id' (encIn:=encList encNat))
lemma finite_polynomial_coordinate_encoding (p : ℕ) (f : Polynomial (ZMod p)) :
    (finitePolynomialCoordinateList f).map rationalEncodingData=
      ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)).map finiteNaturalRationalData := by
  simp only [finitePolynomialCoordinateList,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [rationalEncodingData,finiteNaturalRationalData]
lemma prime_coefficient_presentation_encoding (p : ℕ) (hp : p.Prime) :
    (primeCoefficientPresentation p hp).encode=
      [true]++encodeNat p++encodeList encodeNat [0,1] := by
  letI : Fact p.Prime := ⟨hp⟩
  simp [primeCoefficientPresentation,CoefficientPresentation.encode,Polynomial.natDegree_X,
    List.range_succ,Polynomial.coeff_X,ZMod.val_one,ne_of_gt hp.one_lt]
end APSCounting893.Main
end Component_137

section Component_138
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_geometric_prime_circuit_reduction :
    ∃ query : Word → Word,ComputableTidilyInPolyTime query encBits encBits ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (n : ℕ) (C : ArithmeticCircuit n),n≤C.gates.length+1 →
        query ([false]++(CoefficientPresentation.finite p hp f hf).encode++C.encode)=
          [false]++(CoefficientPresentation.finite p hp f hf).encode++
            (parametricProjectionCircuit C (geometricProjectionBaseWord C.encode)).encode := by
  obtain ⟨project,hProject,hProjectCode⟩ := native_parametric_projection_circuit_queries
  let query : Word → Word := fun x =>
    let data := finiteCircuitInputData x
    [false,true]++encodeNat data.1++encodeList encodeNat data.2.1++
      project (data.2.2,geometricProjectionBaseWord data.2.2)
  have hC := native_finite_circuit_input_data.snd'.snd'
  have hProjected := hProject.comp (hC.prod (native_geometric_projection_base_word.comp hC))
  have hField := bitsAppend (bitsAppend (const [false,true])
    (native_encodeNat.comp native_finite_circuit_input_data.fst'))
    ((native_encodeList encNat encodeNat native_encodeNat).comp native_finite_circuit_input_data.snd'.fst')
  have hQuery : ComputableTidilyInPolyTime query encBits encBits := bitsAppend hField hProjected
  refine ⟨query,hQuery,?_⟩
  intro p hp f hf n C hCompact
  dsimp only [query]
  rw [finite_circuit_input_data_typed,hProjectCode n C hCompact]
  simp only [CoefficientPresentation.encode,List.cons_append,List.nil_append,List.append_assoc]
end APSCounting893.Main
end Component_138

section Component_139
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma uniform_compact_prime_field_aps_in_ch_proof :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp : p.Prime) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit (primeCoefficientPresentation p hp) C →
        (∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) →
        (L ([false]++(primeCoefficientPresentation p hp).encode++C.encode) ↔
          PolynomialAPS (primeCoefficientPresentation p hp)
            (circuitPolynomials (primeCoefficientPresentation p hp) C)) := by
  obtain ⟨A,⟨level,hA⟩,hTest⟩ := uniform_parametric_prime_circuit_aps_in_ch
  obtain ⟨query,hQuery,hQueryCode⟩ := native_geometric_prime_circuit_reduction
  refine ⟨fun x => A (query x),⟨level+1,hA.native_preimage query hQuery.computableInPolyTime⟩,?_⟩
  intro p hp n C hCompact hValid hNoDiv
  let P := primeCoefficientPresentation p hp
  let B := geometricProjectionBaseWord C.encode
  let T := parametricProjectionCircuit C B
  have hNoDiv' : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True := by
    intro g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact hNoDiv (.div a b) hg
  obtain ⟨hT,hTN,hCount,hPolys⟩ := parametric_projection_circuit_correctness P C hValid hNoDiv' B
  obtain ⟨hCount',hDim,hGeom⟩ := parametric_projection_circuit_geometry P C hValid hNoDiv' hCompact
  have hOracle := hTest p hp (n+1) T hCount hT (by
    intro g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact hTN (.div a b) hg) (by omega) hDim
  letI : Fact p.Prime := ⟨hp⟩
  have hQueryTyped := hQueryCode p hp (Polynomial.X : Polynomial (ZMod p)) Polynomial.irreducible_X n C hCompact
  change query ([false]++P.encode++C.encode)=[false]++P.encode++T.encode at hQueryTyped
  change A (query ([false]++P.encode++C.encode)) ↔ PolynomialAPS P (circuitPolynomials P C)
  rw [hQueryTyped]
  exact hOracle.trans hGeom.symm
end APSCounting893.Main
end Component_139

open APSCounting893.Main
theorem solution :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp : p.Prime) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit (primeCoefficientPresentation p hp) C →
        (∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) →
        (L ([false]++(primeCoefficientPresentation p hp).encode++C.encode) ↔
          PolynomialAPS (primeCoefficientPresentation p hp)
            (circuitPolynomials (primeCoefficientPresentation p hp) C)) := by
  exact uniform_compact_prime_field_aps_in_ch_proof

