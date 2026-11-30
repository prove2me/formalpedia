-- Prove2me | solution 1 for SmaleNinth.real_lp_decision_of_marked_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:02:32.27425+00:00
-- url     : https://prove2.me/submissions/1bd167ab-6c13-4709-ba9a-a158bee25e35

import Definitions.hex_3b.hex_1f.Def_OAILP_Recovery_InitialPair
import Definitions.hex_51.hex_b0.Def_OAILP_RAM_CallablePublicDecision
import Definitions.hex_d4.hex_b1.Def_OAILP_RAM_CallableReentrant
import Definitions.hex_6e.hex_3e.Def_OAILP_RAM_CallableOddCalls
import Definitions.hex_d2.hex_09.Def_OAILP_RAM_RAMPolynomial
import Theorems.hex_0a.hex_2b.Thm_OAI_Optimization_LinearProgramming_Recovery_InitialPair_program_spec
import Theorems.hex_7b.hex_4f.Thm_OAI_Optimization_LinearProgramming_Recovery_InitialPair_stepBound_le
import Theorems.hex_91.hex_c6.Thm_SmaleNinth_matrix_native_call_ports
import Theorems.hex_2a.hex_39.Thm_SmaleNinth_dual_marked_kernel_iff_infeasible
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.OfFn

open Matrix Polynomial OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery
open scoped Matrix

theorem solution (p : RAM.Program) (c e : ℕ)
    (checks : ∀ (h n : ℕ) (hn : 0 < n) (M : Matrix (Fin h) (Fin n) ℝ),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ, k ≤ RAM.polyBound c e (h+n) ∧
        RAM.Trace p (RAM.start [h,n] (encodedGramInput M)) k t ∧
        ∃ bit : Bool, (t (Fin.last k)).output = some bit.toNat ∧
          (bit = true ↔ ∃ z : Fin n → ℝ, M *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z ⟨0,hn⟩)) :
    ∃ (q : RAM.Program) (C E : ℕ), ∀ (m d : ℕ), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ,
        RAM.Trace q (RAM.start [m,d] (lpInput A b)) k t ∧ k ≤ RAM.polyBound C E (m+d) ∧
        ∃ tag : ℕ, (t (Fin.last k)).output = some tag ∧ (tag = 0 ↔ ∃ x, Feasible A b x) := by
  obtain ⟨ports, portsClock, portAccess, loadPorts⟩ := SmaleNinth.matrix_native_call_ports (K := ℝ)
  letI : ports.FixedAccess := portAccess
  let setup := Odd.leaf InitialPair.program
  let call := Fragment.stage (.invoke p 2 (Odd.sink (.index 154)))
  let worker := setup.seq (ports.seq call)
  haveI : worker.FixedAccess := by unfold worker setup call Fragment.stage Odd.leaf; infer_instance
  let guard := Odd.cond (.addrLT 153 154)
  let capClock : Polynomial ℕ := (X+1)^2+2
  let hostClock : Polynomial ℕ := Polynomial.C c*(X+3)^e
  let clock : Polynomial ℕ := 4*InitialPair.stepPolynomial + portsClock.comp (X+2) +
    (19*capClock+225+(2*hostClock+2))
  let workC := clock.eval 1
  let workE := clock.natDegree
  let publicClock := Boot.publicLPDecisionTime worker guard workC workE
  refine ⟨Boot.publicLPDecision worker guard 1 0 workC workE, publicClock.eval 1, publicClock.natDegree, ?_⟩
  intro m d hm hd A b
  let P := fun _ : ℝ => True
  let blank := (start [] ([] : List ℝ)).memory
  let M := (slackColumns A b)ᵀ
  let xs := encodedGramInput M
  let cap := (d+1)*(m+1)+2
  obtain ⟨caller, k, bound, prepared, ready⟩ := InitialPair.program_spec A b P
    True.intro True.intro (fun _ _ => True.intro) (fun _ => True.intro)
  obtain ⟨mid, portsRun, raw, flagZero⟩ := loadPorts (d+1) (m+1) (caller.index 202) M blank caller
    ready.header.height ready.header.dimension rfl (by rw [ready.header.input]; exact ready.transpose)
  obtain ⟨l, tr, lBound, trace, bit, halt, meaning⟩ := checks (d+1) (m+1) (Nat.zero_lt_succ _) M
  let callee := (tr (Fin.last l)).memory
  let out := Odd.memory callee (mid.putIndex 154 bit.toNat)
  have tagRange : bit.toNat < 2 := by cases bit <;> decide
  have called := Odd.invoke_packed 2 (.index 154) P mid [d+1,m+1] xs tr
    tagRange (fun _ => True.intro) trace (fun _ _ => True.intro) halt (fun _ => True.intro)
  have emptyFoot : Footprint 0 (blank.atPC 0) := ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have dataRoom : xs.length ≤ cap := by
    simp only [xs, cap, encodedGramInput, List.length_ofFn]
    omega
  have dimRoom : [d+1,m+1].length ≤ cap := by change 2 ≤ (d+1)*(m+1)+2; omega
  have staged := Fragment.stage_of_run (blank.atPC 0) mid (caller.index 202) 512 0 cap xs [d+1,m+1]
    raw (fun _ => True.intro) (fun _ => True.intro) True.intro emptyFoot (by dsimp [cap]; omega)
    dataRoom dimRoom called
  have begin := Odd.leaf_run P blank (fun _ => True.intro) prepared
  have programRun := begin.seq (portsRun.seq staged)
  have beginBound : k ≤ InitialPair.stepPolynomial.eval (m+d) := bound.trans (InitialPair.stepBound_le m d)
  have capBound : cap ≤ capClock.eval (m+d) := by
    simp only [cap, capClock, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
    rw [pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2
  have queryBound : l ≤ hostClock.eval (m+d) := by
    simpa [hostClock, polyBound, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using lBound
  have runtime : 4*k + (portsClock.eval (d+1+(m+1)) + (19*cap+225+(2*l+2))) ≤ clock.eval (m+d) := by
    simp only [clock, eval_add, eval_mul, eval_comp, eval_X, eval_ofNat]
    rw [show m+d+2 = d+1+(m+1) by omega]
    omega
  have scopeTime := runtime.trans (polynomial_eval_le_polyBound clock (m+d))
  have ideal : worker.Run P (Odd.memory blank (start [m,d] (lpInput A b)).memory)
      (polyBound workC workE (m+d)) out := programRun.mono scopeTime
  have sense : guard.test out = bit := by
    rw [show guard = Odd.cond (.addrLT 153 154) from rfl]
    change (Odd.cond (.addrLT 153 154)).test (Odd.memory callee (mid.putIndex 154 bit.toNat)) = bit
    rw [Odd.cond_test]
    cases bit <;> simp [Cond.test, Memory.putIndex, flagZero]
  have length : (lpInput A b).length = Boot.lpLength.value (Boot.dimensions m d) := by
    change (lpInput A b).length = m*d+m
    unfold lpInput
    rw [List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn]
    have rowLengths : List.length ∘ (fun i : Fin m => List.ofFn (A i)) = fun _ => d := by
      funext i
      exact List.length_ofFn
    rw [rowLengths, List.ofFn_const, List.sum_replicate_nat]
  obtain ⟨steps, time, tt, complete, result, _, _⟩ := Boot.publicDecision_correct Boot.lpLength
    worker guard 1 0 workC workE m d (lpInput A b) P out length (fun _ => True.intro) True.intro ideal
  have correct : bit = true ↔ ¬ ∃ x, Feasible A b x :=
    meaning.trans (SmaleNinth.dual_marked_kernel_iff_infeasible A b)
  refine ⟨steps, tt, complete, time.trans (polynomial_eval_le_polyBound publicClock (m+d)), bit.toNat, ?_, ?_⟩
  · rw [sense] at result
    cases bit <;> exact result
  · by_cases feasible : ∃ x, Feasible A b x
    · have no : bit = false := Bool.eq_false_iff.mpr (fun yes => (correct.mp yes) feasible)
      simp [no, feasible]
    · have yes := correct.mpr feasible
      simp [yes, feasible]

