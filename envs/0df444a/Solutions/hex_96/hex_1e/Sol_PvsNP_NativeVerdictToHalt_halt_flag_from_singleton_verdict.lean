-- Prove2me | solution 1 for PvsNP.NativeVerdictToHalt.halt_flag_from_singleton_verdict
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T06:38:15.73739+00:00
-- url     : https://prove2.me/submissions/60fce133-7fef-4258-8ea9-3b8e50774a4a

import Definitions.hex_13.hex_b0.Def_PvsNP_NativeVerdictToHalt

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.NativeVerdictToHalt

namespace PvsNP.NativeVerdictToHalt

open Turing.MultiTapeTM.Universal

private def run (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × List ℕ :=
  (stepOut d x)^[t] (init d, [])

private theorem run_succ (d : Desc) (x : List ℕ) (t : ℕ) :
    run d x (t+1) = stepOut d x (run d x t) := by
  unfold run
  exact Function.iterate_succ_apply' _ _ _

private theorem mem_run_output_at (d : Desc) (x : List ℕ) (T v : ℕ) :
    v ∈ (run d x T).2 ↔ ∃ t < T, (step d x (run d x t).1).2 = some v := by
  induction T with
  | zero => simp [run]
  | succ T previous =>
    rw [run_succ, stepOut, List.mem_append, previous]
    have last : v ∈ (step d x (run d x T).1).2.toList ↔
        (step d x (run d x T).1).2 = some v := by
      cases output : (step d x (run d x T).1).2 <;> simp [eq_comm]
    rw [last]
    constructor
    · rintro (⟨t, inside, emits⟩ | lastTick)
      · exact ⟨t, by omega, emits⟩
      · exact ⟨T, by omega, lastTick⟩
    · rintro ⟨t, before, tick⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp before with earlier | same
      · exact Or.inl ⟨t, earlier, tick⟩
      · exact Or.inr (same ▸ tick)

private theorem gateRow_key (row : Key × Act) : (gateRow row).1 = row.1 := by
  cases output : row.2.output <;> simp [gateRow, output]

private theorem find_gateRow (table : List (Key × Act)) (key : Key) :
    (table.map gateRow).find? (·.1 = key) = (table.find? (·.1 = key)).map gateRow := by
  rw [List.find?_map]
  simp only [Function.comp_apply, gateRow_key]

private theorem gate_step (d : Desc) (x : List ℕ) (c : SCfg) :
    step (gate d) x c =
      match (step d x c).2 with
      | none => step d x c
      | some value => (if value = 0 then {c with state := none} else c, none) := by
  cases cfgState : c.state with
  | none =>
    simp [step, cfgState]
  | some q =>
    simp only [step, cfgState, gate, find_gateRow]
    cases row : d.table.find? (·.1 = c.key x q) with
    | none => rfl
    | some entry =>
      have key : entry.1 = c.key x q := by
        have matched := List.find?_some (p := fun e : Key × Act => decide (e.1 = c.key x q)) row
        simpa using matched
      have source : entry.1.state = q := by rw [key]; rfl
      have noWork : applyTapes c.workTapes [] = c.workTapes := by
        cases c.workTapes <;> rfl
      simp only [Option.map_some]
      cases output : entry.2.output with
      | none => simp [gateRow, output]
      | some value =>
        simp only [gateRow, output, Act.apply, moveInput, source, noWork]
        by_cases zero : value = 0
        · simp [zero]
        · cases c
          simp_all

private theorem gate_silent (d : Desc) (x : List ℕ) (c : SCfg) :
    (step (gate d) x c).2 = none := by
  rw [gate_step]
  cases seen : (step d x c).2 <;> simp [seen]

private theorem output_prefix (d : Desc) (x : List ℕ) {a b : ℕ} (before : a ≤ b) :
    (run d x a).2 <+: (run d x b).2 := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact List.prefix_rfl
  | succ b previous =>
    by_cases same : a = b+1
    · subst a
      exact List.prefix_rfl
    · rw [run_succ]
      exact (previous (by omega)).trans (List.prefix_append _ _)

private theorem gate_prefix_equal (d : Desc) (x : List ℕ) (t : ℕ)
    (quiet : (run d x t).2 = []) : (run (gate d) x t).1 = (run d x t).1 := by
  induction t with
  | zero => rfl
  | succ t previous =>
    rw [run_succ] at quiet
    change (run d x t).2 ++ (step d x (run d x t).1).2.toList = [] at quiet
    obtain ⟨prefixEmpty, noOutput⟩ := List.append_eq_nil_iff.mp quiet
    have silent : (step d x (run d x t).1).2 = none := by
      cases seen : (step d x (run d x t).1).2 <;> simp_all
    rw [run_succ, run_succ]
    change (step (gate d) x (run (gate d) x t).1).1 = (step d x (run d x t).1).1
    rw [previous prefixEmpty, gate_step, silent]

private theorem remains_fixed (d : Desc) (x : List ℕ) (t : ℕ)
    (fixed : (step d x (run d x t).1).1 = (run d x t).1) (extra : ℕ) :
    (run d x (t+extra)).1 = (run d x t).1 := by
  induction extra with
  | zero => rfl
  | succ extra previous =>
    rw [Nat.add_succ, run_succ]
    change (step d x (run d x (t+extra)).1).1 = (run d x t).1
    rw [previous, fixed]

private theorem all_silent (d : Desc) (x : List ℕ) (n : ℕ) :
    (run (gate d) x n).2 = [] := by
  induction n with
  | zero => rfl
  | succ n previous =>
    rw [run_succ]
    change (run (gate d) x n).2 ++ (step (gate d) x (run (gate d) x n).1).2.toList = []
    rw [previous, gate_silent]
    rfl

theorem halt_persists (d : Desc) (x : List ℕ) {time horizon : ℕ} (within : time ≤ horizon)
    (halted : (simulate d x time).2 = true) : (simulate d x horizon).2 = true := by
  change (run d x time).1.state.isNone = true at halted
  have stopped : (run d x time).1.state = none := by
    cases status : (run d x time).1.state <;> simp_all
  have fixed : (step d x (run d x time).1).1 = (run d x time).1 := by
    simp [step, stopped]
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le within
  change (run d x (time+extra)).1.state.isNone = true
  rw [remains_fixed d x time fixed extra, halted]

/-- A singleton Boolean verdict by time T becomes a halt-status verdict
at every horizon after T, with no extra ticks and an empty output stream. -/
theorem gate_simulate_of_singleton (d : Desc) (x : List ℕ) (T horizon : ℕ) (answer : Bool)
    (byClock : (simulate d x T).1 = [answer.toNat]) (enough : T ≤ horizon) :
    simulate (gate d) x horizon = ([], !answer) := by
  change (run d x T).2 = [answer.toNat] at byClock
  have emitted : answer.toNat ∈ (run d x T).2 := by simp [byClock]
  obtain ⟨t, before, emits⟩ := (mem_run_output_at d x T answer.toNat).mp emitted
  have initialQuiet : (run d x t).2 = [] := by
    have included := output_prefix d x (Nat.succ_le_iff.mpr before)
    have short := included.length_le
    rw [run_succ] at short
    change ((run d x t).2 ++ (step d x (run d x t).1).2.toList).length ≤ (run d x T).2.length at short
    simp only [emits, Option.toList_some, List.length_append, List.length_singleton, byClock] at short
    exact List.length_eq_zero_iff.mp (by omega)
  let c := (run d x t).1
  have active : c.state.isNone = false := by
    cases status : c.state with
    | none => change (step d x c).2 = some answer.toNat at emits; simp [step,status] at emits
    | some q => simp
  have gated : (run (gate d) x (t+1)).1 = if answer then c else {c with state := none} := by
    rw [run_succ]
    change (step (gate d) x (run (gate d) x t).1).1 = _
    rw [gate_prefix_equal d x t initialQuiet, gate_step, emits]
    cases answer <;> simp [c]
  have fixed : (step (gate d) x (run (gate d) x (t+1)).1).1 = (run (gate d) x (t+1)).1 := by
    rw [gated]
    cases answer
    · simp [step]
    · change (step (gate d) x c).1 = c
      rw [gate_step, emits]
      rfl
  have canWait : t+1 ≤ horizon := (Nat.succ_le_iff.mpr before).trans enough
  obtain ⟨extra, splitClock⟩ := Nat.exists_eq_add_of_le canWait
  have projected : (run (gate d) x horizon).1 = (run (gate d) x (t+1)).1 := by
    rw [splitClock]
    exact remains_fixed (gate d) x (t+1) fixed extra
  change ((run (gate d) x horizon).2, (run (gate d) x horizon).1.state.isNone) = ([], !answer)
  rw [all_silent, projected, gated]
  cases answer <;> simp [active]

end PvsNP.NativeVerdictToHalt

theorem solution (d : Desc) (x : List ℕ) (T horizon : ℕ) (answer : Bool)
    (byClock : (simulate d x T).1 = [answer.toNat]) (enough : T ≤ horizon) :
    simulate (gate d) x horizon = ([], !answer) :=
  PvsNP.NativeVerdictToHalt.gate_simulate_of_singleton d x T horizon answer byClock enough

#print axioms solution
