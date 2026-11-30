-- Prove2me | solution 1 for SmaleNinth.real_lp_witness_fragment
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T11:52:17.142419+00:00
-- url     : https://prove2.me/submissions/acaee221-36c9-4870-87f3-6b210b2da4f4

import Definitions.hex_f0.hex_a9.Def_OAILP_Recovery_FinalDual
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable

private def ZeroAddressTail (s : State ℝ) : Prop :=
  ∃ b : ℕ, ∀ j, b < j → s.index j = 0

private theorem addressUpdate {s : State ℝ} (h : ZeroAddressTail s) (dst value : ℕ) :
    ZeroAddressTail (s.putIndex dst value) := by
  obtain ⟨b, hz⟩ := h
  refine ⟨max b dst, fun j hj => ?_⟩
  have hb : b < j := (le_max_left b dst).trans_lt hj
  have hdst : j ≠ dst := ne_of_gt ((le_max_right b dst).trans_lt hj)
  simpa [State.putIndex, Function.update_of_ne hdst] using hz j hb

private theorem stepAddressTail {p : Program} {s t : State ℝ} (h : ZeroAddressTail s)
    (stepEq : step p s = some t) : ZeroAddressTail t := by
  unfold step at stepEq
  cases out : s.output <;> rw [out] at stepEq
  · cases inst : p[s.pc]? <;> rw [inst] at stepEq
    · contradiction
    rename_i i
    cases i <;> simp only [execInstr] at stepEq
    all_goals first
      | split at stepEq <;> first | contradiction | (injection stepEq with eq; subst t; exact h)
      | injection stepEq with eq; subst t
    all_goals first | exact h | exact addressUpdate h _ _
  · split at stepEq <;> contradiction

private theorem execAddressTail {p : Program} {safe : State ℝ → Prop} {s t : State ℝ} {k : ℕ}
    (run : Execution p safe s k t) (initial : ZeroAddressTail s) : ZeroAddressTail t := by
  induction run with
  | done _ _ => exact initial
  | next _ stepEq _ remaining => exact remaining (stepAddressTail initial stepEq)

theorem solution : ¬ (
    ∃ (f : Fragment) (C E : ℕ),
      ∀ (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ), 0 < m → 0 < d →
        ∃ z, f.Run (fun _ : ℝ => True)
          (start [m, d] (lpInput A b)).memory
          (polyBound C E (m + d)) z ∧
          (((Odd.cond (.addrLT 159 156)).test z = true ∧
              ∃ x : Fin d → ℝ, Feasible A b x ∧
                (∀ i : Fin d, z.data i.val = x i) ∧ z.index 16 = 0 ∧ z.index 17 = 0) ∨
           ∃ (native caller : Memory ℝ) (atW : ℕ) (w : Fin (m + 1) → ℝ),
              z = Odd.memory native caller ∧ (Odd.cond (.addrLT 159 156)).test z = false ∧
              caller.index 28 = m ∧ caller.index 212 = atW ∧ m ≤ atW ∧
              (∀ j : Fin (m + 1), caller.data (atW + j.val) = w j) ∧
              Certificate A b (Fin.tail w) ∧ b ⬝ᵥ Fin.tail w = -1)) := by
  rintro ⟨f, C, E, recover⟩
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : Fin 1 → ℝ := fun _ => -1
  let input := start [1, 1] (lpInput A b)
  obtain ⟨z, run, result⟩ := recover 1 1 A b (by decide) (by decide)
  rcases result with ⟨_, x, feasible, _⟩ | ⟨native, caller, _, _, packed, _⟩
  · have bad : (0 : ℝ) ≤ -1 := by
      simpa [Feasible, A, b] using feasible (0 : Fin 1)
    norm_num at bad
  · obtain ⟨k, _, execution⟩ := run (f.emit 0) 0 (CodeAt.whole _)
    have hinitial : ZeroAddressTail (input.memory.atPC 0) := by
      refine ⟨1, fun j hj => ?_⟩
      change (([1, 1] : List ℕ)[j]?).getD 0 = 0
      rw [List.getElem?_eq_none (by change 2 ≤ j; omega)]
      rfl
    obtain ⟨bound, vanished⟩ := execAddressTail execution hinitial
    have tooFar : bound < Odd.slot (bound + 1) := by unfold Odd.slot; omega
    have impossible : z.index (Odd.slot (bound + 1)) = 0 := vanished _ tooFar
    rw [packed, Odd.index_slot] at impossible
    unfold Odd.slot at impossible
    omega
