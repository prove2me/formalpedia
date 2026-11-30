-- Prove2me | solution 1 for SmaleNinth.witness_tableau_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:20:15.554302+00:00
-- url     : https://prove2.me/submissions/2543a7f7-5268-4007-af08-a871cc2cbd46

-- The finite-window argument is adapted from OpenAI's CallableWindow.lean and
-- WitnessSolveCall.lean at 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
import Definitions.hex_9f.hex_5d.Def_OAILP_Recovery_WitnessSolveCode
import Definitions.hex_56.hex_2e.Def_OAILP_RAM_CallableWindow
import Definitions.hex_6e.hex_3e.Def_OAILP_RAM_CallableOddCalls
import Definitions.hex_d4.hex_b1.Def_OAILP_RAM_CallableReentrant
import Theorems.hex_a6.hex_4f.Thm_OAI_Optimization_LinearProgramming_Elimination_uniformSolveProgram_safe
import Theorems.hex_fd.hex_e6.Thm_OAI_Optimization_LinearProgramming_Elimination_solveTime_bound
import Theorems.hex_22.hex_fb.Thm_OAI_Optimization_LinearProgramming_RAM_instr_footprint
import Theorems.hex_e7.hex_fa.Thm_OAI_Optimization_LinearProgramming_Recovery_WitnessExport_program_run_values
import Lean.Elab.Tactic.Omega

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry
open OAI.Optimization.LinearProgramming.Recovery.WitnessSolve

private theorem stepFootprint {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {s t : State K} {B : ℕ} (hp : addressBudget p ≤ B)
    (hs : Footprint B s) (ht : step p s = some t) : Footprint (B+1) t := by
  cases he : s.output with
  | some tag => simp [step, he] at ht
  | none =>
    cases hi : p[s.pc]? with
    | none => simp [step, he, hi] at ht
    | some i =>
      have mem : i.addressBudget ∈ p.map Instr.addressBudget :=
        List.mem_map.mpr ⟨i, List.mem_of_getElem? hi, rfl⟩
      exact instr_footprint hs ((List.le_sum_of_mem mem).trans hp) (by simpa [step, he, hi] using ht)

private theorem resultFootprint {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : Program} {dims : List ℕ} {xs : List K} {k limit : ℕ} {tr : Fin (k+1) → State K}
    (h : Trace p (start dims xs) k tr) (hk : k ≤ limit) :
    Footprint (nativeWindow p dims xs + limit) ((tr (Fin.last k)).memory.atPC 0) := by
  let w := nativeWindow p dims xs
  have hp : addressBudget p ≤ w := le_max_left ..
  have hx : xs.length ≤ w := (le_max_left ..).trans (le_max_right ..)
  have hd : dims.length ≤ w := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hm : dims.sum ≤ w := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have initial : Footprint w (start dims xs) :=
    Footprint.initial dims xs hx hd (fun _ ha => (List.le_sum_of_mem ha).trans hm)
  have bounds (i : Fin (k+1)) : Footprint (w+i.val) (tr i) := by
    induction i using Fin.induction with
    | zero => simpa [h.1] using initial
    | succ j ih => exact stepFootprint (hp.trans (Nat.le_add_right _ _)) ih (h.2 j)
  have last := bounds (Fin.last k)
  have le : w+k ≤ w+limit := Nat.add_le_add_left hk w
  exact ⟨fun i => (last.address i).trans le, fun i hi => last.data_zero i (le.trans_lt hi),
    fun i hi => last.index_zero i (le.trans_lt hi)⟩

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (native caller : Memory K) (src dimPtr cap oldCap dst : ℕ)
    (raw : RawTapes caller src dimPtr cap (encodedGramInput (Elimination.augmentedRows A b)) [d+1,m])
    (foot : Footprint oldCap (native.atPC 0)) (fit : oldCap < cap)
    (cells : (d+1)*m ≤ cap) (dims : 2 ≤ cap)
    (destination : caller.index 210 = dst) (length : caller.index 211 = d) (separate : 5 ≤ dst)
    (w : Fin d → K) (success : Elimination.solve A b = some w) :
    ∃ out next, program.Run (fun _ : K => True) (Odd.memory native caller) (time d m cap)
        (Odd.memory out next) ∧ (∀ j : Fin d, next.data (dst+j.val) = w j) ∧
      (∀ i, 200 ≤ i → next.index i = caller.index i) ∧
      (∀ i, 5 ≤ i → (i < dst ∨ dst+d ≤ i) → next.data i = caller.data i) ∧
      Footprint (nativeWindow Elimination.uniformSolveProgram [d+1,m]
        (encodedGramInput (Elimination.augmentedRows A b)) + solverTime d m) (out.atPC 0) := by
  let xs := encodedGramInput (Elimination.augmentedRows A b)
  let P := fun _ : K => True
  have values : Elimination.SolveValues P (Elimination.augmentedRows A b) :=
    ⟨trivial, trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
      trivial, fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  obtain ⟨k, hk, tr, trace, halt, _, answer, safe⟩ :=
    Elimination.uniformSolveProgram_safe A b P values (fun _ => True.intro)
  let out := (tr (Fin.last k)).memory
  have performed := Odd.invoke_packed 1 (.index 1) P caller [d+1,m] xs tr
    (show 0<1 by decide) (fun _ => True.intro) trace safe halt (fun _ => True.intro)
  have xsLength : xs.length = (d+1)*m := by simp [xs, encodedGramInput]
  have staged := Fragment.stage_of_run (native.atPC 0) caller src dimPtr oldCap cap xs [d+1,m]
    raw (fun _ => True.intro) (fun _ => True.intro) True.intro foot fit
    (xsLength.symm ▸ cells) (by simpa using dims) performed
  have work : k ≤ solverTime d m := hk.trans (Elimination.solveTime_bound d m)
  have called : call.Run P (Odd.memory native caller) (callTime d m cap)
      (Odd.memory out (caller.putIndex 1 0)) := staged.mono (by unfold callTime; omega)
  have pointer : (caller.putIndex 1 0).index 210 = dst :=
    (Memory.putIndex_ne caller (by decide : 210 ≠ 1) 0).trans destination
  have count : (caller.putIndex 1 0).index 211 = d :=
    (Memory.putIndex_ne caller (by decide : 211 ≠ 1) 0).trans length
  have answer' : Elimination.readSolutionFromHeader d out = some w := answer.trans success
  have coordinates (j : Fin d) : out.data (out.index 63+j.succ.val) = w j := by
    unfold Elimination.readSolutionFromHeader at answer'
    split at answer'
    · exact congrFun (Option.some.inj answer') j
    · cases answer'
  obtain ⟨next, exported, _, output, indices, scalars⟩ := Recovery.WitnessExport.program_run_values
    P out (caller.putIndex 1 0) (fun _ => True.intro) (fun _ => True.intro) d dst w
    pointer count separate coordinates
  refine ⟨out, next, called.seq exported, output, ?_, scalars, resultFootprint trace work⟩
  intro i hi
  exact (indices i hi).trans (Memory.putIndex_ne caller (by omega : i ≠ 1) 0)
