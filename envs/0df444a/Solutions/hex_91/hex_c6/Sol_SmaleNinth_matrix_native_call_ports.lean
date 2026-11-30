-- Prove2me | solution 1 for SmaleNinth.matrix_native_call_ports
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:43:27.435061+00:00
-- url     : https://prove2.me/submissions/1b0ee888-76ab-445f-b7a1-ce3092ab9715

import Definitions.hex_fb.hex_8a.Def_OAILP_RAM_CallableRawTapes
import Definitions.hex_6a.hex_c1.Def_OAILP_RAM_CallableScopedAccess
import Definitions.hex_ce.hex_4d.Def_OAILP_RAM_CallableOddLeaf
import Definitions.hex_e2.hex_16.Def_OAILP_RAM_TermBounds
import Definitions.hex_56.hex_20.Def_OAILP_RAM_RAMFrame
import Definitions.hex_d0.hex_b7.Def_OAILP_BitRAM_IndexScript
import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding
import Definitions.hex_ac.hex_b1.Def_OAILP_Geometry_UniformTable
import Theorems.hex_2c.hex_a9.Thm_OAI_Optimization_LinearProgramming_Recovery_PairBuilder_dense_encoded
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open Matrix Polynomial OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery
open OAI.Optimization.LinearProgramming.BitRAM.IndexScript

private def loadDimensions : List Instr := [.addrCopy 0 200, .addrCopy 1 201]
private def matrixWords : Tape.AddressTerm 2 := .reg 0 * .reg 1

private def writePorts : List Instr :=
  [.addrCopy 55 202, .addrCopy 56 2, .addrConst 57 512, .addrConst 58 2,
    .incr 60 2, .incr 60 60, .addrCopy 512 200, .addrCopy 513 201, .addrConst 153 0]

private theorem sameSafety {K : Type} (P : K → Prop) : Tape.Good P = Memory.AllData P := by
  funext state
  exact propext ⟨fun h i => h i, fun h i => h i⟩

theorem solution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (g : Fragment) (clock : Polynomial ℕ), g.FixedAccess ∧
      ∀ (h n src : ℕ) (A : Matrix (Fin h) (Fin n) K) (native caller : Memory K),
      caller.index 200 = h → caller.index 201 = n → caller.index 202 = src →
      uniformRect h n src caller = A →
      ∃ out, g.Run (fun _ : K => True) (Odd.memory native caller) (clock.eval (h+n))
          (Odd.memory native out) ∧
        RawTapes out src 512 (h*n+2) (encodedGramInput A) [h,n] ∧ out.index 153 = 0 := by
  let block := Block.seq (.straight loadDimensions) (.seq (matrixWords.code 2) (.straight writePorts))
  let clock : Polynomial ℕ := 4*(matrixWords.boundCost+11)
  refine ⟨Odd.leaf block, clock, ?_, ?_⟩
  · unfold block Odd.leaf
    infer_instance
  intro h n src A native caller dimH dimN address table
  let P := fun _ : K => True
  let u : Memory K := ⟨caller.data, BitRAM.IndexScript.run loadDimensions caller.index⟩
  have prep : Block.Eval (Memory.AllData P) (.straight loadDimensions) caller 2 u := by
    have e := correct loadDimensions (by simp [loadDimensions, allowed]) caller (P := P) (fun _ => True.intro)
    rwa [sameSafety] at e
  let env : Fin 2 → ℕ := ![h,n]
  have read (i : Fin 2) : u.index i = env i := by
    fin_cases i <;> simp [u, env, loadDimensions, BitRAM.IndexScript.run, BitRAM.IndexScript.update, dimH, dimN]
  have bounded (i : Fin 2) : env i ≤ h+n := by fin_cases i <;> simp [env] <;> omega
  obtain ⟨k, v, multiply, time, data, _, result⟩ := matrixWords.correct env 2 u (by decide) read prep.safe_end
  have high (j : ℕ) (hj : 200 ≤ j) : v.index j = caller.index j := by
    refine (multiply.index_frame (R := 200) (by decide) hj).trans ?_
    simp [u, loadDimensions, BitRAM.IndexScript.run, BitRAM.IndexScript.update,
      (show j ≠ 0 by omega), (show j ≠ 1 by omega)]
  have wordCount : v.index 2 = h*n := result
  let out : Memory K := ⟨v.data, BitRAM.IndexScript.run writePorts v.index⟩
  have put : Block.Eval (Memory.AllData P) (.straight writePorts) v 9 out := by
    have e := correct writePorts (by simp [writePorts, allowed]) v (P := P) (fun _ => True.intro)
    rwa [sameSafety] at e
  have resultPorts : out.index 55 = src ∧ out.index 56 = h*n ∧ out.index 57 = 512 ∧ out.index 58 = 2 ∧
      out.index 60 = h*n+2 ∧ out.index 512 = h ∧ out.index 513 = n ∧ out.index 153 = 0 := by
    simp [out, writePorts, BitRAM.IndexScript.run, BitRAM.IndexScript.update, wordCount,
      high 200 (by decide), high 201 (by decide), high 202 (by decide), dimH, dimN, address, Nat.add_assoc]
  obtain ⟨base, len, dims, count, cap, nh, nn, zero⟩ := resultPorts
  have fullData : out.data = caller.data := data
  have matrix : uniformRect h n src out = A := by
    have eq : uniformRect h n src out = uniformRect h n src caller := by
      ext i j
      exact congrFun fullData (src+i.val*n+j.val)
    exact eq.trans table
  have length : (encodedGramInput A).length = h*n := by simp [encodedGramInput]
  have raw : RawTapes out src 512 (h*n+2) (encodedGramInput A) [h,n] := by
    refine ⟨base, len.trans length.symm, dims, count, cap, PairBuilder.dense_encoded out A matrix, ?_⟩
    intro j hj
    have small : j < 2 := by simpa using hj
    interval_cases j <;> assumption
  have timeBound := time.trans (matrixWords.cost_le env (h+n) bounded)
  have fit : 4*(2+(k+9)) ≤ clock.eval (h+n) := by
    simp only [clock, eval_mul, eval_add, eval_ofNat]
    omega
  exact ⟨out, (Odd.leaf_run P native (fun _ => True.intro) (prep.seq (multiply.seq put))).mono fit, raw, zero⟩
