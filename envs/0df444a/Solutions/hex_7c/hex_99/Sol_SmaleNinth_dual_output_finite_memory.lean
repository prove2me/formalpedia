-- Prove2me | solution 1 for SmaleNinth.dual_output_finite_memory
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T12:01:49.548217+00:00
-- url     : https://prove2.me/submissions/81beb4d5-1b23-4b1d-85ba-d301fe50dc73

import Definitions.hex_6a.hex_29.Def_OAILP_RAM_CallableBase
import Theorems.hex_6e.hex_96.Thm_OAI_Optimization_LinearProgramming_Recovery_Publish_block_spec

open OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable

theorem solution {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}
    (z : Memory K) (y : Fin m → K) (src : ℕ) (P : K → Prop) (safe : z.AllData P)
    (hm : 0 < m) (space : m ≤ src) (ptr : z.index 14 = src) (len : z.index 15 = m)
    (stored : ∀ i : Fin m, z.data (src + 2 * i.val) = y i) :
    ∃ t, (Fragment.ofBlock (.seq (.op (.addrConst 16 1))
        (.seq Recovery.Publish.block (.op (.addrConst 17 0))))).Run P z (8 * (m - 1) + 10) t ∧
      (∀ i : Fin m, t.data i.val = y i) ∧ t.index 16 = 1 ∧ t.index 17 = 0 := by
  let header := z.putIndex 16 1
  have setTag : Block.Eval (Memory.AllData P) (.op (.addrConst 16 1)) z 1 header :=
    Block.Eval.op_addrConst z 16 1 safe safe
  have headerPtr : header.index 14 = src := by simp [header, Memory.putIndex, ptr]
  have headerLen : header.index 15 = m := by simp [header, Memory.putIndex, len]
  obtain ⟨out, copy, data, tag⟩ := Recovery.Publish.block_spec m src header y P
    setTag.safe_end hm space headerPtr headerLen stored
  let final := out.putIndex 17 0
  have clear : Block.Eval (Memory.AllData P) (.op (.addrConst 17 0)) out 1 final :=
    Block.Eval.op_addrConst out 17 0 copy.safe_end copy.safe_end
  have clock : 1 + (8 * (m - 1) + 8 + 1) = 8 * (m - 1) + 10 := by omega
  refine ⟨final, ?_, data, ?_, rfl⟩
  · rw [← clock]
    exact Fragment.Run.ofBlock (setTag.seq (copy.seq clear))
  · change (out.putIndex 17 0).index 16 = 1
    simpa [Memory.putIndex, header] using tag
