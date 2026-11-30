-- Prove2me | solution 1 for SmaleNinth.dual_output_over_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T10:24:47.936154+00:00
-- url     : https://prove2.me/submissions/179f954f-3ec0-432a-b674-1632fffb8073

-- Adapted from OpenAI's FinalDual.lean (Apache-2.0), commit 3344da59991ed94f9ba711217b29c1d760badfa6.
-- The same program and clock apply to any ordered field and safety predicate.
import Definitions.hex_f0.hex_a9.Def_OAILP_Recovery_FinalDual
import Theorems.hex_2d.hex_95.Thm_OAI_Optimization_LinearProgramming_Recovery_Publish_fromOdd_spec

namespace OAI.Optimization.LinearProgramming.Recovery.DualOutput

open RAM RAM.Callable

private theorem runOverField {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} (native caller : Memory K) (w : Fin (m + 1) → K) (atW : ℕ) (P : K → Prop)
    (rows : caller.index 28 = m) (src : caller.index 212 = atW) (high : m ≤ atW) (hm : 0 < m)
    (actual : ∀ j : Fin (m + 1), caller.data (atW + j.val) = w j)
    (hs : native.AllData P) (hc : caller.AllData P) :
    ∃ z, program.Run P (Odd.memory native caller) (8 + Publish.oddTime m) z ∧
      (∀ i : Fin m, z.data i.val = (Fin.tail w) i) ∧ z.index 16 = 1 ∧ z.index 17 = 0 := by
  let prepared := (caller.putIndex 210 (atW + 1)).putIndex 211 m
  have init : Block.Eval (Memory.AllData P) (Block.straight ops) caller 2 prepared := by
    have exec := BitRAM.IndexScript.correct ops (by simp [ops, BitRAM.IndexScript.allowed]) caller
      (P := P) hc
    unfold Tape.Good at exec
    unfold Memory.AllData
    simpa [ops, prepared, BitRAM.IndexScript.run, BitRAM.IndexScript.update, Memory.putIndex,
      src, rows] using exec
  have tail : ∀ i : Fin m, prepared.data (atW + 1 + i.val) = Fin.tail w i := by
    intro i
    have offset : atW + 1 + i.val = atW + i.succ.val := by
      change atW + 1 + i.val = atW + (i.val + 1)
      omega
    rw [offset]
    exact actual i.succ
  obtain ⟨z, finish, copied, tag, clear⟩ :=
    Publish.fromOdd_spec 1 m (atW + 1) native prepared (Fin.tail w) P hs init.safe_end hm
      (by unfold Odd.slot; omega) (by simp [prepared, Memory.putIndex])
      (by simp [prepared, Memory.putIndex]) tail
  exact ⟨z, (Odd.leaf_run _ native hs init).seq (Fragment.Run.ofBlock finish), copied, tag, clear⟩

end OAI.Optimization.LinearProgramming.Recovery.DualOutput

theorem solution : type_of% @OAI.Optimization.LinearProgramming.Recovery.DualOutput.runOverField :=
  @OAI.Optimization.LinearProgramming.Recovery.DualOutput.runOverField
