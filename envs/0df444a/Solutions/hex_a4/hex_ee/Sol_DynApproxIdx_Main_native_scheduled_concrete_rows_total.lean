-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_concrete_rows_total
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:08:58.951261+00:00
-- url     : https://prove2.me/submissions/f7de6678-6b97-4206-8a66-7650d19e17cc

import Definitions.hex_64.hex_1e.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsTotal
import Theorems.hex_a6.hex_94.Thm_DynApproxIdx_Main_native_scheduled_concrete_rows_size

open DynApproxIdx.Main
open NativeScheduledConcreteRowsTotal NativeScheduledConcreteRowsSize NativeConcretePlanPatchRows
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend

theorem solution : NativeScheduledConcreteRowsTotal.Spec := by
  intro bits H rawOld rawNew ops trees initial p so sn wo wn root Lmid Lnew s d hop htree haligned hemitted holdBound hnewBound
  let f := fun j => (NativeConcretePlanPatchRows.oldRows (p j)).length +
    (NativeConcretePlanPatchRows.newRows (p j)).length
  have hpoint : ∀ j ∈ Finset.range H, f j ≤ rawOld + rawNew + 4*H := by
    intro j hj
    have jlt : j < H := Finset.mem_range.mp hj
    have hsize := native_scheduled_concrete_rows_size ops trees initial j H rawOld rawNew (p j)
      (so j) (sn j) (wo j) (wn j) (root j) (Lmid j) (Lnew j) (s j) (d j)
      jlt (hop j jlt) (htree j jlt) (haligned j jlt) (hemitted j jlt)
      (holdBound j jlt) (hnewBound j jlt)
    dsimp [f]
    omega
  calc
    (∑ j ∈ Finset.range H, f j) ≤ ∑ j ∈ Finset.range H, (rawOld + rawNew + 4*H) :=
      Finset.sum_le_sum fun j hj => hpoint j hj
    _ = H * (rawOld + rawNew + 4*H) := by simp
