-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_edit_image_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T13:15:37.175034+00:00
-- url     : https://prove2.me/submissions/f4d03577-3feb-45d4-94c9-685fb53026cc

import Definitions.hex_c1.hex_d8.Def_DynApproxIdx_Main_NativeRunEditImageSchedule

open DynApproxIdx.Main DynApproxIdx.Main.NativeRunEditImageSchedule
open DynApproxIdx.Main.NativeRunEditDirectory
open DynApproxIdx.Main.NativeRunEditDirectoryOrigin
open DynApproxIdx.Main.NativeEditDirectoryStepOrigin
open DynApproxIdx.Main.NativeExecuteEditLayer

 theorem solution : NativeRunEditImageSchedule.Spec := by
  intro w K finish I stable preserve layers edit j x y s time slack hI sched
  let finishI : NativeRunEditDirectory.Acceptance w := fun e d => finish e d ∧ ∃ x y, I e K.H x y d
  change NativeRunEditDirectoryOrigin.Schedule K finishI layers edit j x y s time slack
  induction sched with
  | @done edit x y s r guard runEnd =>
    apply NativeRunEditDirectoryOrigin.Schedule.done guard
    intro d hstable
    exact ⟨runEnd d hstable,x,y,stable edit K.H x y s hI d hstable⟩
  | @more t layers edit j x y s time slack N base p W cache pass layersEq tableEq aligned xEq tEq ready next ih =>
    apply NativeRunEditDirectoryOrigin.Schedule.more pass layersEq tableEq aligned xEq tEq ready
    intro d hEffect
    exact ih d hEffect (preserve N base p W cache edit j x y s pass layersEq tableEq aligned ready hI d hEffect)
