-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_origin_image_schedule_of_plans
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T20:08:26.042565+00:00
-- url     : https://prove2.me/submissions/31477a63-0d50-4492-b461-1022f4e7f78c

import Definitions.hex_0f.hex_7a.Def_DynApproxIdx_Main_NativeEditOriginImageScheduleOfPlans
import Theorems.hex_05.hex_ae.Thm_DynApproxIdx_Main_native_edit_origin_schedule_of_plans
import Theorems.hex_ab.hex_34.Thm_DynApproxIdx_Main_native_run_edit_image_schedule

open DynApproxIdx.Main.NativeEditOriginImageScheduleOfPlans
open DynApproxIdx.Main.NativeEditOriginScheduleOfPlans
open DynApproxIdx.Main.NativeRunEditImageSchedule
open DynApproxIdx.Main.NativeEditScheduleOfPlans

theorem solution : DynApproxIdx.Main.NativeEditOriginImageScheduleOfPlans.Spec := by
  intro w K finish I stable preserve Pending steps ps edit j x y s hPending hImage
  have schedule := DynApproxIdx.Main.native_edit_origin_schedule_of_plans
    w K finish Pending steps ps edit j x y s hPending
  exact DynApproxIdx.Main.native_run_edit_image_schedule w K finish I stable preserve
    (layersOf ps) edit j x y s (timeOf ps) (slackOf ps) hImage schedule
