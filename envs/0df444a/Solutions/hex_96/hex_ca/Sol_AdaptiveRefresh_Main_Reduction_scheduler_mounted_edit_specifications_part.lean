-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_mounted_edit_specifications_part
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:28:54.843796+00:00
-- url     : https://prove2.me/submissions/25c8af22-469b-476d-91e8-563502c57d95

import Definitions.hex_a7.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsBatch
import Theorems.hex_21.hex_43.Thm_AdaptiveRefresh_Main_Reduction_scheduler_mounted_replay_prefix_specifications
import Theorems.hex_6e.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_mounted_replay_finish_specifications

open AdaptiveRefresh.Main.Reduction

theorem solution : scheduler_mounted_edit_proposition :=
  ⟨scheduler_mounted_replay_prefix_specifications.1,
   scheduler_mounted_replay_prefix_specifications.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.2.2.2.1,
   scheduler_mounted_replay_prefix_specifications.2.2.2.2.2.2.2.2.2.2.2,
   scheduler_mounted_replay_finish_specifications.1,
   scheduler_mounted_replay_finish_specifications.2.1,
   scheduler_mounted_replay_finish_specifications.2.2.1,
   scheduler_mounted_replay_finish_specifications.2.2.2⟩

#print axioms solution
