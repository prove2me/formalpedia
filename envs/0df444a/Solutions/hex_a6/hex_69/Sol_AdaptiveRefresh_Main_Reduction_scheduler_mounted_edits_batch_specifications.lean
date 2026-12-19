-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_mounted_edits_batch_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:28:59.297004+00:00
-- url     : https://prove2.me/submissions/bcb087ca-9f94-4f07-9f60-b90a13d1cdc6

import Theorems.hex_ef.hex_98.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_commit_specifications_part
import Theorems.hex_d9.hex_6f.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_activation_specifications_part
import Theorems.hex_96.hex_ca.Thm_AdaptiveRefresh_Main_Reduction_scheduler_mounted_edit_specifications_part

open AdaptiveRefresh.Main.Reduction

theorem solution :
    scheduler_child_commit_proposition ∧
    scheduler_sampler_activation_proposition ∧
    scheduler_mounted_edit_proposition :=
  ⟨scheduler_child_commit_specifications_part,
    scheduler_sampler_activation_specifications_part,
    scheduler_mounted_edit_specifications_part⟩

#print axioms solution
