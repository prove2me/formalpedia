-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_installed_update_phase
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T17:08:10.82913+00:00
-- url     : https://prove2.me/submissions/06c513f4-a295-4c1c-b259-932ee744ce1c

import Definitions.hex_9d.hex_c4.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledBoundaries
import Theorems.hex_29.hex_87.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_update_specifications
import Theorems.hex_8b.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_update_publication_specifications
import Theorems.hex_42.hex_27.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_delivery_specifications
import Theorems.hex_e0.hex_62.Thm_AdaptiveRefresh_Main_Reduction_scheduler_runtime_sampler_specifications
import Theorems.hex_21.hex_6b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_later_frame_specifications
import Theorems.hex_a6.hex_69.Thm_AdaptiveRefresh_Main_Reduction_scheduler_mounted_edits_batch_specifications
import Theorems.hex_1c.hex_e1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_runtime_carry_specifications
import Theorems.hex_30.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_boundaries_specifications
import Theorems.hex_7a.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_installed_runs_specifications
import Theorems.hex_8a.hex_75.Thm_AdaptiveRefresh_Main_Reduction_scheduler_checkpoint_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
import Theorems.hex_84.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_placement
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
import Theorems.hex_88.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_linked_program_specifications
import Theorems.hex_dc.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_coordinator_layout_specifications
import Theorems.hex_ec.hex_c6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_calibration_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_f3.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_public_update_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_a5.hex_ce.Thm_AdaptiveRefresh_Main_Reduction_scheduler_parameter_specifications
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications
import Theorems.hex_6c.hex_ac.Thm_AdaptiveRefresh_Main_Reduction_scheduler_indexed_reconciliation_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private graphIDs from Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

namespace AdaptiveRefresh.Main.Reduction



set_option linter.defProp false in
private abbrev bernsteinNativeRootUpdate := @scheduler_root_update_specifications.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinRootCallback_control := @scheduler_root_update_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.advance_root_visit := @scheduler_root_update_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.advance_root := @scheduler_root_update_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_finish_update := @scheduler_update_publication_specifications.2

set_option linter.defProp false in
private abbrev schedulerPublish_deliverRoot := @scheduler_root_delivery_specifications.1

set_option linter.defProp false in
private abbrev schedulerPublish_resumeRoot := @scheduler_root_delivery_specifications.2

set_option linter.defProp false in
private abbrev bernstein59_after_publication_carry := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernstein59_enter_update_pass := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_execute_later_frame := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_update_gate_quiet := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayReach.output_horizon := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayExit.publication_quiet_at := @scheduler_later_frame_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_birth_on_fresh_tape := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_erase_delivered := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_observe_birth := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_prepare_installed_birth := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.after_erase := @scheduler_runtime_sampler_specifications.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_mounted_edit_specifications := @scheduler_mounted_edits_batch_specifications.2.2

set_option linter.defProp false in
private abbrev bernsteinResumeDispatch_control := @scheduler_mounted_edit_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_live_unmarked := @scheduler_mounted_edit_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_runtime_helper_specifications := @scheduler_runtime_carry_specifications.1

set_option linter.defProp false in
private abbrev scheduler_runtime_first_pass_specifications := @scheduler_runtime_carry_specifications.2

set_option linter.defProp false in
private abbrev installedRootBuffer_data := @scheduler_runtime_helper_specifications.1

set_option linter.defProp false in
private abbrev installedSampler_context := @scheduler_runtime_helper_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev samplerInput_of_birth := @scheduler_runtime_helper_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev samplerInput_retained_at_birth := @scheduler_runtime_helper_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev samplerMemory_administrative := @scheduler_runtime_helper_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerBirthHeader_calibration := @scheduler_runtime_helper_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev sourceYield_history := @scheduler_runtime_helper_specifications.2.2.1

set_option linter.defProp false in
private abbrev sourceYield_pc_le := @scheduler_runtime_helper_specifications.2.1

set_option linter.defProp false in
private abbrev sourceYield_snapshot_work_le := @scheduler_runtime_helper_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.advance_child := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.advance_erase := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.advance_admin := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev Bernstein59ParkedAt.arena_registers := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_later_pass_exit := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_publish_first := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernstein59_run_first_pass := @scheduler_runtime_first_pass_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_initial_replay_entry_specifications := @scheduler_dense_boundaries_specifications.1

set_option linter.defProp false in
private abbrev scheduler_boot_parked_specifications := @scheduler_dense_boundaries_specifications.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_cursor_birth := @scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerResumeDispatch_window_slot := @scheduler_initial_replay_entry_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein59_boot_to_first_pass := @scheduler_boot_parked_specifications.2

set_option linter.defProp false in
private abbrev scheduler_installed_control_specifications := @scheduler_installed_runs_specifications.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_register_cover := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinReplay_birthHeader_quiet := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_eraseHeader_quiet := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRouted_registers_supported := @scheduler_installed_control_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_source_checkpoint_specifications := @scheduler_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev scheduler_resource_bound_specifications := @scheduler_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev scheduler_slot_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_lifetime_accounting_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_geometry_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_reach_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_sampler_archive_specifications := @scheduler_checkpoint_specifications.2.1

set_option linter.defProp false in
private abbrev scheduler_delivery_certificate_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_ledger_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_resume_delivery_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_publish_checkpoint_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_visit_observation_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_public_checkpoint_specifications := @scheduler_checkpoint_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_replay_invariant_specifications := @scheduler_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_quiet_control_specifications := @scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.no_draw := @scheduler_quiet_control_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.create_valid := @scheduler_replay_invariant_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev samplerLifetime_visibleCheckpoint := @scheduler_sampler_lifetime_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinReplayReach.advance := @scheduler_replay_reach_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRootInputEnd_congr := @scheduler_source_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev BernsteinRootBuffers.input_registers_agree := @scheduler_source_checkpoint_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.accept_update := @scheduler_source_checkpoint_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLifetimeAccounts.transport := @scheduler_lifetime_accounting_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLifetimeCost.at_birth := @scheduler_lifetime_accounting_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerGeometry.empty := @scheduler_sampler_geometry_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerGeometry.erase_inputs := @scheduler_sampler_geometry_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerRootGate_memory := @scheduler_sampler_geometry_specifications.1

set_option linter.defProp false in
private abbrev BernsteinSamplerInput.transport_memory := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.retained_input_registers := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinMonitor_reached := @scheduler_slot_observation_specifications.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.forget_authority := @scheduler_sampler_archive_specifications.1

set_option linter.defProp false in
private abbrev BernsteinLedgerObservation.boot_at := @scheduler_ledger_observation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.administrative := @scheduler_ledger_observation_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.of_raw := @scheduler_ledger_observation_specifications.1

set_option linter.defProp false in
private abbrev bernsteinParkedTape := @scheduler_delivery_certificate_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinParked_ordinal := @scheduler_delivery_certificate_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinScheduler_rate_domination := @scheduler_resource_bound_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinScheduler_startup_rate := @scheduler_resource_bound_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinResourceBounds_init := @scheduler_resource_bound_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.of_block_window := @scheduler_resume_delivery_specifications.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.root_reply := @scheduler_resume_delivery_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.advance_publication := @scheduler_publish_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.prefix_bounds := @scheduler_public_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev BernsteinPublicCheckpoint.account_index := @scheduler_public_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicCheckpoint.update_budget_of_source := @scheduler_public_checkpoint_specifications.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinPublicObservations.advance_sampler := @scheduler_visit_observation_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerChildVisit.monitorScope := @scheduler_visit_observation_specifications.2.1

set_option linter.defProp false in
private abbrev SchedulerChildVisit.monitorScope_with_delivery := @scheduler_visit_observation_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerPrivateVisit.context_of_layout := @scheduler_visit_observation_specifications.2.2.2.2.2

set_option linter.defProp false in
private abbrev scheduler_replay_edit_specifications := @scheduler_replay_frame_batch_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_prepareBirth := @scheduler_replay_edit_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerBirthLaunch_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerCallback_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerErase_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerPublish_size := @scheduler_coordinator_layout_specifications.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinReplayCalibrated.advance := @scheduler_calibration_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerPadded_calibration := @scheduler_calibration_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerReplay_calibration_instruction := @scheduler_calibration_specifications.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerBootCode_length := @scheduler_start_layout_specifications.2.2.1

set_option linter.defProp false in
private abbrev schedulerRouted_of_no_draw := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinRouted_preserves_other_slot := @scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev frameRecordCount_ge_length := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev lastRemovalRank_eq_zero := @scheduler_frame_normalization_specifications.2.2.1

set_option linter.defProp false in
private abbrev wasRemoved_iff := @scheduler_frame_normalization_specifications.1

set_option linter.defProp false in
private abbrev grouped_edits_origin := @scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev schedulerConductance_spec := @scheduler_parameter_specifications.2.1

set_option linter.defProp false in
private abbrev schedulerReturnTargets_complete := @scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev onlineRun_registers_supported := @scheduler_child_context_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerParkCode_length := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_le_withStrength := @scheduler_child_context_specifications.2.2.1

set_option linter.defProp false in
private abbrev switchRegisters_strength_mem := @scheduler_child_context_specifications.2.1

set_option linter.defProp false in
private abbrev initialSamplerEdits_fold := @scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev successful_child_prefix := @scheduler_child_checkpoint_specifications.1

set_option linter.defProp false in
private abbrev schedulerReconcileCode_length := @scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev bernsteinGuardedBlock_transfer := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_history_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernstein_no_draw_prefix := @scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev deliver_empty_message := @scheduler_yield_guard_specifications.1

set_option linter.defProp false in
private abbrev pausedYield_visible_frame := @scheduler_yield_guard_specifications.2.2.1

set_option linter.defProp false in
private abbrev resumeYield_no_charge := @scheduler_yield_guard_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev installedBoundary_capacity_lt_two_pow_bits := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev creation_count_le_edit_records := @scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev retired_edges_le_recreated_and_deleted := @scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev parent_update_loses_at_most_one_id := @scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_first_frame_charge := @scheduler_cost_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev installedBoundary_pieceEditRecords_sum_of_decode := @piece_batch_specifications.2.2.2.2.2.2.2.2.2

set_option linter.defProp false in
private abbrev installedBoundary_checkpoints_of_grouped_edits := @piece_batch_specifications.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.nodes_length := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLedgerContents.count_le := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_initial_blocks := @scheduler_initial_report_placement

set_option linter.defProp false in
private abbrev PieceBatch.installedBoundary_checkpoint_live_sublist := @piece_batch_specifications.2.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_coordinator_blocks := @scheduler_initialized_layout_specifications.1

set_option linter.defProp false in
private abbrev bernsteinInitializedScheduler_child_views := @scheduler_initialized_layout_specifications.2

set_option linter.defProp false in
private abbrev scheduledUnweightedProgram_passes_split := @scheduler_linked_program_specifications.1

set_option linter.defProp false in
private abbrev params_capacityBits_le_real_log := @scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem two_mul_bits_le_scaled_logCapacity (m : ℕ) :
    2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * logCapacity m := by
  let x := Real.log (max 2 m : ℕ)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega))
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hBits := params_capacityBits_le_real_log m
  change 2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * (1 + x)
  apply (mul_le_mul_of_nonneg_left hBits (by norm_num : (0 : ℝ) ≤ 2)).trans
  change 2 * (1 + x / Real.log 2) ≤ (2 + 2 / Real.log 2) * (1 + x)
  have h₁ : 0 ≤ 2 / Real.log (2 : ℝ) := by positivity
  have h₂ : 0 ≤ 2 * x := by positivity
  calc
    _ ≤ 2 * (1 + x / Real.log 2) + (2 / Real.log 2 + 2 * x) :=
      le_add_of_nonneg_right (add_nonneg h₁ h₂)
    _ = _ := by ring

private theorem scheduler_logCapacity_nonneg (m : ℕ) : 0 ≤ logCapacity m := by
  have hBase : 1 ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  exact add_nonneg (by norm_num) (Real.log_nonneg hBase)

theorem scheduler_ledger_arena (m e : ℕ) (hm : 2 ≤ m) :
    let d := 2*e+2
    let p := m^e
    let ledgerSlots := p+2
    let stride := 2^((d+1)*capacityBits m)
    ledgerSlots ≤ m^d-1 ∧ p ≤ stride ∧ 3*(ledgerSlots*p+1) < 8*stride ∧
      (∀ ctx < ledgerSlots, 8*stride+9*ctx+9 ≤ 18*stride) ∧ m^(d+1) ≤ stride := by
  let d := 2*e+2
  let p := m^e
  let stride := 2^((d+1)*capacityBits m)
  have positive : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have mSquare : 4 ≤ m^2 := Nat.pow_le_pow_left hm 2
  have growing : 4*p^2 ≤ m^d := by
    have shape : m^d = p^2*m^2 := by
      dsimp [d,p]
      rw [pow_add,mul_comm 2 e,pow_mul]
    rw [shape,mul_comm 4]
    exact Nat.mul_le_mul_left _ mSquare
  have extra : m^d ≤ m^(d+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have memory : m^(d+1) ≤ stride := by
    rw [show stride = (2^capacityBits m)^(d+1) by
      change 2^((d+1)*capacityBits m) = _
      rw [← pow_mul,Nat.mul_comm (capacityBits m) (d+1)]]
    exact Nat.pow_le_pow_left (installedBoundary_capacity_lt_two_pow_bits m).le _
  have gap : 4*p^2 ≤ stride := growing.trans (extra.trans memory)
  have sq : p ≤ p^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left p positive
  have pRoom : p+2 ≤ m^d-1 := by omega
  have slotWidth : p+2 ≤ stride := pRoom.trans ((Nat.sub_le _ _).trans (extra.trans memory))
  have footprint : (p+2)*p+1 ≤ 4*p^2 := by
    have scaled : (p+2)*p ≤ (3*p)*p := Nat.mul_le_mul_right _ (by omega)
    rw [show (3*p)*p = 3*p^2 by ring] at scaled
    omega
  change p+2 ≤ m^d-1 ∧ p ≤ stride ∧ 3*((p+2)*p+1) < 8*stride ∧ _
  refine ⟨pRoom,by omega,by omega,?_,memory⟩
  intro ctx hctx
  change ctx < p+2 at hctx
  change 8*stride+9*ctx+9 ≤ 18*stride
  omega

theorem bernstein_initial_scratch_room (m e rows : ℕ)
    (dense : 2 ≤ m) (report : rows ≤ m^e) :
    (m^e+2)+rows+3 ≤ 2^((2*e+3)*capacityBits m) := by
  obtain ⟨slots,_,_,_,stride⟩ := scheduler_ledger_arena m e dense
  have plus : m^e+3 ≤ m^(2*e+2) := by
    change m^e+2 ≤ m^(2*e+2)-1 at slots
    omega
  have twice : 2*(m^e+3) ≤ m^(2*e+2+1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_left 2 plus).trans (by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ dense)
  change m^(2*e+2+1) ≤ 2^((2*e+3)*capacityBits m) at stride
  exact (show m^e+2+rows+3 ≤ 2*(m^e+3) by omega).trans (twice.trans stride)

theorem bernsteinArena_source_prefix (C K h n m T total : ℕ)
    (dense : n < m) (capacity : 2 ≤ m) (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h)
    (source : (total : ℝ) ≤ (C : ℝ)*K*((n : ℝ)+m+1)*logCapacity m^9+
      (C : ℝ)*K^3*((T : ℝ)+1)*logCapacity m^19) :
    total ≤ m^(C*K^3+3*h+24) := by
  have mPos : 0 < m := by omega
  have logPos : 0 ≤ logCapacity m := by
    unfold logCapacity
    exact add_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega)))
  have logBound : logCapacity m ≤ m := by
    unfold logCapacity
    rw [max_eq_right capacity]
    have h := Real.log_le_sub_one_of_pos (by exact_mod_cast mPos : 0 < (m : ℝ))
    linarith
  have two : 2*m ≤ m^2 := by
    simpa [pow_two,Nat.mul_comm] using Nat.mul_le_mul_left m capacity
  have triple : n+m+2 ≤ m^3 := by
    have h := Nat.mul_le_mul_left (m^2) capacity
    rw [pow_succ]
    have lower : m ≤ m^2 := by nlinarith
    nlinarith
  have duration : T+1 ≤ m^(3*h+1) := by
    have bounded := horizon.trans (Nat.pow_le_pow_left triple h)
    rw [← pow_mul] at bounded
    have p : 1 ≤ m^(3*h) := Nat.succ_le_iff.mpr (pow_pos mPos _)
    rw [pow_succ]
    exact (show T+1 ≤ m^(3*h)*2 by omega).trans (Nat.mul_le_mul_left _ capacity)
  have initial : n+m+1 ≤ m^3 := by omega
  have const : C*K^3 ≤ m^(C*K^3) := by
    have grow (a : ℕ) : a ≤ 2^a := by
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ]
        have p : 0 < 2^a := by positivity
        omega
    exact (grow _).trans (Nat.pow_le_pow_left capacity _)
  have k3 : K ≤ K^3 := by
    nlinarith [Nat.mul_le_mul_left K positiveK,Nat.mul_le_mul_left (K*K) positiveK]
  have coefficient : (C : ℝ)*K ≤ (m : ℝ)^(C*K^3) := by
    exact_mod_cast (Nat.mul_le_mul_left C k3).trans const
  have coefficient3 : (C : ℝ)*K^3 ≤ (m : ℝ)^(C*K^3) := by exact_mod_cast const
  have L9 := pow_le_pow_left₀ logPos logBound 9
  have L19 := pow_le_pow_left₀ logPos logBound 19
  have initialReal : (n : ℝ)+m+1 ≤ (m : ℝ)^3 := by exact_mod_cast initial
  have timeReal : (T : ℝ)+1 ≤ (m : ℝ)^(3*h+1) := by exact_mod_cast duration
  have startCost : (C : ℝ)*K*((n : ℝ)+m+1)*logCapacity m^9 ≤
      (m : ℝ)^(C*K^3+3*h+23) := by
    calc
      _ ≤ (m : ℝ)^(C*K^3)*(m : ℝ)^3*(m : ℝ)^9 :=
        mul_le_mul (mul_le_mul coefficient initialReal (by positivity) (by positivity)) L9
          (pow_nonneg logPos _) (by positivity)
      _ = (m : ℝ)^(C*K^3+12) := by rw [← pow_add,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by omega)
  have updateCost : (C : ℝ)*K^3*((T : ℝ)+1)*logCapacity m^19 ≤
      (m : ℝ)^(C*K^3+3*h+23) := by
    calc
      _ ≤ (m : ℝ)^(C*K^3)*(m : ℝ)^(3*h+1)*(m : ℝ)^19 :=
        mul_le_mul (mul_le_mul coefficient3 timeReal (by positivity) (by positivity)) L19
          (pow_nonneg logPos _) (by positivity)
      _ = (m : ℝ)^(C*K^3+3*h+20) := by rw [← pow_add,← pow_add]; congr 1 <;> omega
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by omega)
  have totalReal : (total : ℝ) ≤ (m : ℝ)^(C*K^3+3*h+24) := by
    apply source.trans ((add_le_add startCost updateCost).trans ?_)
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast capacity
    calc
      _ = 2*(m : ℝ)^(C*K^3+3*h+23) := (two_mul _).symm
      _ ≤ (m : ℝ)*(m : ℝ)^(C*K^3+3*h+23) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by rw [mul_comm,pow_succ (m : ℝ) (C*K^3+3*h+23)]
  exact_mod_cast totalReal

theorem bernsteinConductance_inverse_bound (K m : ℕ) :
    (schedulerConductance K m)⁻¹ ≤ ((⌈(K : ℝ)*capacityLogFactor^4⌉₊ : ℕ) : ℝ)*logCapacity m^4 := by
  have bit := two_mul_bits_le_scaled_logCapacity m
  have scaled := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(capacityBits (max 2 m) : ℝ)) bit 4
  calc
    _ = (K : ℝ)*(2*(capacityBits (max 2 m) : ℝ))^4 := by simp [schedulerConductance]
    _ ≤ (K : ℝ)*(capacityLogFactor*logCapacity m)^4 := mul_le_mul_of_nonneg_left scaled (by positivity)
    _ = ((K : ℝ)*capacityLogFactor^4)*logCapacity m^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem schedulerLogCapacity_mono {n m : ℕ} (size : n ≤ m) : logCapacity n ≤ logCapacity m := by
  unfold logCapacity
  have positive : (0 : ℝ) < (max 2 n : ℕ) := by exact_mod_cast (show 0 < max 2 n by omega)
  have ordered : (↑(max 2 n) : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (max_le_max (le_refl 2) size)
  exact add_le_add le_rfl (Real.log_le_log positive ordered)

theorem bernsteinInitialized_initialRows (C K h n m T : ℕ) (dense : n < m) (capacity : 2 ≤ m)
    (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h) :
    let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let exponent := C*kappa^3+3*h+24
    ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      rows ≤ m^exponent := by
  dsimp only
  let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  let exponent := C*kappa^3+3*h+24
  have scale : 1 ≤ capacityLogFactor := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold capacityLogFactor
    linarith [show 0 ≤ 2 / Real.log 2 by positivity]
  have kappaPos : 1 ≤ kappa := by
    have k : (1 : ℝ) ≤ K := by exact_mod_cast positiveK
    have lower := one_le_mul_of_one_le_of_one_le k (one_le_pow₀ scale (n := 4))
    exact_mod_cast lower.trans (Nat.le_ceil ((K : ℝ)*capacityLogFactor^4))
  have accuracy : (schedulerConductance K m)⁻¹ ≤ (kappa : ℝ)*logCapacity m^4 := bernsteinConductance_inverse_bound K m
  have localLog := schedulerLogCapacity_mono dense.le
  have nonnegN := scheduler_logCapacity_nonneg n
  have nonnegM := scheduler_logCapacity_nonneg m
  intro rows tracked
  have records : (rows : ℝ) ≤ (C : ℝ)*kappa*(n+m+1)*logCapacity m^9 := by
    apply tracked.trans
    calc
      _ ≤ (C : ℝ)*((kappa : ℝ)*logCapacity m^4)*(n+m+1)*logCapacity m^5 := by gcongr
      _ = _ := by ring
  exact bernsteinArena_source_prefix C kappa h n m T rows dense capacity kappaPos horizon
    (records.trans (le_add_of_nonneg_right (by positivity)))

theorem bernsteinInitialized_initialArena (C K h n m T : ℕ) (dense : n < m) (capacity : 2 ≤ m)
    (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h) :
    let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let exponent := C*kappa^3+3*h+24
    let bits := (2*exponent+3)*capacityBits m
    let limit := m^exponent+2
    ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^bits := by
  dsimp only
  let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  let exponent := C*kappa^3+3*h+24
  intro rows tracked
  have bounded := bernsteinInitialized_initialRows C K h n m T dense capacity positiveK horizon rows tracked
  have room := bernstein_initial_scratch_room m exponent rows capacity bounded
  change m^exponent+2+rows+2 ≤ 2^((2*exponent+3)*capacityBits m)
  omega

private theorem BernsteinSourceYield.arena_rows
    {P : OnlineProgram} {C K n m T h : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T (schedulerConductance K m) G strategy tape root)
    (success : SuccessfulDecomposition P C (schedulerConductance K m) n m T G strategy tape)
    (unit : ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T (schedulerConductance K m) G false strategy tape i).G)
    (dense : n < m) (capacity : 2 ≤ m) (positiveK : 1 ≤ K) (horizon : T ≤ (n+m+2)^h)
    (frames : root.outputs.length ≤ T+1) :
    let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    (root.outputs.map fun f => f.H.length).sum ≤ m^(C*κ^3+3*h+24) := by
  let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  obtain ⟨first,head,_,firstRows,_,updateRows⟩ := source.prefix_bounds success unit
  have headTail : root.outputs = first::root.outputs.drop 1 := by
    cases h : root.outputs with
    | nil => simp [h] at head
    | cons recorded later =>
      have same : recorded = first := by simpa [h] using head
      simp [same]
  have log := schedulerLogCapacity_mono dense.le
  have logNonneg := scheduler_logCapacity_nonneg n
  have inverseNonneg : 0 ≤ (schedulerConductance (K : ℝ) m)⁻¹ := by
    unfold schedulerConductance
    positivity
  have scale := bernsteinConductance_inverse_bound K m
  have κPos : 1 ≤ κ := by
    have coefficient : 1 ≤ capacityLogFactor := by
      unfold capacityLogFactor
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      linarith [show 0 ≤ 2/Real.log 2 by positivity]
    have k : (1 : ℝ) ≤ K := by exact_mod_cast positiveK
    have low := one_le_mul_of_one_le_of_one_le k (one_le_pow₀ coefficient (n := 4))
    exact_mod_cast low.trans (Nat.le_ceil _)
  have startup : (first.H.length : ℝ) ≤ (C : ℝ)*κ*(n+m+1)*logCapacity m^9 := by
    apply firstRows.trans
    calc
      _ ≤ (C : ℝ)*((κ : ℝ)*logCapacity m^4)*(n+m+1)*logCapacity m^5 := by gcongr
      _ = _ := by ring
  have updated : (((root.outputs.drop 1).map fun f => f.H.length).sum : ℝ) ≤
      (C : ℝ)*κ^3*(T+1)*logCapacity m^19 := by
    apply updateRows.trans
    have count : ((root.outputs.length-1 : ℕ) : ℝ)+1 ≤ (T : ℝ)+1 := by
      apply add_le_add_left
      exact_mod_cast (show root.outputs.length-1 ≤ T by omega)
    calc
      _ ≤ (C : ℝ)*(((κ : ℝ)*logCapacity m^4)^3)*(T+1)*logCapacity m^7 := by gcongr
      _ = _ := by ring
  apply bernsteinArena_source_prefix C κ h n m T _ dense capacity κPos horizon
  conv_lhs => rw [headTail]
  have castSum (reports : List Snapshot) :
      (((reports.map fun f => f.H.length).sum : ℕ) : ℝ) =
        (reports.map fun f => (f.H.length : ℝ)).sum := by
    induction reports with
    | nil => simp
    | cons report rest ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [castSum]
  simpa only [List.map_cons,List.sum_cons] using add_le_add startup updated

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

theorem bernsteinInitialized_firstWork
    {d baseBits bits regs n m inputEdges rawRows rebased native startupRate prep normalizer replay exit publicWork : ℕ}
    (width : bits = (d+1)*baseBits) (basePositive : 0 < baseBits) (nPositive : 0 < n)
    (capacity : inputEdges ≤ m)
    (rebasing : rebased ≤ rawRows)
    (initial : prep ≤ (5*baseBits+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*inputEdges)+
      (4*bits+18)*native+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2+normalizer)
    (normalize : normalizer ≤ 4*bits+24+7*(3*rawRows+1)+((8*bits+54)*rawRows+2)+
      7+((8*bits+60)*rawRows+2)+7)
    (run : replay ≤ (28*bits+158)*rebased+(8*bits+25)+startupRate*rebased)
    (restore : exit ≤ 6+(12*bits+46+7*(3*rawRows+1)))
    (publicCharge : publicWork ≤ prep+replay+exit+1) :
    publicWork ≤ (startupRate+512*(regs+1)*(bits+1))*(rawRows+native+n+m+1) := by
  have phase := scheduler_first_frame_charge (bits := bits) (rows := rawRows) (rawEdits := rawRows)
    (rebased := rebased) (startupRate := startupRate) (normalize := normalizer) (replay := replay)
    (restore := exit) (total := normalizer+replay+exit+1) le_rfl rebasing normalize run restore le_rfl
  have bitsGe : baseBits ≤ bits := by rw [width]; exact Nat.le_mul_of_pos_left _ (by omega)
  have dGe : d ≤ bits := by rw [width]; nlinarith
  let shell := 5*baseBits+28+(d+4+(4*bits+6)+8)+(64+8*bits+26*inputEdges)+
    (4*bits+18)*native+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2
  have shellBound : shell ≤ 256*(regs+1)*(bits+1)*(native+n+m+1) := by
    let rate := 256*(regs+1)*(bits+1)
    have registers : 0 ≤ regs*bits := Nat.zero_le _
    have fixed : 5*baseBits+d+20*bits+161+regs*(4*bits+11) ≤ rate := by
      dsimp only [rate]
      nlinarith
    have perNative : 4*bits+18 ≤ rate := by
      dsimp only [rate]
      nlinarith
    have perEdge : 26 ≤ rate := by
      dsimp only [rate]
      nlinarith
    calc
      shell = (5*baseBits+d+20*bits+161+regs*(4*bits+11))+(4*bits+18)*native+26*inputEdges := by
        dsimp only [shell]
        ring
      _ ≤ rate+rate*native+rate*m :=
        Nat.add_le_add (Nat.add_le_add fixed (Nat.mul_le_mul_right native perNative))
          ((Nat.mul_le_mul_left 26 capacity).trans (Nat.mul_le_mul_right m perEdge))
      _ = rate*(native+m+1) := by ring
      _ ≤ rate*(native+n+m+1) := Nat.mul_le_mul_left _ (by omega)
  have phaseRate : startupRate+64*bits+400 ≤ startupRate+512*(regs+1)*(bits+1) := by nlinarith
  have all : publicWork ≤ shell+(normalizer+replay+exit+1) := by dsimp [shell]; omega
  let rate := startupRate+512*(regs+1)*(bits+1)
  have shellTight : shell ≤ rate*(native+n+m) := by
    have double : native+n+m+1 ≤ 2*(native+n+m) := by omega
    calc
      shell ≤ 256*(regs+1)*(bits+1)*(native+n+m+1) := shellBound
      _ ≤ 256*(regs+1)*(bits+1)*(2*(native+n+m)) := Nat.mul_le_mul_left _ double
      _ = (512*(regs+1)*(bits+1))*(native+n+m) := by ring
      _ ≤ rate*(native+n+m) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  calc
    _ ≤ shell+(normalizer+replay+exit+1) := all
    _ ≤ rate*(native+n+m)+rate*(rawRows+1) :=
      Nat.add_le_add shellTight (phase.trans (Nat.mul_le_mul_right (rawRows+1) phaseRate))
    _ = rate*(rawRows+native+n+m+1) := by ring

theorem bernsteinFirstExit_ticks {origin s : ArithmeticState} {bits floor reported : ℕ}
    (saved : SchedulerSavedInitialReport origin s)
    (width : origin.nr 2 = bits) (offset : origin.nr 56 = floor)
    (rows : origin.nm (contextAddress bits 1 (floor+childDataCell 0)) = reported)
    (tag : s.nr 63 = 1) :
    bernsteinReplayExitTicks s = 6+(12*bits+46+7*(3*reported+1)) := by
  obtain ⟨sameWidth,sameFloor,backup,_,_⟩ := saved
  have atZero : s.nm (contextAddress bits (2^bits-1) (floor+childDataCell 0)) = reported := by
    have copied := backup 0 (by omega)
    simpa [initialReportCell,width,offset,rows] using copied
  rw [bernsteinReplayExitTicks,if_neg (by omega),sameWidth,sameFloor,width,offset,atZero]

theorem bernsteinInitialized_first_budget
    {C K n m d regs dispatchLimit rows native physical : ℕ} {ε sizeRate nativeRate : ℝ}
    (sparseComplement : 2 ≤ m) (dense : n < m) (positive : 0 < ε) (small : ε ≤ 1)
    (nonnegative : 0 ≤ nativeRate)
    (reported : (rows : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (source : (native : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (steps : let bits := (d+1)*capacityBits m
      let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
      physical ≤ (1024*(regs+1)*(bits+1)^2*(rate+1)+512*(regs+1)*(bits+1))*(rows+native+n+m+1)) :
    let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let workRate := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
    (physical : ℝ) ≤ initBudget
      (bernsteinResourceBounds C K sizeRate (workRate*(2*(C : ℝ)*κ+1)) workRate ((C : ℝ)*κ^3) 99 90) n m ε := by
  let κ := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
  let workRate := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
  have conductance := bernsteinConductance_inverse_bound K m
  have logBound := schedulerLogCapacity_mono dense.le
  have logNonneg : 0 ≤ logCapacity n := by
    unfold logCapacity
    have lower : (1 : ℝ) ≤ (max 2 n : ℕ) := by exact_mod_cast (show 1 ≤ max 2 n by omega)
    linarith [Real.log_nonneg lower]
  have sourceRate : (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 ≤
      ((C : ℝ)*κ)*(n+m+1)*logCapacity m^9 := by
    calc
      _ ≤ (C : ℝ)*((κ : ℝ)*logCapacity m^4)*(n+m+1)*logCapacity m^5 := by gcongr
      _ = _ := by ring
  have cost := bernsteinScheduler_startup_rate d regs dispatchLimit m nativeRate ε nonnegative positive small sparseComplement
  have hRate : 0 ≤ workRate := by unfold workRate; positivity
  change (physical : ℝ) ≤ initBudget
    (bernsteinResourceBounds C K sizeRate (workRate*(2*(C : ℝ)*κ+1)) workRate ((C : ℝ)*κ^3) 99 90) n m ε
  rw [show 2*(C : ℝ)*κ = 2*((C : ℝ)*κ) by ring]
  apply bernsteinResourceBounds_init C K sizeRate workRate ((C : ℝ)*κ^3) ε workRate ((C : ℝ)*κ)
    hRate (by positivity) positive small 90 90 n m rows native physical (reported.trans sourceRate) (source.trans sourceRate)
  let bits := (d+1)*capacityBits m
  let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
  let machineRate : ℕ := 1024*(regs+1)*(bits+1)^2*(rate+1)+512*(regs+1)*(bits+1)
  have physicalBound : (physical : ℝ) ≤ (machineRate : ℝ)*(rows+native+n+m+1) := by
    exact_mod_cast steps
  have total := physicalBound.trans (mul_le_mul_of_nonneg_right cost (by positivity))
  simpa only [workRate,add_assoc] using total

theorem bernstein59_first_publication_budget
    {C K n m d regs dispatchLimit inputEdges rawRows rebased native prep normalizer replay exit publicWork : ℕ}
    {ε sizeRate nativeRate : ℝ}
    (capacity : 2 ≤ m) (dense : n < m) (positive : 0 < n)
    (accuracy : 0 < ε) (accuracySmall : ε ≤ 1) (nativeNonneg : 0 ≤ nativeRate)
    (graphCapacity : inputEdges ≤ m)
    (rebasing : rebased ≤ rawRows)
    (reported : (rawRows : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (source : (native : ℝ) ≤ (C : ℝ)*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5)
    (basePositive : 0 < capacityBits m) :
    let bits := (d+1)*capacityBits m
    let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
    let activation := 1024*(regs+1)*(bits+1)^2*(rate+1)
    prep ≤ (5*capacityBits m+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*inputEdges)+
      (4*bits+18)*native+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3)+2+normalizer →
    normalizer ≤ 4*bits+24+7*(3*rawRows+1)+((8*bits+54)*rawRows+2)+
      7+((8*bits+60)*rawRows+2)+7 →
    replay ≤ (28*bits+158)*rebased+(8*bits+25)+activation*rebased →
    exit ≤ 6+(12*bits+46+7*(3*rawRows+1)) →
    publicWork ≤ prep+replay+exit+1 →
    let kappa := ⌈(K : ℝ)*capacityLogFactor^4⌉₊
    let workRate := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(nativeRate+2)
    (publicWork : ℝ) ≤ initBudget
      (bernsteinResourceBounds C K sizeRate (workRate*(2*(C : ℝ)*kappa+1)) workRate ((C : ℝ)*kappa^3) 99 90)
      n m ε := by
  dsimp only
  intro initial normalize run restore publication
  have total := bernsteinInitialized_firstWork (d := d) (baseBits := capacityBits m)
    (n := n) (m := m) (regs := regs) rfl basePositive positive graphCapacity rebasing initial
    normalize run restore publication
  exact bernsteinInitialized_first_budget (d := d) (regs := regs) (dispatchLimit := dispatchLimit)
    capacity dense accuracy accuracySmall nativeNonneg reported source total

theorem bernsteinBirth_array_room {n m inputEdges bits established consumed ceiling : ℕ}
    {s : ArithmeticState} {parents : List ℕ} {edges : Graph}
    (dense : n < m) (cap : inputEdges ≤ m) (width : m < 2^bits) (enough : 2 ≤ 2^bits)
    (old : s.nr 58 ≤ 18*2^bits+childInputCells n inputEdges+4*(established+consumed))
    (paid : established+consumed+pieceEditRecords (.create 0 parents edges) ≤ ceiling)
    (space : ceiling ≤ 2^bits) :
    s.nr 58+childInputCells parents.length edges.length ≤ 32*2^bits := by
  unfold childInputCells at old ⊢
  simp [pieceEditRecords] at paid
  omega

theorem BernsteinReplayReach.advance_child_visit
    {P : OnlineProgram} {slots entry n m T time mount callback lo hi ticks selected : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reach : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    {callbackEnd : ℕ}
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected ticks callbackEnd)
    (prepare : BernsteinQuiet P slots n m T ε G S (s,unread) mount [entry])
    (callbackPast : entry < callback)
    (context : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected)
    (selectedFits : selected < slots+1)
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (issued : selected < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) t.1 t.2 ∧
      ∀ j : Fin (slots+1), j.val ≠ selected → t.2 j = unread j := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  have usesSelected (i : ℕ) (before : i < ticks) :
      let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 = selected := by
    dsimp only
    intro hit
    by_cases settingUp : i < mount
    · rcases hit with pc | read
      · exact (prepare.avoid i settingUp (List.mem_singleton.mpr pc)).elim
      · exact (prepare.no_draw i settingUp read).elim
    by_cases inside : i < visit.index
    · exact context i (by omega) inside
    obtain ⟨above,_,quiet,_⟩ := visit.callbackWindow i (by omega) before
    rcases hit with pc | read
    · exact (ne_of_gt (callbackPast.trans_le above) pc).elim
    · exact (quiet read).elim
  refine ⟨reach.advance (ticks := ticks) allocation (fun i hi hit => (usesSelected i hi hit).trans_lt issued),?_⟩
  intro j different
  apply bernsteinRouted_preserves_other_slot j
  intro i hi
  dsimp only
  intro draw same
  have active := congrArg Fin.val same
  have selectedAt := usesSelected i hi (Or.inr draw)
  change ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected at selectedAt
  simp [schedulerActiveSlot,selectedAt,show selected ≤ slots by omega] at active
  exact different active.symm

theorem prior_batch_after_erase {scan : FrameScanState} {key id : ℕ} {batch : PieceBatch}
    (rank : scan.ranks key = 0)
    (member : batch ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches)
    (different : batch.start.key ≠ key) : batch ∈ scan.batches := by
  simp only [advanceFrameReplay, advancePieceBatches, rank] at member
  obtain ⟨old, prior, same⟩ := List.mem_map.mp member
  by_cases selected : old.start.key = key
  · rw [if_pos selected] at same
    exact (different (by rw [← same]; exact selected)).elim
  · rw [if_neg selected] at same
    exact same ▸ prior

theorem selected_batch_mem_after_erase {scan : FrameScanState} {key id : ℕ} {batch : PieceBatch}
    (rank : scan.ranks key = 0) (member : batch ∈ scan.batches) (selected : batch.start.key = key) :
    {batch with erasedRev := id :: batch.erasedRev} ∈
      (advanceFrameReplay scan (.eraseEdge key id)).batches := by
  simp only [advanceFrameReplay, advancePieceBatches, rank]
  exact List.mem_map.mpr ⟨batch, member, by simp [selected]⟩

theorem selected_batch_eq_after_erase {scan : FrameScanState} {key id : ℕ} {batch current : PieceBatch}
    (rank : scan.ranks key = 0) (keys : (scan.batches.map (fun b => b.start.key)).Nodup)
    (member : batch ∈ scan.batches) (selected : batch.start.key = key)
    (currentMember : current ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches)
    (currentSelected : current.start.key = key) : current = {batch with erasedRev := id :: batch.erasedRev} := by
  simp only [advanceFrameReplay, advancePieceBatches, rank] at currentMember
  obtain ⟨old, prior, same⟩ := List.mem_map.mp currentMember
  have oldSelected : old.start.key = key := by
    rw [← same] at currentSelected
    split at currentSelected <;> exact currentSelected
  have unique := List.inj_on_of_nodup_map keys prior member (oldSelected.trans selected.symm)
  subst old
  simpa [selected] using same.symm

private theorem reweightedSubgraph_length_le {n : ℕ} {G H : Graph}
    (h : ReweightedSubgraph n G H) : H.length ≤ G.length := by
  classical
  have hids : (H.map Edge.id).toFinset ⊆ (G.map Edge.id).toFinset := by
    intro id hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨_,_,_,_,f,hf,hid,_⟩ := h.2 e he
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨f,hf,hid.symm⟩
  simpa only [List.toFinset_card_of_nodup h.1, List.length_map] using
    (Finset.card_le_card hids).trans (List.toFinset_card_le (G.map Edge.id))

private theorem contractPiece_cons_of_bounds (p : ExpanderPiece) (e : Edge) (H : Graph)
    (hu : e.u < p.parent.length) (hv : e.v < p.parent.length) :
    contractPiece p (e :: H) =
      if p.parent[e.u] = p.parent[e.v] then contractPiece p H
      else {e with u := p.parent[e.u], v := p.parent[e.v]} :: contractPiece p H := by
  simp only [contractPiece, List.filterMap_cons, List.getElem?_eq_getElem hu,
    List.getElem?_eq_getElem hv]
  split <;> simp_all

private theorem contractPiece_mem {p : ExpanderPiece} {H : Graph} {g : Edge}
    (hg : g ∈ contractPiece p H) :
    ∃ e ∈ H, ∃ (hu : e.u < p.parent.length) (hv : e.v < p.parent.length),
      p.parent[e.u] ≠ p.parent[e.v] ∧
      g = {e with u := p.parent[e.u], v := p.parent[e.v]} := by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp hg
  change (p.parent[e.u]?.bind fun u => p.parent[e.v]?.bind fun v =>
    if u = v then none else some {e with u := u, v := v}) = some g at h
  by_cases hu : e.u < p.parent.length
  · by_cases hv : e.v < p.parent.length
    · simp only [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv,
        Option.bind_some] at h
      split at h
      · contradiction
      · exact ⟨e, he, hu, hv, ‹_ ≠ _›, (Option.some.inj h).symm⟩
    · simp [List.getElem?_eq_getElem hu, List.getElem?_eq_none (Nat.le_of_not_lt hv)] at h
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hu)] at h

private theorem contractPiece_ids_sublist (p : ExpanderPiece) (H : Graph)
    (hb : ∀ e ∈ H, e.u < p.parent.length ∧ e.v < p.parent.length) :
    ((contractPiece p H).map Edge.id).Sublist (H.map Edge.id) := by
  induction H with
  | nil => simp [contractPiece]
  | cons e H ih =>
    obtain ⟨hu, hv⟩ := hb e (by simp)
    have htail := ih (fun f hf => hb f (List.mem_cons_of_mem e hf))
    rw [contractPiece_cons_of_bounds p e H hu hv]
    split
    · exact htail.cons _
    · exact htail.cons_cons _

private theorem contractPiece_reweighted {n : ℕ} (p : ExpanderPiece)
    (hp : ∀ k ∈ p.parent, k < n) {G H : Graph}
    (hSub : ReweightedSubgraph p.parent.length G H) :
    ReweightedSubgraph n (contractPiece p G) (contractPiece p H) := by
  refine ⟨(contractPiece_ids_sublist p H (fun e he => ⟨(hSub.2 e he).1,
    (hSub.2 e he).2.1⟩)).nodup hSub.1, ?_⟩
  intro g hg
  obtain ⟨e, he, hu, hv, hne, rfl⟩ := contractPiece_mem hg
  obtain ⟨_, _, _, hw, f, hf, hid, hends⟩ := hSub.2 e he
  refine ⟨hp _ (List.getElem_mem hu), hp _ (List.getElem_mem hv), hne, hw, ?_⟩
  rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hfu : f.u < p.parent.length := h₁ ▸ hu
    have hfv : f.v < p.parent.length := h₂ ▸ hv
    have hpu : p.parent[e.u] = p.parent[f.u] := by simp only [h₁]
    have hpv : p.parent[e.v] = p.parent[f.v] := by simp only [h₂]
    refine ⟨{f with u := p.parent[f.u], v := p.parent[f.v]}, ?_, hid, Or.inl ⟨hpu, hpv⟩⟩
    apply List.mem_filterMap.mpr
    refine ⟨f, hf, ?_⟩
    simpa [List.getElem?_eq_getElem hfu, List.getElem?_eq_getElem hfv, ← hpu, ← hpv]
      using hne
  · have hfu : f.u < p.parent.length := h₂ ▸ hv
    have hfv : f.v < p.parent.length := h₁ ▸ hu
    have hpu : p.parent[e.u] = p.parent[f.v] := by simp only [h₁]
    have hpv : p.parent[e.v] = p.parent[f.u] := by simp only [h₂]
    refine ⟨{f with u := p.parent[f.u], v := p.parent[f.v]}, ?_, hid, Or.inr ⟨hpu, hpv⟩⟩
    apply List.mem_filterMap.mpr
    refine ⟨f, hf, ?_⟩
    simpa [List.getElem?_eq_getElem hfu, List.getElem?_eq_getElem hfv, ← hpu, ← hpv]
      using hne.symm

private theorem checkpoint_parent (batch : PieceBatch) :
    batch.checkpoint.parent = batch.start.parent := by
  rcases batch with ⟨start, ids⟩
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

private def pieceIDList (p : ExpanderPiece) : List ℕ :=
  (contractPiece p p.live).map Edge.id

private theorem checkpoint_pieceIDs_subset (batch : PieceBatch) :
    pieceIDList batch.checkpoint ⊆ pieceIDList batch.start := by
  intro key hk
  obtain ⟨out, hout, rfl⟩ := List.mem_map.mp hk
  obtain ⟨e, he, hSome⟩ := List.mem_filterMap.mp hout
  have hParent := checkpoint_parent batch
  refine List.mem_map.mpr ⟨out, List.mem_filterMap.mpr ⟨e,
    batch.installedBoundary_checkpoint_live_sublist.subset he, ?_⟩, rfl⟩
  simpa only [hParent] using hSome

private theorem contracted_ID_mem {p : ExpanderPiece} {id : ℕ}
    (h : id ∈ pieceIDList p) : id ∈ p.live.map Edge.id := by
  obtain ⟨out, hout, rfl⟩ := List.mem_map.mp h
  obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hout
  change (p.parent[e.u]?.bind fun u => p.parent[e.v]?.bind fun v =>
    if u = v then none else some {e with u := u, v := v}) = some out at heq
  cases hu : p.parent[e.u]? with
  | none => simp [hu] at heq
  | some u =>
    cases hv : p.parent[e.v]? with
    | none => simp [hu, hv] at heq
    | some v =>
      simp [hu, hv] at heq
      obtain ⟨_, rfl⟩ := heq
      exact List.mem_map.mpr ⟨e, he, rfl⟩

private def freshIDList : PieceEdit → List ℕ
  | .create _ _ edges => edges.map Edge.id
  | _ => []

private def retiredIDs (pieces : List ExpanderPiece) (edits : List PieceEdit) : Finset ℕ :=
  ((pieces.filter fun p => wasRemoved edits p.key).flatMap pieceIDList).toFinset

private def keptIDs (pieces : List ExpanderPiece) (edits : List PieceEdit) : Finset ℕ :=
  ((pieces.filter fun p => !wasRemoved edits p.key).flatMap pieceIDList).toFinset

private theorem freshIDList_length (edits : List PieceEdit) :
    (edits.flatMap freshIDList).length ≤ (edits.map pieceEditRecords).sum := by
  induction edits with
  | nil => simp
  | cons edit edits ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    cases edit <;> simp only [freshIDList, pieceEditRecords, List.length_nil, List.length_map] <;> omega

private theorem partition_IDs {pieces : List ExpanderPiece} {G : Graph}
    (h : (pieces.flatMap fun p => contractPiece p p.live).Perm G) :
    (pieces.flatMap pieceIDList).Perm (G.map Edge.id) := by
  have hm := h.map Edge.id
  rw [List.map_flatMap] at hm
  exact hm

private theorem filtered_flatMap_disjoint {α β : Type*} (xs : List α) (p : α → Bool)
    (f : α → List β) (h : (xs.flatMap f).Nodup) :
    List.Disjoint ((xs.filter p).flatMap f) ((xs.filter fun a => !p a).flatMap f) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, ht, hd⟩ := h
    have htail := ih ht
    have hsub (q : α → Bool) : ((xs.filter q).flatMap f) ⊆ xs.flatMap f := by
      intro z hz
      obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hz
      exact List.mem_flatMap.mpr ⟨b, List.mem_of_mem_filter hb, hzb⟩
    cases ha : p a with
    | false =>
      simp only [List.filter_cons, ha, Bool.false_eq_true, if_false, Bool.not_false, if_true,
        List.flatMap_cons]
      intro z hp hn
      rcases List.mem_append.mp hn with hn | hn
      · exact hd z hn z (hsub _ hp) rfl
      · exact htail hp hn
    | true =>
      simp only [List.filter_cons, ha, if_true, Bool.not_true, Bool.false_eq_true, if_false,
        List.flatMap_cons]
      intro z hp hn
      rcases List.mem_append.mp hp with hp | hp
      · exact hd z hp z (hsub _ hn) rfl
      · exact htail hp hn

/-- The union at the next frame can contain old edges of surviving pieces
and edges loaded by creation records. -/
private theorem next_IDs_subset {old next : List ExpanderPiece} {edits : List PieceEdit}
    {G : Graph} (hApply : applyPieceEdits old edits = some next)
    (hPart : (next.flatMap fun p => contractPiece p p.live).Perm G) :
    graphIDs G ⊆ keptIDs old edits ∪ (edits.flatMap freshIDList).toFinset := by
  classical
  have hInitial : (old.map initialPieceBatch).map PieceBatch.checkpoint = old := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_id' old
  have hBatch : applyPieceEdits ((old.map initialPieceBatch).map PieceBatch.checkpoint) edits =
      some next := by rwa [hInitial]
  have hNext := installedBoundary_checkpoints_of_grouped_edits hBatch
  intro id hid
  have hMem : id ∈ next.flatMap pieceIDList :=
    (partition_IDs hPart).mem_iff.mpr (List.mem_toFinset.mp hid)
  obtain ⟨p, hp, hidp⟩ := List.mem_flatMap.mp hMem
  rw [← hNext] at hp
  obtain ⟨batch, hb, rfl⟩ := List.mem_map.mp hp
  have hAtStart := checkpoint_pieceIDs_subset batch hidp
  rcases grouped_edits_origin hb with ⟨prev, hPrev, hEq, hn⟩ | ⟨key, parent, edges, he, hEq⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hPrev
    change batch.start = p at hEq
    have hRemove : wasRemoved edits p.key ≠ true := by
      intro h
      exact hn (hEq.symm ▸ (wasRemoved_iff edits p.key).mp h)
    apply Finset.mem_union_left
    apply List.mem_toFinset.mpr
    refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hEq ▸ hAtStart⟩
    cases hBool : wasRemoved edits p.key <;> simp_all
  · apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    refine List.mem_flatMap.mpr ⟨PieceEdit.create key parent edges, he, ?_⟩
    have hMem := contracted_ID_mem hAtStart
    simpa [hEq, newPiece, freshIDList] using hMem

/-- Retiring pieces after one parent update removes at most the number of
records in the new decomposition frame plus one contracted edge. -/
theorem retired_edge_count_le_frame_records {n m fuel : ℕ} {G G' rows : Graph}
    {old next : List ExpanderPiece} {msg : EncodedUpdate} {edits : List PieceEdit}
    (hValid : ValidGraph n G)
    (hOld : (old.flatMap fun p => contractPiece p p.live).Perm G)
    (hNext : (next.flatMap fun p => contractPiece p p.live).Perm G')
    (hUpdate : deliver n m 0 false G msg = some G')
    (hDecode : decodeEdits fuel rows = some edits)
    (hApply : applyPieceEdits old edits = some next) :
    (retiredIDs old edits).card ≤ rows.length + 1 := by
  classical
  have hPrior : retiredIDs old edits ⊆ graphIDs G := by
    intro id hid
    obtain ⟨p, hp, hId⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hid)
    exact List.mem_toFinset.mpr ((partition_IDs hOld).mem_iff.mp
      (List.mem_flatMap.mpr ⟨p, List.mem_of_mem_filter hp, hId⟩))
  have hDisjoint : Disjoint (retiredIDs old edits) (keptIDs old edits) := by
    apply Finset.disjoint_left.mpr
    intro id hr hk
    have hNodup := (partition_IDs hOld).nodup_iff.mpr hValid.1
    exact filtered_flatMap_disjoint old (fun p => wasRemoved edits p.key) pieceIDList hNodup
      (List.mem_toFinset.mp hr) (List.mem_toFinset.mp hk)
  have hBound := retired_edges_le_recreated_and_deleted hPrior hDisjoint
    (next_IDs_subset hApply hNext) (parent_update_loses_at_most_one_id hUpdate)
  exact hBound.trans (Nat.add_le_add_right
    ((List.toFinset_card_le _).trans ((freshIDList_length edits).trans_eq
      (installedBoundary_pieceEditRecords_sum_of_decode hDecode))) 1)

/-- Count the actual projected ledger drains against the new records.
The initial piece keys are filtered once, even when a key is removed
more than once in the frame. -/
theorem retired_batch_cost_le_records {n m fuel : ℕ} {G G' rows : Graph}
    {old : List PieceBatch} {next : List ExpanderPiece} {msg : EncodedUpdate} {edits : List PieceEdit}
    (cost : PieceBatch → ℕ)
    (valid : ValidGraph n G)
    (partition : ((old.map PieceBatch.checkpoint).flatMap fun p => contractPiece p p.live).Perm G)
    (newPartition : (next.flatMap fun p => contractPiece p p.live).Perm G')
    (update : deliver n m 0 false G msg = some G') (decode : decodeEdits fuel rows = some edits)
    (applyEdits : applyPieceEdits (old.map PieceBatch.checkpoint) edits = some next)
    (charge : ∀ b ∈ old, cost b ≤ (contractPiece b.checkpoint b.checkpoint.live).length) :
    ((old.filter fun b => wasRemoved edits b.start.key).map cost).sum ≤ rows.length+1 := by
  let removed := old.filter fun b => wasRemoved edits b.start.key
  let ids := removed.flatMap (pieceIDList ∘ PieceBatch.checkpoint)
  have agreed : ids = ((old.map PieceBatch.checkpoint).filter fun p => wasRemoved edits p.key).flatMap pieceIDList := by
    have checkpointKey (b : PieceBatch) : b.checkpoint.key = b.start.key := by
      unfold PieceBatch.checkpoint
      induction b.erasedRev with
      | nil => rfl
      | cons id ids ih => exact ih
    simp [ids,removed,List.filter_map,List.flatMap_map,Function.comp_def,checkpointKey]
  have unique : ids.Nodup := by
    rw [agreed]
    exact ((partition_IDs partition).nodup_iff.mpr valid.1).sublist (List.filter_sublist.flatMap pieceIDList)
  have sumCosts (bs : List PieceBatch) (subset : ∀ b ∈ bs, b ∈ old) :
      (bs.map cost).sum ≤ (bs.flatMap (pieceIDList ∘ PieceBatch.checkpoint)).length := by
    induction bs with
    | nil => simp
    | cons b rest ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Function.comp_apply,pieceIDList,List.length_map]
      exact Nat.add_le_add (charge b (subset b (by simp))) (ih (fun a ha => subset a (List.mem_cons_of_mem b ha)))
  have lengths := sumCosts removed (fun b hb => (List.mem_filter.mp hb).1)
  have count := retired_edge_count_le_frame_records valid partition newPartition update decode applyEdits
  have card : (retiredIDs (old.map PieceBatch.checkpoint) edits).card = ids.length := by
    rw [← List.toFinset_card_of_nodup unique,agreed]
    rfl
  exact lengths.trans (card ▸ count)

theorem SchedulerLiveLedger.retirement_rows {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {s : ArithmeticState} {n m fuel : ℕ} {G G' rows : Graph} {msg : EncodedUpdate} {edits : List PieceEdit}
    {next : List ExpanderPiece} (live : SchedulerLiveLedger regs batches s)
    (valid : ValidGraph n G) (oldPartition : ((batches.map PieceBatch.checkpoint).flatMap fun p => contractPiece p p.live).Perm G)
    (newPartition : (next.flatMap fun p => contractPiece p p.live).Perm G')
    (update : deliver n m 0 false G msg = some G') (decode : decodeEdits fuel rows = some edits)
    (applyEdits : applyPieceEdits (batches.map PieceBatch.checkpoint) edits = some next)
    (parents : ∀ b ∈ batches, ∀ v ∈ b.checkpoint.parent, v < n)
    (supports : ∀ b ∈ batches, ReweightedSubgraph b.checkpoint.parent.length b.checkpoint.live
      (readOutput (live.paused b.start.key).machine)) :
    (((batches.filter fun b => wasRemoved edits b.start.key).map fun b => (live.nodes (live.slot b.start.key)).length).sum) ≤
      rows.length+1 := by
  apply retired_batch_cost_le_records _ valid oldPartition newPartition update decode applyEdits
  intro b hb
  rw [live.nodes_length b hb]
  exact reweightedSubgraph_length_le (contractPiece_reweighted b.checkpoint (parents b hb) (supports b hb))

private theorem sampler_live_partition {pieces samplers : List PieceBatch}
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers) :
    ((samplers.map PieceBatch.checkpoint).flatMap fun p => contractPiece p p.live) =
      ((pieces.map PieceBatch.checkpoint).flatMap fun p => contractPiece p p.live) := by
  induction related with
  | nil => rfl
  | cons agreement _ ih =>
    simp only [List.map_cons,List.flatMap_cons,ih]
    simp [contractPiece,agreement.live,agreement.parent]

private theorem sampler_parent_labels {pieces samplers : List PieceBatch} {n : ℕ}
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (parents : ∀ p ∈ pieces, ∀ v ∈ p.checkpoint.parent, v < n) :
    ∀ b ∈ samplers, ∀ v ∈ b.checkpoint.parent, v < n := by
  induction related with
  | nil => simp
  | @cons p b pieces samplers agreement _ ih =>
    intro candidate member v label
    rcases List.mem_cons.mp member with rfl | tail
    · exact parents p (by simp) v (by simpa only [agreement.parent] using label)
    · exact ih (fun piece belongs => parents piece (List.mem_cons_of_mem _ belongs)) candidate tail v label

/-- Use the previously proved retirement charge for the sampler ledger.
Contraction sees the same live edges in the source and rebased pieces. -/
theorem bernstein59_retirement_bound
    {regs : List (Bool × ℕ)} {oldPieces newPieces oldSamplers newSamplers : List PieceBatch}
    {s : ArithmeticState} {C φ η : ℝ} {B : ResourceBounds} {strength maxBirth slots n m : ℕ}
    {before after rows : Graph} {message : EncodedUpdate} {edits : List PieceEdit}
    {unread : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {live : SchedulerLiveLedger regs oldSamplers s}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η live unread authority)
    (oldRelated : List.Forall₂ SamplerMatchesPiece oldPieces oldSamplers)
    (newRelated : List.Forall₂ SamplerMatchesPiece newPieces newSamplers)
    (valid : ValidGraph n before)
    (oldDecomposition : ValidDecomposition C φ n m before (oldPieces.map PieceBatch.checkpoint))
    (newDecomposition : ValidDecomposition C φ n m after (newPieces.map PieceBatch.checkpoint))
    (delivered : deliver n m 0 false before message = some after)
    (decoded : decodeEdits rows.length rows = some edits)
    (applied : applyPieceEdits (oldSamplers.map PieceBatch.checkpoint) edits = some (newSamplers.map PieceBatch.checkpoint)) :
    live.retirementRows edits ≤ rows.length+1 := by
  refine live.retirement_rows valid ?_ ?_ delivered decoded applied ?_ ?_
  · rw [sampler_live_partition oldRelated]
    exact oldDecomposition.1
  · rw [sampler_live_partition newRelated]
    exact newDecomposition.1
  · apply sampler_parent_labels oldRelated
    intro b member
    exact (oldDecomposition.2.2.2.2 _ (List.mem_map.mpr ⟨b,member,rfl⟩)).2.1
  · intro b member
    obtain ⟨_,saved,_⟩ := archive.forget_authority b member
    obtain ⟨visible⟩ := samplerLifetime_visibleCheckpoint saved.saved saved.born saved.labels (live.graph b member) saved.capacity saved.success
    obtain ⟨first,_,guarantees⟩ := successful_child_prefix visible.success
    obtain ⟨ticks,index,work,atFrame⟩ := visible.visible
    exact (guarantees ticks index _ atFrame).1

set_option linter.defProp false in
private abbrev SchedulerEraseMountTrace.routed := @scheduler_mounted_edit_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinQuiet.raw_history := @scheduler_quiet_control_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinCheckpointTime.extend := @scheduler_quiet_control_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.create_fresh := @scheduler_replay_invariant_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinReplayEdits.erase_present := @scheduler_replay_invariant_specifications.2.1

set_option linter.defProp false in
private abbrev BernsteinRootReservation.occupied_le := @scheduler_source_checkpoint_specifications.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSourceYield.resume := @scheduler_source_checkpoint_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinLifetimeCost.erase := @scheduler_lifetime_accounting_specifications.2.1

set_option linter.defProp false in
private abbrev SchedulerFrameAccounts.erase_at_entries := @scheduler_lifetime_accounting_specifications.2.2.2.2.2

set_option linter.defProp false in
private abbrev BernsteinSamplerArena.outside_other_update := @scheduler_sampler_geometry_specifications.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerInput.transport_ranges := @scheduler_sampler_geometry_specifications.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerInput.transport_region := @scheduler_sampler_geometry_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.advance_other := @scheduler_slot_observation_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.output_rows := @scheduler_sampler_archive_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSlotObservation.resume_anchor := @scheduler_resume_delivery_specifications.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinPublicCheckpoint.update_allocation := @scheduler_public_checkpoint_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev BernsteinSamplerArchive.native_transcript := @scheduler_visit_observation_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev SchedulerLiveLedger.rows_bound := @scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev bernsteinReplay_cursor_erase := @scheduler_initial_replay_entry_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private def BernsteinReplayAccount.birth
    {birthRate eraseRate baseRecords baseWork inputBase records work key ticks lower upper slot : ℕ}
    {parents : List ℕ} {edges : Graph} {s t : ArithmeticState}
    (a : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records work s)
    (frame : SchedulerPrivateArrays lower upper slot s t (childInputCells parents.length edges.length))
    (allocation : t.nr 59 = s.nr 59+1)
    (paid : ticks ≤ birthRate*pieceEditRecords (.create key parents edges)) :
    BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
      (records+pieceEditRecords (.create key parents edges)) (work+ticks) t := by
  refine ⟨?_,?_⟩
  · rw [allocation]
    exact a.charge.birth paid
  · simpa only [Nat.add_assoc] using bernsteinReplay_cursor_birth (key := key) frame a.inputCursor

private def BernsteinReplayAccount.erase
    {birthRate eraseRate baseRecords baseWork inputBase records work key id ticks lower upper slot : ℕ}
    {s t : ArithmeticState}
    (a : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase records work s)
    (frame : SchedulerPrivateArrays lower upper slot s t)
    (charge : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork
      (records+pieceEditRecords (.eraseEdge key id)) (work+ticks) (t.nr 59)) :
    BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
      (records+pieceEditRecords (.eraseEdge key id)) (work+ticks) t := by
  refine ⟨charge,?_⟩
  simpa only [Nat.add_assoc] using bernsteinReplay_cursor_erase (key := key) (id := id) frame a.inputCursor

set_option maxHeartbeats 5000000 in
private theorem bernstein59_installed_update : Bernstein59InstalledPhase (some true) := by
  intro h c decomposer C K hc hC hK kappa exponent d confidence
  intro samplingK samplingPositive sizeRate nativeRate sizePositive nativePositive rates
  intro child entry regs targets coord loc rate B n m T ε G S hn dense ep small valid cap weight unit horizon measurable
  intro slots root φ η A program full clean sourceGood childGood
  intro pieceEntry strength samplerBounds maxBirth limit bits floor rootStrategy authority rootRate birthRate eraseRate carry
  let callbackRate := 2048*(regs.length+targets.length+1)*(bits+1)^2
  let virtualRate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
  let Authorized := bernsteinSamplerAuthority program slots coord loc.child loc.resume n m T ε G S full
  let Lifetime {children : List PieceBatch} {q : ArithmeticState} (ledger : SchedulerLiveLedger regs children q) :=
    fun accounts => BernsteinLifetimeAccounts ledger accounts strength maxBirth callbackRate samplerBounds η Authorized
  have sameAuthority {slot : ℕ} {s₁ s₂ : Strategy} {t₁ t₂ : BucketTape}
      (x : Authorized slot s₁ t₁) (y : Authorized slot s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
    obtain ⟨fit,hStrategy,hTape⟩ := x
    obtain ⟨fit',hStrategy',hTape'⟩ := y
    exact ⟨hStrategy.trans hStrategy'.symm,hTape.trans hTape'.symm⟩
  have rootSlot : 1 ≤ slots := Nat.le_of_lt_succ root.isLt
  let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
  let normalize := gate+4
  let restore := normalize+(schedulerInitialReportCode normalize loc.prepass).length
  let ω : BucketTape := fun _ => 0
  have mTwo : 2 ≤ m := by omega
  have exponentPositive : 0 < exponent := by
    dsimp [exponent]
    omega
  have twoFits : 2 ≤ maxBirth := by
    change 2 ≤ (max 2 m)^exponent
    calc
      2 ≤ max 2 m := le_max_left _ _
      _ = (max 2 m)^1 := (pow_one _).symm
      _ ≤ (max 2 m)^exponent := Nat.pow_le_pow_right (by omega) exponentPositive
  obtain ⟨arenaSlots,arenaWidth,arenaPacked,_,_⟩ := scheduler_ledger_arena m exponent mTwo
  have slotReserve : limit ≤ slots := by
    simpa [limit,maxBirth,slots,bernsteinSlotCount,d,max_eq_right mTwo] using arenaSlots
  have widthRoom : maxBirth ≤ 2^bits := by
    simpa [maxBirth,bits,d,max_eq_right mTwo] using arenaWidth
  have packed : 3*(limit*maxBirth+1) < 8*2^bits := by
    simpa [limit,maxBirth,bits,d,max_eq_right mTwo] using arenaPacked
  have rootFits : 1 < 2^bits := twoFits.trans widthRoom
  have basePositive : 0 < capacityBits m := by
    unfold capacityBits
    simp [show m ≠ 0 by omega]
  have strengthPositive : 0 < (strength : ℝ) := by
    dsimp [strength]
    rw [max_eq_right mTwo]
    have : 0 < samplingK := samplingPositive
    positivity
  have samplerPositive : PositiveBounds samplerBounds := by
    refine ⟨?_,?_,?_⟩ <;> dsimp [samplerBounds,RAMImplementation.sampledTransferBounds] <;> positivity
  have tapeRoom : limit ≤ slots+1 := slotReserve.trans (Nat.le_succ _)
  have nonnegative : 0 ≤ ε*φ^5/(2*(C : ℝ)^2) := by dsimp [φ]; unfold schedulerConductance; positivity
  have seed : (true,2000) ∈ regs := by
    simp [regs,schedulerRegisters,switchRegisters_strength_mem]
  have tracked : ∀ r ∈ switchRegisters [] child, r ∈ regs := by
    intro r member
    have covered : r ∈ switchRegisters decomposer child := by
      simp only [switchRegisters,List.mem_eraseDups,List.nil_append] at member ⊢
      rw [List.filterMap_append]
      exact List.mem_append_right _ member
    simp [regs,schedulerRegisters,switchRegisters_le_withStrength decomposer child r covered]
  have uniform : ∀ labels birth, birth ≤ maxBirth →
      sizeBudget samplerBounds labels birth η ≤ A*labels := by
    intro labels birth birthFit
    exact (rates labels m birth (max_le twoFits birthFit) ε ep).1
  have coordinate := bernsteinInitializedScheduler_coordinator_blocks C K samplingK d decomposer
  have reportGates := bernsteinInitializedScheduler_initial_blocks C K samplingK d decomposer
  have views := bernsteinInitializedScheduler_child_views C K samplingK d decomposer
  obtain ⟨rootCallback,retireBlock,eraseBlock,birthBlock,publishBlock,parkBlock,resumeBlock,scanBlock,replayBlock⟩ := coordinate
  obtain ⟨updateGate,exitGate,normalizer,restoreBlock⟩ := reportGates
  obtain ⟨rootView,childView⟩ := views
  obtain ⟨rootTail,rootProgram⟩ := rootView
  obtain ⟨rootPre,rootPost,rootPC',rootLayout⟩ := rootCallback
  obtain ⟨scanPre,scanPost,scanPC,scanLayout⟩ := scanBlock
  obtain ⟨replayPre,replayPost,replayPC,replayLayout⟩ := replayBlock
  obtain ⟨retirePre,retirePost,retirePC,retireLayout⟩ := retireBlock
  obtain ⟨birthPre,birthPost,birthPC,birthLayout⟩ := birthBlock
  obtain ⟨erasePre,erasePost,erasePC,eraseLayout⟩ := eraseBlock
  obtain ⟨parkPre,parkPost,parkPC,parkLayout⟩ := parkBlock
  obtain ⟨childLead,childTail,childEntry,childProgram⟩ := childView
  change childLead.length = pieceEntry at childEntry
  obtain ⟨publishPre,publishPost,publishPC,publishLayout⟩ := publishBlock
  obtain ⟨gatePre,gatePost,gatePC,gateLayout⟩ := exitGate
  obtain ⟨restorePre,restorePost,restorePC,restoreLayout⟩ := restoreBlock
  change parkPre.length = loc.child at parkPC
  change scanPre.length = loc.prepass at scanPC
  have scanShape : program = scanPre++
      (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core++scanPost := by
    simpa only [scanPC,retirePC,replayPC] using scanLayout
  have retireShape : program = retirePre++schedulerRetireCode retirePre.length scanPre.length++retirePost := by
    simpa only [retirePC,scanPC] using retireLayout
  have replayShape : program = replayPre++
      (schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).map .core++replayPost := by
    simpa only [replayPC,gatePC,erasePC,birthPC] using replayLayout
  have launchShape : program =
      birthPre++schedulerBirthLaunchCode birthPre.length pieceEntry regs++birthPost := by
    simpa only [birthPC] using birthLayout
  have reconcilePosition : loc.reconcile = loc.child+14*regs.length+24 := by
    simp [loc,schedulerCoordinatorLocations,schedulerParkCode_length,Nat.add_assoc]
  have parkShape : program = parkPre++(schedulerParkCode parkPre.length regs).map .core++
        (schedulerReconcileCode (parkPre.length+14*regs.length+24) replayPre.length).map .core++parkPost := by
    change program = parkPre++((schedulerParkCode loc.child regs).map .core++
      (schedulerReconcileCode loc.reconcile loc.replay).map .core)++parkPost at parkLayout
    rw [reconcilePosition,← parkPC,← replayPC] at parkLayout
    simpa only [List.append_assoc] using parkLayout
  have parkPast : pieceEntry < loc.child := by
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have gateShape : program = gatePre++[.core (.natConst 8 1),
      .core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost := by
    simpa only [restorePC,publishPC] using gateLayout
  have restoreShape : program = restorePre++
      (schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost := by
    simpa only [restorePC,publishPC] using restoreLayout
  have publishShape : program = publishPre++schedulerPublishCode publishPre.length loc.resume regs++publishPost := by
    simpa only [publishPC] using publishLayout
  have scanAbove : pieceEntry+1 ≤ scanPre.length := by
    rw [scanPC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have retireAbove : pieceEntry+1 ≤ retirePre.length := by
    rw [retirePC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have replayAbove : pieceEntry+1 ≤ replayPre.length := by
    rw [replayPC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  let «protected» := [coord,loc.child,loc.resume]
  have resumeNonempty (pc : ℕ) (addresses : List ℕ) :
      0 < (resumeDispatchCode pc addresses).length := by
    cases addresses <;> simp [resumeDispatchCode]
  have callbackBeforeScan : coord < loc.prepass ∧ loc.child < loc.prepass ∧ loc.resume < loc.prepass := by
    have dispatchPositive := resumeNonempty loc.resume targets
    change 0 < (resumeDispatchCode _ targets).length at dispatchPositive
    dsimp [loc,schedulerCoordinatorLocations] at dispatchPositive ⊢
    omega
  have callbackBeforeRetire : coord < loc.retire := by
    have nonempty : 0 < (schedulerDecompositionCallback 0 0 regs).length := by
      simp [schedulerDecompositionCallback] <;> omega
    change coord < coord+(schedulerDecompositionCallback 0 0 regs).length+
      (schedulerEditDispatchCode 0 0 0 0 0).length
    omega
  have retireEnds : retirePre.length+(schedulerRetireCode retirePre.length scanPre.length).length = loc.erase := by
    have width := schedulerRetireHandler.size retirePre.length scanPre.length
    change (schedulerRetireCode retirePre.length scanPre.length).length = schedulerRetireHandler.words at width
    rw [width,retirePC]
    rfl
  have retireBeforeCallbacks : loc.erase ≤ loc.child ∧ loc.erase ≤ loc.resume := by
    dsimp [loc,schedulerCoordinatorLocations]
    omega
  have protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).length := by
    constructor
    · intro pc member
      simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rw [scanPC]
      rcases member with rfl|rfl|rfl
      · exact Or.inl callbackBeforeScan.1
      · exact Or.inl callbackBeforeScan.2.1
      · exact Or.inl callbackBeforeScan.2.2
    · intro pc member
      simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl
      · exact Or.inl (by rwa [retirePC])
      · exact Or.inr (by simpa only [retireEnds] using retireBeforeCallbacks.1)
      · exact Or.inr (by simpa only [retireEnds] using retireBeforeCallbacks.2)
    · intro pc member
      have scanBeforeReplay : loc.prepass ≤ loc.replay := by
        dsimp [loc,schedulerCoordinatorLocations]
        omega
      simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rw [replayPC]
      rcases member with rfl|rfl|rfl
      · exact Or.inl (callbackBeforeScan.1.trans_le scanBeforeReplay)
      · exact Or.inl (callbackBeforeScan.2.1.trans_le scanBeforeReplay)
      · exact Or.inl (callbackBeforeScan.2.2.trans_le scanBeforeReplay)
  have rootNativeEnd : schedulerChildEntry entry decomposer decomposer.length ≤ coord := by
    simp [schedulerChildEntry,coord,pieceEntry,schedulerBodyLength] <;> omega
  have rootBeforeChild : coord < loc.child := by
    have earlier : coord < loc.retire := callbackBeforeRetire
    dsimp [loc,schedulerCoordinatorLocations] at earlier ⊢
    omega
  have childBeforeResume : loc.child ≤ loc.resume := by
    dsimp [loc,schedulerCoordinatorLocations]
    omega
  have nativeBeforeRoot : schedulerChildEntry pieceEntry child child.length ≤ coord := by
    change schedulerChildEntry pieceEntry child child.length ≤ pieceEntry+schedulerBodyLength child
    simp [schedulerChildEntry,schedulerBodyLength] <;> omega
  have nativeBeforeChild := nativeBeforeRoot.trans rootBeforeChild.le
  have nativeBeforeResume := nativeBeforeChild.trans childBeforeResume
  have callbackEnd : schedulerCallbackEnd parkPre.length replayPre.length regs = loc.resume := by
    calc
      schedulerCallbackEnd parkPre.length replayPre.length regs =
          loc.child+14*regs.length+24+330 := by
        rw [parkPC]
        simp only [schedulerCallbackEnd,schedulerParkCode_length,schedulerReconcileCode_length]
        omega
      _ = loc.reconcile+330 := congrArg (·+330) reconcilePosition.symm
      _ = loc.resume := rfl
  have birthEnds : birthPre.length+(schedulerBirthLaunchCode birthPre.length pieceEntry regs).length = loc.publish := by
    rw [birthPC,schedulerBirthLaunch_size]
    rfl
  have birthAfterRoot : coord < birthPre.length := by
    rw [birthPC]
    change coord < loc.retire+schedulerRetireHandler.words+(schedulerEraseCode 0 0 regs).length
    exact callbackBeforeRetire.trans_le (by omega)
  have birthBeforeCallbacks : loc.publish ≤ loc.child ∧ loc.publish ≤ loc.resume := by
    dsimp [loc,schedulerCoordinatorLocations]
    omega
  have resumeWithinProgram : loc.resume < gate := by
    obtain ⟨prefixCode,_,_,_,len,_,_,layout,_,_⟩ :=
      scheduledUnweightedProgram_passes_split C K samplingK d decomposer child regs
        schedulerRetireHandler schedulerReconcileHandler
    change prefixCode.length = loc.prepass at len
    change bernsteinSchedulerProgram C K samplingK d decomposer true = _ at layout
    have prepassWithin : loc.prepass ≤ gate := by
      dsimp only [gate]
      rw [layout,List.length_append,List.length_append,len]
      omega
    exact callbackBeforeScan.2.2.trans_le prepassWithin
  have publishBetween : coord < loc.publish ∧ loc.publish < loc.child := by
    have earlier : coord < loc.retire := callbackBeforeRetire
    have nonemptyPublish : 0 < (schedulerPublishCode 0 0 regs).length := by
      simp [schedulerPublishCode]
    dsimp [loc,schedulerCoordinatorLocations] at earlier ⊢
    omega
  let publicationProtected := pieceEntry :: «protected»
  have pieceBeforeCoord : pieceEntry < coord := by
    dsimp only [coord,pieceEntry,schedulerBodyLength]
    omega
  have protectedBeforeGate (pc : ℕ) (member : pc ∈ publicationProtected) : pc < gate := by
    have childBeforeGate := childBeforeResume.trans_lt resumeWithinProgram
    have coordBeforeGate := rootBeforeChild.trans childBeforeGate
    simp only [publicationProtected,«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · exact pieceBeforeCoord.trans coordBeforeGate
    · exact coordBeforeGate
    · exact childBeforeGate
    · exact resumeWithinProgram
  have publicationQuiet {q : InteractionState} {tapes : Fin (slots+1) → BucketTape} {childPC : ℕ}
      (ready : BernsteinReplayExit replayPre.length regs C φ ε A samplerBounds bits floor slots n m
        maxBirth strength childPC q tapes authority) :
      BernsteinQuiet program slots n m T ε G S (q,tapes) (bernsteinReplayExitTicks q.machine+1)
        publicationProtected := by
    apply ready.publication_quiet_at ω replayShape gateShape restoreShape publishShape publicationProtected
    · intro pc member
      rcases List.mem_cons.mp member with rfl|blocked
      · exact Or.inl (by omega)
      · exact protection.replay pc blocked
    · intro pc member
      rw [gatePC]
      have below := protectedBeforeGate pc member
      exact Or.inl (by omega)
    · intro pc member
      rw [restorePC]
      have below := protectedBeforeGate pc member
      have gateBeforeRestore : gate ≤ restore := by dsimp [restore,normalize]; omega
      exact Or.inl (below.trans_le gateBeforeRestore)
    · rw [publishPC]
      intro member
      have beforePiece := pieceBeforeCoord.trans publishBetween.1
      have beforeResume := publishBetween.2.trans_le childBeforeResume
      simp only [publicationProtected,«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with hit|hit|hit|hit
      · exact (ne_of_gt beforePiece) hit
      · exact (ne_of_gt publishBetween.1) hit
      · exact (ne_of_lt publishBetween.2) hit
      · exact (ne_of_lt beforeResume) hit
  have birthAbove : pieceEntry+1 ≤ birthPre.length := by
    rw [birthPC]
    dsimp [loc,schedulerCoordinatorLocations,coord,pieceEntry,schedulerBodyLength]
    omega
  have samplingCost (labels birth : ℕ) (room : max 2 birth ≤ (max 2 m)^exponent) :=
    (rates labels m birth room ε ep).2.1
  have epsSmall : ε ≤ 1 := by linarith
  have widthPositive : 0 < bits := Nat.mul_pos (Nat.succ_pos d) basePositive
  have rateBound : ((rootRate+256*(bits+1)+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤
      rate*logCapacity m^90*ε⁻¹^4 := by
    apply (bernsteinScheduler_rate_domination d regs.length targets.length m nativeRate ε
      nativePositive.le ep epsSmall mTwo).trans
    dsimp only [rate]
    have logNonnegative : 0 ≤ logCapacity m := by
      unfold logCapacity
      have base : (1 : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
      linarith [Real.log_nonneg base]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr ep.le) _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg logNonnegative _)
    apply mul_le_mul_of_nonneg_right _ (add_nonneg nativePositive.le (by norm_num))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    norm_num
  have restoredMarks {q : InteractionState} {t : ArithmeticState} {rows : Graph} {childPC : ℕ}
      {batches : List PieceBatch}
      (cursor : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows ⟨0,fun _ => 0,batches⟩ [] q)
      (frame : SchedulerRootRestoreFrame q.machine t) :
      ∀ key, t.nm (frameRemovalAddress bits floor key) = 0 := by
    intro key
    have unchanged := (frame.banks 0 (by positivity) (by decide) (8*key+7)).1
    rw [cursor.cursor.width,cursor.cursor.offset] at unchanged
    have mark := cursor.table key
    have memory : t.nm (frameRemovalAddress bits floor key) = q.machine.nm (frameRemovalAddress bits floor key) := by
      simpa only [contextBankView,frameRemovalAddress,Nat.add_assoc] using unchanged
    exact memory.trans mark
  dsimp only
  intro pre atPublish first previous state published checkpoint running currentValid currentCap currentUnit add id u v input
  obtain ⟨old,⟨absolute,fresh⟩,rootStream,stateBits,stateFloor,stateDescriptor,stateLogStride,stateMarks,bufferAbove,
    stateLogBase,stateRootStride,stateStrength,stateTolerance,publicObservation,publicGeometry,⟨publicArena⟩,publicLifetime,publicCredit⟩ := checkpoint
  have position : BernsteinCheckpointTime program slots n m T ε G S full absolute state := ⟨fresh.position⟩
  have room := fresh.output_horizon running
  let native := old.publication.rootYield
  have delivered := native.accept_update (published.deliver running) old.publication.rootGraph
    old.publication.rootCount room
  have rootPC : old.publication.root.machine.pc ≤ decomposer.length := sourceYield_pc_le native
  obtain ⟨«prefix»,suffix,addresses,ordered⟩ := schedulerReturnTargets_complete entry decomposer child false
    old.publication.root.machine.pc rootPC
  obtain ⟨resumePre,resumePost,resumePC,resumeLayout⟩ := resumeBlock
  have resumeShape : program = resumePre++(resumeDispatchCode resumePre.length
    («prefix»++schedulerChildEntry entry decomposer old.publication.root.machine.pc::suffix)).map .core++resumePost := by
    change resumePre.length = loc.resume at resumePC
    change targets = «prefix»++schedulerChildEntry entry decomposer old.publication.root.machine.pc::suffix at addresses
    change program = resumePre++(resumeDispatchCode loc.resume targets).map .core++resumePost at resumeLayout
    rw [resumePC,← addresses]
    exact resumeLayout
  have atGate : state.1.machine.pc = publishPre.length+1 := by
    rw [published.pc,atPublish,publishPC]
  let rootLead := schedulerInitializedPrefix C K d ++
    schedulerBootCode (schedulerInitializedPrefix C K d).length samplingK entry
  have rootLeadLength : rootLead.length = entry := by
    simp [rootLead,entry,schedulerBootCode_length]
  have rootShape : program = compiledSchedulerChild rootLead coord decomposer rootTail := rootProgram
  have rootParkShape : compiledSchedulerChild rootLead coord decomposer rootTail =
      rootPre++schedulerDecompositionCallback rootPre.length gate regs++rootPost := by
    rw [← rootShape,rootPC']
    exact rootLayout
  have rootPublishShape : compiledSchedulerChild rootLead coord decomposer rootTail =
      publishPre++schedulerPublishCode publishPre.length resumePre.length regs++publishPost := by
    rw [← rootShape,resumePC]
    exact publishShape
  have rootResumeShape : compiledSchedulerChild rootLead coord decomposer rootTail =
      resumePre++(resumeDispatchCode resumePre.length
        («prefix»++schedulerChildEntry rootLead.length decomposer old.publication.root.machine.pc::suffix)).map .core++resumePost := by
    rw [← rootShape,rootLeadLength]
    exact resumeShape
  have covered : ∀ op ∈ decomposer, ∀ r, destination op = some r → r ∈ regs := by
    intro op member r writes
    have used : r ∈ switchRegisters decomposer child := by
      simp only [switchRegisters,List.mem_eraseDups,List.mem_filterMap]
      exact ⟨op,List.mem_append_left _ member,writes⟩
    simp [regs,schedulerRegisters,switchRegisters_le_withStrength decomposer child r used]
  have sourceSupported (i : ℕ) :
      let ch := resumeYield n m 0 T false old.publication.root state.1.message
      let z := (onlineStep decomposer n m 0 T φ G false rootStrategy (full root))^[i] ch
      z.done = false → z.machine.halted = false → decomposer[z.machine.pc]? = some .yield →
      z.outputs = ch.outputs → RegistersSupported regs
        (pausedYield decomposer n m 0 T φ G false (full root) z).machine := by
    dsimp only
    intro active live fetch _
    let ch := resumeYield n m 0 T false old.publication.root state.1.message
    have same : ch.machine = old.publication.root.machine := by
      unfold ch resumeYield
      split <;> try rfl
      split <;> rfl
    have support : RegistersSupported regs ch.machine := by
      rw [same]
      exact old.publication.rootBuffers.parked.supported
    have checked := onlineRun_registers_supported decomposer regs covered
      n m 0 T φ G false rootStrategy (full root) ch support i
    let z := (onlineStep decomposer n m 0 T φ G false rootStrategy (full root))^[i] ch
    change z.done = false at active
    change z.machine.halted = false at live
    change decomposer[z.machine.pc]? = some .yield at fetch
    let parked := pausedYield decomposer n m 0 T φ G false (full root) z
    have natural : parked.machine.nr = z.machine.nr := by
      simp [parked,pausedYield,onlineStep,active,live,fetch,deliver_empty_message]
    have real : parked.machine.rr = z.machine.rr := by
      simp [parked,pausedYield,onlineStep,active,live,fetch,deliver_empty_message]
    change RegistersSupported regs parked.machine
    exact ⟨fun j absent => by rw [natural]; exact checked.natural j absent,
      fun j absent => by rw [real]; exact checked.real j absent⟩
  have rootBuffers : BernsteinRootBuffers decomposer rootLead.length regs n m φ G state.1.machine
      old.publication.root.machine := by simpa only [rootLeadLength] using old.publication.rootBuffers
  have rootToOld := rootBuffers.input_registers_agree old.publication.rootBuffers
  have mountedBufferAbove (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 20) :
      18*2^bits ≤ rootBuffers.buffer.nr j := by
    rw [rootToOld j lo (by omega)]
    exact bufferAbove j lo hi
  have packedCount : state.1.machine.nm 0 ≤ limit*maxBirth :=
    old.publication.ledger.ledger.count_le limit maxBirth
      (old.publication.ledger.rows_bound limit maxBirth old.memory.allocation.2
        old.publication.archive.forget_authority.output_rows)
  have outputsBelow : 3*state.1.machine.nm 0 < 8*2^bits := by omega
  have rootNatural : 3*state.1.machine.nm 0 < rootBuffers.buffer.nr 19 :=
    outputsBelow.trans_le (by have above := mountedBufferAbove 19 (by decide) (by decide); omega)
  have rootReal : state.1.machine.nm 0 < rootBuffers.buffer.nr 20 := by
    have above := mountedBufferAbove 20 (by decide) (by decide)
    omega
  have descriptorEnd (slot : ℕ) (allocated : slot < 2^bits) :
      metadataHead (atContext state.1.machine slot)+9 ≤ 18*2^bits := by
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),
      stateDescriptor]
    omega
  have rootAboveOutput : 3*state.1.machine.nm 0 < metadataHead (atContext state.1.machine 1) := by
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),
      stateDescriptor]
    omega
  have rootMetadata : metadataHead (atContext state.1.machine 1)+9 ≤ state.1.machine.nr 56 := by
    have ending := descriptorEnd 1 rootFits
    rw [stateFloor]
    dsimp [floor]
    omega
  have rootInputMetadata : ∀ j, 17 ≤ j → j ≤ 20 →
      metadataHead (atContext state.1.machine 1)+9 ≤ rootBuffers.buffer.nr j :=
    fun j lo hi => (descriptorEnd 1 rootFits).trans (mountedBufferAbove j lo hi)
  have childInputMetadata : ∀ b ∈ old.publication.samplers,
      metadataHead (atContext state.1.machine (old.publication.ledger.slot b.start.key))+9 ≤ rootBuffers.buffer.nr 19 ∧
      metadataHead (atContext state.1.machine (old.publication.ledger.slot b.start.key))+9 ≤ state.1.machine.nr 56 := by
    intro b member
    have slot := (old.publication.ledger.allocated b member).2.trans_le old.publication.ledger.nextFits
    rw [stateBits] at slot
    have ending := descriptorEnd _ slot
    exact ⟨ending.trans (mountedBufferAbove 19 (by decide) (by decide)),
      by rw [stateFloor]; dsimp [floor]; omega⟩
  have frameBudget {frame : Snapshot} {out : BernsteinRoutedState slots}
      (updated : BernsteinPublicCheckpoint program decomposer entry regs C φ ε samplerBounds slots n m T
        maxBirth strength limit rootRate (256*(bits+1)) birthRate eraseRate G S rootStrategy (full root)
        full first frame out.1 out.2 authority)
      (outputs : out.1.outputs = state.1.outputs++[frame]) (work : out.1.work = frame.work) :
      (frame.work : ℝ)-first.work ≤ updateBudget B m state.1.outputs.length ε := by
    have conductance := bernsteinConductance_inverse_bound K m
    have phiPositive : 0 < φ := (schedulerConductance_spec (K := (K : ℝ))
      (by exact_mod_cast (show 0 < K from hK)) m).1
    have rateNonnegative : 0 ≤ rate := by
      dsimp only [rate]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
        (add_nonneg nativePositive.le (by norm_num))
    have charge := updated.update_budget_of_source sourceGood (K : ℝ) kappa sizeRate
      (rate*(2*(C : ℝ)*kappa+1)) rate 99 90 dense.le (Nat.cast_nonneg _) phiPositive
      (Nat.cast_nonneg _) conductance ep epsSmall rateNonnegative rateBound
    rw [outputs,List.length_append,List.length_singleton,Nat.add_sub_cancel,work] at charge
    exact charge
  have frameAllocation {nativeRoot q : InteractionState} {sourceFrame : Snapshot} {edits : List PieceEdit}
      (yielded : BernsteinSourceYield decomposer n m T φ G rootStrategy (full root) nativeRoot)
      (historyUnit : ∀ i ≤ yielded.tick,
        UnweightedInput (interaction decomposer n m 0 T φ G false rootStrategy (full root) i).G)
      (reported : nativeRoot.outputs = old.publication.root.outputs++[sourceFrame])
      (decoded : decodeEdits sourceFrame.H.length sourceFrame.H = some edits)
      (allocation : q.machine.nr 59 = state.1.machine.nr 59) :
      q.machine.nr 59+edits.countP PieceEdit.creates ≤ limit := by
    have count : nativeRoot.outputs.length ≤ T+1 := by
      rw [reported,List.length_append,List.length_singleton,old.publication.rootCount]
      omega
    have charged := yielded.arena_rows sourceGood historyUnit dense mTwo hK horizon count
    exact old.update_allocation reported decoded allocation
      (by simpa only [limit,maxBirth,max_eq_right mTwo,exponent,kappa] using Nat.add_le_add_right charged 2)
  let rootPending := old.source
  have rootRun := bernsteinNativeRootUpdate (authority := authority) rootLead rootTail decomposer rootPre rootPost
    publishPre publishPost
    resumePre resumePost regs «prefix» suffix coord gate slots n m T ε φ G S rootStrategy ω (full root)
    state.1 old.publication.root state.2 rootSlot
    old.publication.samplers old.publication.ledger rootBuffers native rootParkShape rootPC'
    rootPublishShape rootResumeShape (by rwa [rootLeadLength]) atGate published.live running
    add id u v input delivered.2.1 delivered.2.2
  let step := bernsteinRoutedStep slots program n m T ε G S
  let deliveryTicks := 3+((if add then 41 else 24)+(24+regs.length*(4*state.1.machine.nr 2+11)+
    ((if add then 7 else 3)+1)))
  have supportedAtPublication : RegistersSupported regs (activeChildState state.1.machine 0) := by
    have cover := bernsteinInitializedScheduler_register_cover C K samplingK d decomposer
    have supported := bernsteinRouted_registers_supported program regs slots n m T ε G S full cover absolute 0
    rwa [fresh.position] at supported
  have rootLog : state.1.machine.nr 38 =
      ledgerLogAddress (state.1.machine.nr 2) (state.1.machine.nr 56) 0 := by
    rw [stateBits,stateFloor]
    exact stateLogBase
  have rootFitsAt : 1 < 2^state.1.machine.nr 2 := by
    rw [stateBits]
    exact rootFits
  have strideAt : state.1.machine.nr 41 = 8*2^state.1.machine.nr 2 := by
    rw [stateBits]
    exact stateLogStride
  have rootDeliverySetup := schedulerPublish_resumeRoot program publishPre publishPost resumePre resumePost
    «prefix» suffix (schedulerChildEntry entry decomposer old.publication.root.machine.pc)
    n m T regs ε φ G S ω state.1 old.publication.root.machine
    (by simpa only [resumePC] using publishShape) resumeShape ordered atGate published.live running
    add id u v input rootBuffers.parked supportedAtPublication rootBuffers.buffer rootBuffers.input
    rootBuffers.descriptor (by simpa only [rootLeadLength] using rootBuffers.nativePC)
    rootBuffers.floor rootBuffers.naturalBank rootBuffers.realBank rootBuffers.arraysNat
    rootBuffers.arraysReal rootBuffers.updateNat rootBuffers.updateReal rootFitsAt
    rootLog strideAt
  have rootSetupRun := rootDeliverySetup
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,delivery⟩ := rootDeliverySetup
  obtain ⟨deliveryPC,deliveryRunning,deliveryLive,deliverySlot,deliveryHistory,deliveryPayload,
    deliveryTarget,_⟩ := delivery
  have rootDeliveryAll : BernsteinQuiet program slots n m T ε G S state deliveryTicks publicationProtected := by
    apply BernsteinQuiet.of_block_window (lower := publishPre.length)
      (upper := publishPre.length+(schedulerPublishCode publishPre.length loc.resume regs).length)
      ω deliveryHistory
    · intro i before
      let code := schedulerPublishCode publishPre.length loc.resume regs
      let pad : OnlineProgram := List.replicate publishPre.length (.core .halt)
      have padLength : pad.length = publishPre.length := List.length_replicate
      have guarded := schedulerPublish_deliverRoot (pad++code) pad [] loc.resume
        (schedulerChildEntry entry decomposer old.publication.root.machine.pc)
        n m T regs ε φ G S ω state.1 old.publication.root.machine
        (by simp [code,padLength]) (by simpa [padLength] using atGate) published.live running
        add id u v input rootBuffers.parked supportedAtPublication rootBuffers.buffer rootBuffers.input
        rootBuffers.descriptor (by simpa only [rootLeadLength] using rootBuffers.nativePC)
        rootBuffers.floor rootBuffers.naturalBank rootBuffers.realBank rootBuffers.arraysNat
        rootBuffers.arraysReal rootBuffers.updateNat rootBuffers.updateReal rootFitsAt
        rootLog strideAt
      have transfer := bernsteinGuardedBlock_transfer publishPre code publishPost n m T ε G S
        ω state.1 deliveryTicks ((congrArg InteractionState.done guarded.1).trans running) guarded.2.1
      have installed : publishPre++code++publishPost = program := publishShape.symm
      simpa only [installed] using transfer.2 i before
    · intro address member
      have last : publishPre.length+(schedulerPublishCode publishPre.length loc.resume regs).length = loc.child := by
        rw [publishPC,schedulerPublish_size]
        rfl
      simp only [publicationProtected,«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl
      · exact Or.inl ((pieceBeforeCoord.trans publishBetween.1).trans_eq publishPC.symm)
      · exact Or.inl (publishPC.symm ▸ publishBetween.1)
      · exact Or.inr (by rw [last])
      · exact Or.inr (by rw [last]; exact childBeforeResume)
  have rootDeliveryQuiet : BernsteinQuiet program slots n m T ε G S state deliveryTicks «protected» :=
    ⟨rootDeliveryAll.noread,fun i hi hit => rootDeliveryAll.avoid i hi (List.mem_cons_of_mem pieceEntry hit)⟩
  have confirmsRoot := publicObservation.root_reply
    (φ := φ) (message := forwardedMessage add id u v 1) ω rootDeliveryQuiet
    (by cases add <;> simp [forwardedMessage])
  have rootExecution := rootRun supportedAtPublication rootNatural rootReal rootFitsAt rootLog
    strideAt (by simpa only [root,bernsteinRootSlot] using rootStream)
    old.publication.related samplerBounds η strength maxBirth limit old.publication.archive old.memory
    rootPending old.nativeUnit currentUnit delivered.1 sourceSupported rootAboveOutput rootMetadata
    rootInputMetadata childInputMetadata (by simpa only [stateBits,stateFloor] using stateMarks)
    (by
      dsimp only
      intro pc on live slot arrays
      rw [← rootShape] at pc on live slot arrays
      rw [input]
      apply confirmsRoot
      · rwa [← resumePC]
      · exact on
      · exact live
      · simpa [root,bernsteinRootSlot] using slot
      · simpa only [input] using arrays)
  dsimp only [bernsteinNativeRootUpdateSpec] at rootExecution
  rw [← rootShape] at rootExecution
  obtain ⟨nativeTicks,rootTicks,edits,sourceFrame,later,chargedRoot,oldOutputs,rootGraph,rootWork,
    nativeReported,sourceFrameShape,rootTapes,readyRoot,⟨savedRoot,rootBufferAddresses,rootNatLength,rootRealLength⟩,
    ⟨yieldedRoot,yieldedTime⟩,rootArchive,rootMemory,rootControls,rootStride,rootLow,rootDecoded,rootEdits,
    rootDecomposition,sourceTrace,related,sourceTail,rootReply,nativeWork,rootUnits,⟨continuation⟩,rootReceipt,⟨rootVisit⟩,
    nativeGraph,samplerSlots,samplerPauses,rootStrength⟩ :=
    rootExecution
  let rootState := step^[rootTicks] state
  let startNative := resumeYield n m 0 T false old.publication.root state.1.message
  let nativeAt := (onlineStep decomposer n m 0 T φ G false rootStrategy (full root))^[nativeTicks] startNative
  let nextRoot := pausedYield decomposer n m 0 T φ G false (full root) nativeAt
  have rootPosition : BernsteinCheckpointTime program slots n m T ε G S full (rootTicks+absolute) rootState :=
    position.extend rfl
  have rootUnitPrefix : ∀ j ≤ yieldedRoot.tick,
      UnweightedInput (interaction decomposer n m 0 T φ G false rootStrategy (full root) j).G := by
    simpa only [yieldedTime] using rootUnits
  have chargeRoom : rootState.1.machine.nr 59+edits.countP PieceEdit.creates ≤ limit := by
    apply frameAllocation yieldedRoot rootUnitPrefix nativeReported _ (rootControls 59 (by decide))
    simpa only [sourceFrameShape] using rootDecoded
  obtain ⟨updatePre,updatePost,updatePC,updateLayout⟩ := updateGate
  have updateShape : program = updatePre++[.core (.natConst 8 0),
      .core (.natBranch 63 8 normalize scanPre.length)]++updatePost := by
    simpa only [scanPC] using updateLayout
  let readyForGate : SchedulerPassInvariant regs updatePre.length nextRoot.machine.pc bits 1 floor sourceFrame.H
      ⟨frameRecordCount edits,fun _ => 0,old.publication.samplers⟩ edits rootState.1 :=
    ⟨by simpa only [updatePC,stateBits,stateFloor,sourceFrameShape] using readyRoot.cursor,
      readyRoot.remaining,by simpa only [stateBits,stateFloor] using readyRoot.table,readyRoot.pieces⟩
  have initialTag : rootState.1.machine.nr 63 = 2 :=
    (rootControls 63 (by decide)).trans old.initialized
  have certifiedSource : ValidDecompositionTrace C φ n m (old.publication.pieces.map PieceBatch.checkpoint)
      (sourceFrame::later) := by
    rw [← sourceTail]
    exact old.source.certified
  have enterPass := bernstein59_enter_update_pass program updatePre updatePost regs normalize scanPre.length
    nextRoot.machine.pc bits floor slots limit n m T strength maxBirth (rootTicks+absolute)
    ε C φ η samplerBounds G S ω rootState.1 rootState.2 full sourceFrame later
    old.publication.pieces old.publication.samplers edits updateShape readyForGate
    (by simpa only [sourceFrameShape] using rootDecoded) initialTag certifiedSource old.publication.related
    rootArchive rootMemory rootPosition
  dsimp only at enterPass
  obtain ⟨entered,enteredTime,enteredOutputs,enteredGraph,enteredWork,enteredTape,enteredArchive,enteredMemory,
    enteredEdits,enteredDecomposition,enteredTrace,enteredRelated,enteredFrame,enteredTag,enteredPaused,enteredSlots⟩ := enterPass
  let passState := step^[2] rootState
  have allocationInPass : passState.1.machine.nr 59+edits.countP PieceEdit.creates ≤ limit := by
    rw [enteredFrame.allocation]
    exact chargeRoom
  have passRun : step^[2+rootTicks] state = passState := by
    rw [Function.iterate_add_apply]
  have passGraph : passState.1.G = state.1.G := enteredGraph.trans rootGraph
  have sourceGraph : sourceFrame.G = passState.1.G :=
    (congrArg Snapshot.G sourceFrameShape).trans passGraph.symm
  have passOutputs : passState.1.outputs = state.1.outputs := enteredOutputs.trans oldOutputs
  have passWork : passState.1.work = state.1.work+rootTicks+2 := enteredWork.trans (by rw [rootWork])
  let Calibrated (q : InteractionState) : Prop := BernsteinReplayCalibrated bits floor strength q.machine
  let Keep (q : InteractionState) (unread : Fin (slots+1) → BucketTape) : Prop :=
    Bernstein59ParkedAt program decomposer entry regs slots pieceEntry n m T bits false ε φ η G S full
      rootState.1.machine nextRoot.machine q unread ∧ unread root = passState.2 root ∧ Calibrated q
  let ObserveLater (q : InteractionState) {children : List PieceBatch}
      (ledger : SchedulerLiveLedger regs children q.machine) (unread : Fin (slots+1) → BucketTape) : Prop :=
    BernsteinPublicObservations program slots coord loc.child loc.resume n m T ε G S full
      q ledger unread root nextRoot.history ∧ BernsteinSamplerGeometry child pieceEntry bits floor limit maxBirth η ledger ∧
      Nonempty (BernsteinSamplerArena floor savedRoot.buffer ledger)
  have rootCalibrated : Calibrated rootState.1 := by
    refine ⟨(rootControls 38 (by decide)).trans stateLogBase,?_,?_⟩
    · simpa only [stateBits] using rootStride
    · exact rootStrength.trans stateStrength
  have gateQuiet : BernsteinQuiet program slots n m T ε G S rootState 2 publicationProtected := by
    refine bernstein59_update_gate_quiet ω updateShape readyForGate.cursor.pc readyForGate.cursor.running
      readyForGate.cursor.live ?_ ?_
    · intro member
      exact (Nat.ne_of_lt (protectedBeforeGate _ member)) updatePC
    · intro member
      have before := protectedBeforeGate _ member
      omega
  have calibrationAfterGate : Calibrated passState.1 :=
    (show BernsteinReplayCalibrated bits floor strength rootState.1.machine from rootCalibrated).advance
      enteredFrame.calibration
  have callbackInside : rootVisit.index < rootTicks := by
    by_contra! outside
    have same := Nat.le_antisymm rootVisit.beforeReturn outside
    have reached := rootVisit.callbackPC
    rw [same,readyRoot.cursor.pc] at reached
    have separation : coord < gate := rootBeforeChild.trans (childBeforeResume.trans_lt resumeWithinProgram)
    omega
  let callbackState := (step^[rootVisit.index] state).1
  let callbackTicks := regs.length*(4*callbackState.machine.nr 2+11)+24+
    (2*(4*callbackState.machine.nr 2+6)+8)+3
  have callbackClock : callbackTicks+rootVisit.index = rootTicks := rootVisit.callbackClock
  have callbackLayout : program =
      rootPre++schedulerDecompositionCallback rootPre.length gate regs++rootPost := by
    rw [rootShape]
    exact rootParkShape
  have callbackFacts := bernsteinRootCallback_control (n := n) (m := m) (T := T) (ε := ε) (G := G) (S := S)
    (unread := (step^[rootVisit.index] state).2) ω callbackLayout
    (rootVisit.callbackPC.trans rootPC'.symm) rootVisit.callbackLive rootVisit.callbackRunning
    rootVisit.callbackFits rootVisit.callbackSupported rootVisit.callbackMetadata (by
      rw [rootPC']
      exact rootBeforeChild.trans (childBeforeResume.trans_lt resumeWithinProgram))
  let mountTicks := (2*«prefix».length+3)+deliveryTicks
  let raw := onlineStep program n m 0 T ε G false S ω
  let deliveryState := raw^[deliveryTicks] state.1
  have mountHistory := congrArg (fun q : InteractionState => q.history.2.2) rootSetupRun.1
  have setupExact (i : ℕ) (hi : i ≤ mountTicks) :
      step^[i] state = (raw^[i] state.1,state.2) :=
    schedulerRouted_of_no_draw slots program n m T ε G S state.1 state.2 ω i
      (bernstein_no_draw_prefix program n m T ε G S ω state.1 mountHistory i hi)
  have dispatchControl := bernsteinResumeDispatch_control (n := n) (m := m) (T := T)
    (ε := ε) (G := G) (S := S) (ω := ω) (s := deliveryState)
    resumeShape deliveryPC deliveryLive deliveryRunning deliveryTarget ordered
  have dispatchSlot := schedulerResumeDispatch_window_slot resumeShape dispatchControl.2
  have dispatchScope (i : ℕ) (lo : deliveryTicks ≤ i) (hi : i < mountTicks) :
      loc.resume ≤ (step^[i] state).1.machine.pc ∧ (step^[i] state).1.machine.nr 1 = 1 := by
    have within : i-deliveryTicks < 2*«prefix».length+3 := by
      change i < 2*«prefix».length+3+deliveryTicks at hi
      omega
    have split : raw^[i] state.1 = raw^[i-deliveryTicks] deliveryState := by
      conv_lhs => rw [show i = i-deliveryTicks+deliveryTicks by omega,Function.iterate_add_apply]
    have atDispatch := (dispatchControl.2 _ within).1
    rw [resumePC] at atDispatch
    rw [setupExact i hi.le,split]
    exact ⟨atDispatch,(dispatchSlot _ within.le).trans deliverySlot⟩
  have resumeStrict : loc.child < loc.resume := by
    have positive : 0 < (schedulerParkCode 0 regs).length := by simp [schedulerParkCode_length]
    dsimp [loc,schedulerCoordinatorLocations]
    omega
  have rootFront : BernsteinQuiet program slots n m T ε G S state mountTicks [pieceEntry] := by
    constructor
    · intro i hi
      change (step^[i] state).2 = state.2 ∧ (step^[i] state).1.history.2.2 = state.1.history.2.2
      rw [setupExact i hi]
      exact ⟨rfl,bernstein_no_draw_prefix program n m T ε G S ω state.1 mountHistory i hi⟩
    · intro i bound
      change (step^[i] state).1.machine.pc ∉ [pieceEntry]
      intro pc
      by_cases early : i < deliveryTicks
      · exact rootDeliveryAll.avoid i early ((List.mem_singleton.mp pc).symm ▸ List.mem_cons_self)
      have lower := (dispatchScope i (Nat.le_of_not_gt early) bound).1
      exact (ne_of_gt ((pieceBeforeCoord.trans rootBeforeChild).trans_le (childBeforeResume.trans lower)))
        (List.mem_singleton.mp pc)
  have rootMount : ∀ i < mountTicks,
      let stateAt := (step^[i] state).1
      (stateAt ∈ schedulerPauseEvent coord loc.child ∨ stateAt ∈ schedulerDrawStates program ∨
        stateAt ∈ schedulerLiveEntry slots loc.resume (schedulerActiveSlot slots stateAt)) →
        stateAt.machine.pc = loc.resume ∧ stateAt.machine.nr 1 = 1 := by
    intro i bound
    dsimp only
    intro event
    rcases event with pause|event
    · change (step^[i] state).1.machine.pc = coord ∨ (step^[i] state).1.machine.pc = loc.child at pause
      by_cases early : i < deliveryTicks
      · exact (rootDeliveryQuiet.avoid i early (by
          simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false]
          exact pause.elim Or.inl (fun atChild => Or.inr (Or.inl atChild)))).elim
      · have lower := (dispatchScope i (Nat.le_of_not_gt early) bound).1
        exact (pause.elim (ne_of_gt ((rootBeforeChild.trans resumeStrict).trans_le lower))
          (ne_of_gt (resumeStrict.trans_le lower))).elim
    · rcases event with draw|resumed
      · exact (rootFront.no_draw i bound draw).elim
      · have pc := resumed.2.2.1
        by_cases early : i < deliveryTicks
        · exact (rootDeliveryQuiet.avoid i early (by
            change (step^[i] state).1.machine.pc ∈ «protected»
            rw [pc]
            simp [«protected»])).elim
        · exact ⟨pc,(dispatchScope i (Nat.le_of_not_gt early) bound).2⟩
  have callbackBeforeSnapshot : pieceEntry < rootPre.length := by
    rw [rootPC']
    exact pieceBeforeCoord
  have rootRear : BernsteinQuiet program slots n m T ε G S (step^[rootVisit.index] state)
      (rootTicks-rootVisit.index) [pieceEntry] := by
    have duration : rootTicks-rootVisit.index = callbackTicks := by omega
    rw [duration]
    refine BernsteinQuiet.of_raw ω callbackFacts.1 ?_
    intro i hi pc
    have clean := bernstein_no_draw_prefix program n m T ε G S ω callbackState callbackFacts.1 i hi.le
    have routed := schedulerRouted_of_no_draw slots program n m T ε G S callbackState
      (step^[rootVisit.index] state).2 ω i clean
    change step^[i] (step^[rootVisit.index] state) =
      (raw^[i] callbackState,(step^[rootVisit.index] state).2) at routed
    have lower := (callbackFacts.2 i hi).1
    change rootPre.length ≤ (step^[i] (step^[rootVisit.index] state)).1.machine.pc at lower
    rw [routed] at lower
    exact (ne_of_gt (callbackBeforeSnapshot.trans_le lower)) (List.mem_singleton.mp pc)
  have endRootReach : BernsteinReplayReach program slots pieceEntry n m T ε G S full (rootTicks+absolute)
      rootState.1 rootState.2 := by
    exact BernsteinReplayReach.advance_root_visit fresh rootVisit.toSchedulerPrivateVisit
      (rootVisit.toSchedulerPrivateVisit.context_of_layout rootProgram rootVisit.mountedSlot)
      rootFront rootRear (rootControls 59 (by decide)).ge
      (by rw [rootControls 59 (by decide)]; exact old.memory.allocation.1)
  let savedAtEntry := installedRootBuffer savedRoot rootLeadLength
  have savedAtEntry_buffer : savedAtEntry.buffer = savedRoot.buffer :=
    installedRootBuffer_data savedRoot rootLeadLength
  have rootReservation : BernsteinRootReservation savedAtEntry.buffer (rootState.1.machine.nr 58) := by
    rw [savedAtEntry_buffer]
    refine ⟨?_,rootNatLength,rootRealLength⟩
    intro j lower upper
    calc
      bernsteinRootInputEnd savedRoot.buffer j = bernsteinRootInputEnd rootBuffers.buffer j :=
        bernsteinRootInputEnd_congr rootBufferAddresses lower upper
      _ = bernsteinRootInputEnd old.publication.rootBuffers.buffer j :=
        bernsteinRootInputEnd_congr rootToOld lower upper
      _ ≤ state.1.machine.nr 58 := publicArena.rootReserved j lower upper
      _ = rootState.1.machine.nr 58 := (rootControls 58 (by decide)).symm
  have commonParked : Bernstein59ParkedAt program decomposer entry regs slots pieceEntry n m T bits false ε φ η
      G S full rootState.1.machine nextRoot.machine rootState.1 rootState.2 := by
    refine ⟨rootTicks+absolute,⟨⟨endRootReach,?_,?_,?_,?_,?_⟩⟩⟩
    · constructor
      · refine ⟨readyRoot.cursor.offset.trans stateFloor,?_,?_,initialTag⟩
        · exact (rootControls 57 (by decide)).trans stateDescriptor
        · exact (rootControls 41 (by decide)).trans stateLogStride
      · rw [rootControls 57 (by decide)]
        have low : state.1.machine.nr 57 < state.1.machine.nr 56 := by rw [stateDescriptor,stateFloor]; omega
        have beforeMeta : state.1.machine.nr 57 < metadataHead (atContext state.1.machine 1) := by
          simp [metadataHead,atContext]
        have beforeUpdate : state.1.machine.nr 57 < rootBuffers.buffer.nr 19 := by
          rw [stateDescriptor]
          have bound := mountedBufferAbove 19 (by decide) (by decide)
          omega
        have beforeReal : state.1.machine.nr 57 ≠ rootBuffers.buffer.nr 20 := by
          rw [stateDescriptor]
          have bound := mountedBufferAbove 20 (by decide) (by decide)
          omega
        exact (rootLow _ low (Or.inl beforeMeta) (Or.inl beforeUpdate) beforeReal).2.trans stateTolerance
      · rw [rootControls 58 (by decide)]
        have rootEnd := publicArena.rootReserved 17 (by decide) (by decide)
        simp only [bernsteinRootInputEnd,show (17 : ℕ) ≤ 18 by decide,if_true] at rootEnd
        have bound := bufferAbove 17 (by decide) (by decide)
        omega
    · exact savedAtEntry
    · exact BernsteinRootBufferFrame.refl _ _
    · intro j lower upper
      rw [savedAtEntry_buffer,rootBufferAddresses j lower (by omega)]
      exact mountedBufferAbove j lower upper
    · exact rootReservation
  have rootCallbackEnd : rootPre.length+
      (schedulerDecompositionCallback rootPre.length gate regs).length ≤ loc.child := by
    rw [schedulerCallback_size,rootPC']
    change loc.dispatch ≤ loc.child
    calc
      loc.dispatch ≤ loc.retire := Nat.le_add_right _ _
      _ ≤ loc.erase := Nat.le_add_right _ _
      _ ≤ loc.birth := Nat.le_add_right _ _
      _ ≤ loc.publish := Nat.le_add_right _ _
      _ ≤ loc.child := Nat.le_add_right _ _
  have rootTail : ∀ i < rootTicks, rootVisit.index < i →
      let q := (step^[i] state).1
      q.machine.pc ∉ «protected» ∧ q ∉ schedulerDrawStates program := by
    intro i bound after
    dsimp only
    let elapsed := i-rootVisit.index
    have moved : step^[i] state = step^[elapsed] (step^[rootVisit.index] state) := by
      conv_lhs =>
        rw [show i = elapsed+rootVisit.index from (Nat.sub_add_cancel after.le).symm,Function.iterate_add_apply]
    have during : elapsed < callbackTicks := by
      have endAt : rootTicks-rootVisit.index = callbackTicks := by omega
      change i-rootVisit.index < callbackTicks
      rw [← endAt]
      exact Nat.sub_lt_sub_right after.le bound
    obtain ⟨_,below,noDraw,strict⟩ := callbackFacts.2 elapsed during
    have afterEntry := strict (Nat.sub_pos_of_lt after)
    rw [rootPC'] at afterEntry
    rw [moved]
    refine ⟨?_,noDraw⟩
    intro hit
    simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false] at hit
    have beforeChild := below.trans_le rootCallbackEnd
    exact hit.elim (ne_of_gt afterEntry) (fun h => h.elim (ne_of_lt beforeChild)
      (ne_of_lt (beforeChild.trans_le childBeforeResume)))
  have pauseProtected {q : InteractionState} (hit : q ∈ schedulerPauseEvent coord loc.child) :
      q.machine.pc ∈ «protected» := by
    change q.machine.pc = coord ∨ q.machine.pc = loc.child at hit
    simp only [«protected»,List.mem_cons,List.not_mem_nil,or_false]
    exact hit.elim Or.inl (fun child => Or.inr (Or.inl child))
  have noOther : ∀ i < rootTicks, i ≠ rootVisit.index →
      (step^[i] state).1 ∉ schedulerPauseEvent coord loc.child := by
    intro i bound other pause
    by_cases after : rootVisit.index < i
    · exact (rootTail i bound after).1 (pauseProtected pause)
    · by_cases beforeMount : i < mountTicks
      · have atResume := (rootMount i beforeMount (Or.inl pause)).1
        change (step^[i] state).1.machine.pc = coord ∨ (step^[i] state).1.machine.pc = loc.child at pause
        rw [atResume] at pause
        exact pause.elim (ne_of_gt (rootBeforeChild.trans resumeStrict)) (ne_of_gt resumeStrict)
      · have beforeCallback : i < rootVisit.index := lt_of_le_of_ne (Nat.le_of_not_gt after) other
        have scope := rootVisit.nativeWindow i (Nat.le_of_not_gt beforeMount) beforeCallback
        rw [rootLeadLength] at scope
        change (step^[i] state).1.machine.pc = coord ∨ (step^[i] state).1.machine.pc = loc.child at pause
        have beforeRoot := scope.2.trans_le rootNativeEnd
        exact pause.elim (ne_of_lt beforeRoot) (ne_of_lt (beforeRoot.trans_le rootBeforeChild.le))
  have rootOnly : ∀ i < rootTicks,
      let q := (step^[i] state).1
      (q ∈ schedulerPauseEvent coord loc.child ∨ q ∈ schedulerDrawStates program ∨
        q ∈ schedulerLiveEntry slots loc.resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = root := by
    intro i bound
    dsimp only
    intro event
    have rootValue (same : (step^[i] state).1.machine.nr 1 = 1) : schedulerActiveSlot slots (step^[i] state).1 = root := by
      apply Fin.ext
      simp only [schedulerActiveSlot,same,dif_pos (Nat.lt_succ_of_le rootSlot)]
      rfl
    by_cases early : i < mountTicks
    · exact rootValue (rootMount i early event).2
    · by_cases native : i ≤ rootVisit.index
      · rcases lt_or_eq_of_le native with before|rfl
        · exact rootValue (rootVisit.toSchedulerPrivateVisit.context_of_layout rootProgram rootVisit.mountedSlot
            i (Nat.le_of_not_gt early) before)
        · exact rootValue rootVisit.callbackSlot
      · have after : rootVisit.index < i := Nat.lt_of_not_ge native
        obtain ⟨away,noDraw⟩ := rootTail i bound after
        rcases event with pause|more
        · exact (away (pauseProtected pause)).elim
        rcases more with draw|resumed
        · exact (noDraw draw).elim
        · have hit := List.mem_cons_of_mem coord (List.mem_cons_of_mem loc.child
            (List.mem_singleton.mpr resumed.2.2.1))
          exact (away hit).elim
  have rootCounter : ∀ seen, unreadActivationTapes full seen = state.2 →
      let advance q x := onlineStep program n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates program) (schedulerActiveSlot slots) advance full
      count^[rootTicks] (state.1,seen) = (rootState.1,Function.update seen root
        (seen root+(nextRoot.history.2.2.length-old.publication.root.history.2.2.length))) := by
    intro seen agrees
    simpa only [root,bernsteinRootSlot,rootState,nextRoot,nativeAt,startNative,step] using rootReceipt full seen agrees
  have tracedRoot : BernsteinRootRunTrace program slots coord loc.child loc.resume n m T rootTicks ε G S full
      state.1 state.2 root old.publication.root.history nextRoot.history := by
    refine ⟨rootVisit.index,callbackInside,rootVisit.callbackPC,?_,noOther,rootOnly,?_,rootCounter⟩
    · simpa [root,bernsteinRootSlot] using rootVisit.callbackSlot
    · intro i hi after resumed
      have resumePCAt : (step^[i] state).1.machine.pc = loc.resume := resumed.2.2.1
      exact (rootTail i hi after).1 (List.mem_cons_of_mem coord (List.mem_cons_of_mem loc.child
        (List.mem_singleton.mpr resumePCAt)))
  have nextOrdinal : childYieldCount nextRoot.history = childYieldCount old.publication.root.history+1 := by
    rw [(sourceYield_history native).1,(sourceYield_history yieldedRoot).1,
      nativeReported,List.length_append,List.length_singleton]
  have nextTranscript : ∀ i < nextRoot.history.2.2.length, full root i = replayTape nextRoot.history i :=
    (sourceYield_history yieldedRoot).2
  have rootReads : nextRoot.history.2.2 = nativeAt.history.2.2 := by
    have resumedNative : startNative =
        interaction decomposer n m 0 T φ G false rootStrategy (full root) (native.tick+1) :=
      native.resume _ rootReply
    have nativeIdentity : nativeAt =
        interaction decomposer n m 0 T φ G false rootStrategy (full root) yieldedRoot.tick := by
      rw [yieldedTime]
      change (onlineStep decomposer n m 0 T φ G false rootStrategy (full root))^[nativeTicks] startNative = _
      simp only [resumedNative,interaction,Function.iterate_add_apply]
    obtain ⟨on,live,fetch⟩ := yieldedRoot.live
    exact (pausedYield_visible_frame (b := 0) (dec := false) (ω := full root) (ε := φ) (G := G)
      (s := nativeAt) (by rw [nativeIdentity]; exact on) (by rw [nativeIdentity]; exact live)
      (by rw [nativeIdentity]; exact fetch)).2.2.2.2
  have moreRootDraws : old.publication.root.history.2.2.length ≤ nextRoot.history.2.2.length := by
    have earlier := (resumeYield_no_charge n m 0 T false old.publication.root state.1.message).2.2.1
    have played := bernstein_history_prefix decomposer n m T φ G rootStrategy (full root) startNative
      (Nat.zero_le nativeTicks)
    change startNative.history.2.2 <+: nativeAt.history.2.2 at played
    calc
      old.publication.root.history.2.2.length = startNative.history.2.2.length :=
        (congrArg List.length earlier).symm
      _ ≤ nativeAt.history.2.2.length := played.length_le
      _ = nextRoot.history.2.2.length := (congrArg List.length rootReads).symm
  have rootObserved : BernsteinPublicObservations program slots coord loc.child loc.resume n m T ε G S full
      rootState.1 readyRoot.pieces rootState.2 root nextRoot.history := by
    apply publicObservation.advance_root tracedRoot (by simp [root,bernsteinRootSlot]) readyRoot.pieces
      _ (rootControls 59 (by decide)) old.memory.allocation.1 nextOrdinal moreRootDraws nextTranscript
    intro b _
    exact ⟨congrFun samplerSlots b.start.key,congrFun samplerPauses b.start.key⟩
  have gateHistory : ((onlineStep program n m 0 T ε G false S ω)^[2] rootState.1).history.2.2 =
      rootState.1.history.2.2 := gateQuiet.raw_history ω
  have gateRaw := schedulerRouted_of_no_draw slots program n m T ε G S rootState.1 rootState.2 ω 2 gateHistory
  have gateIdentity : BernsteinLedgerPublicationMatch readyRoot.pieces entered.pieces := by
    constructor
    · rfl
    · intro b member
      exact ⟨congrFun enteredSlots b.start.key,congrFun enteredPaused b.start.key⟩
  have rootFloor : rootState.1.machine.nr 56 = state.1.machine.nr 56 :=
    readyRoot.cursor.offset
  have passFloor := enteredFrame.offset.trans rootFloor
  have passMetadata := enteredFrame.metadata.trans (rootControls 57 (by decide))
  have passCells := schedulerRootGate_memory rootFloor rootAboveOutput
    (by omega : 0 < rootBuffers.buffer.nr 19) (by omega : 0 < rootBuffers.buffer.nr 20)
    rootLow enteredFrame.arrays
  have passDescriptor (b : PieceBatch) (member : b ∈ old.publication.samplers) (i : ℕ) (bound : i < 9) :
      passState.1.machine.nm (metadataHead (atContext state.1.machine (old.publication.ledger.slot b.start.key))+i) =
        state.1.machine.nm (metadataHead (atContext state.1.machine (old.publication.ledger.slot b.start.key))+i) := by
    let slot := old.publication.ledger.slot b.start.key
    let addr := metadataHead (atContext state.1.machine slot)+i
    have allocated := old.publication.ledger.allocated b member
    have fits : slot < 2^bits := by
      rw [← stateBits]
      exact allocated.2.trans_le old.publication.ledger.nextFits
    have afterRoot : metadataHead (atContext state.1.machine 1)+9 ≤ addr := by
      have two : 2 ≤ slot := allocated.1
      simp only [addr,metadataHead,atContext,Function.update_self,
        Function.update_of_ne (by decide : 57 ≠ 1)]
      omega
    obtain ⟨natural,below⟩ := childInputMetadata b member
    change metadataHead (atContext state.1.machine slot)+9 ≤ _ at natural below
    have real := (descriptorEnd slot fits).trans (mountedBufferAbove 20 (by decide) (by decide))
    exact (passCells addr (by dsimp [addr]; omega) (by omega) (Or.inr afterRoot)
      (Or.inl (by dsimp [addr]; omega)) (by dsimp [addr]; omega)).1
  have observedInPass : ObserveLater passState.1 entered.pieces passState.2 := by
    have quiet : BernsteinQuiet program slots n m T ε G S rootState 2 «protected» := by
      exact ⟨gateQuiet.noread,fun i bound inside => gateQuiet.avoid i bound (List.mem_cons_of_mem _ inside)⟩
    refine ⟨rootObserved.advance_publication entered.pieces gateIdentity enteredFrame.allocation quiet,?_,?_⟩
    · intro b member
      have prior : b ∈ old.publication.samplers := member
      obtain ⟨slot,paused⟩ := gateIdentity.parked b prior
      apply (publicGeometry b prior).transport_ranges (lower := publicArena.lower b.start.key)
        prior member (slot.trans (congrFun samplerSlots b.start.key))
        (paused.trans (congrFun samplerPauses b.start.key)) stateFloor passFloor passMetadata
        (by rw [enteredFrame.inputCursor,rootControls 58 (by decide)])
        (passDescriptor b prior)
      · exact fun j lower upper => ((publicArena.inside b prior).1 j lower upper).1
      · intro i lower below
        have natural := (publicArena.reservedBefore b prior 19 (by decide) (by decide)).trans lower
        have real := (publicArena.reservedBefore b prior 20 (by decide) (by decide)).trans lower
        rw [← bernsteinRootInputEnd_congr rootToOld (j := 19) (by decide) (by decide)] at natural
        rw [← bernsteinRootInputEnd_congr rootToOld (j := 20) (by decide) (by decide)] at real
        change rootBuffers.buffer.nr 19+4 ≤ i at natural
        change rootBuffers.buffer.nr 20+1 ≤ i at real
        have descriptor := rootInputMetadata 19 (by decide) (by decide)
        exact passCells i below (by omega) (Or.inr (by omega)) (Or.inr natural) (by omega)
    · have cursorAdvanced : state.1.machine.nr 58 ≤ passState.1.machine.nr 58 := by
        rw [enteredFrame.inputCursor,rootControls 58 (by decide)]
      have transported := publicArena.retain cursorAdvanced (by
        intro b member
        have prior : b ∈ old.publication.samplers := member
        obtain ⟨slot,_⟩ := gateIdentity.parked b prior
        refine ⟨b,prior,rfl,slot.trans (congrFun samplerSlots b.start.key),rfl,?_⟩
        apply old.publication.ledger.retained_input_registers b b prior member
          (slot.trans (congrFun samplerSlots b.start.key))
          (enteredFrame.metadata.trans (rootControls 57 (by decide)))
        exact passDescriptor b prior)
      exact ⟨transported.rebind_root_ranges
        (fun j lo hi => (rootBufferAddresses j lo hi).trans (rootToOld j lo hi))⟩
  have packedInRoot : 3*rootState.1.machine.nm 0 < 8*2^bits := by
    have count : rootState.1.machine.nm 0 ≤ limit*maxBirth := readyRoot.pieces.ledger.count_le limit maxBirth
      (readyRoot.pieces.rows_bound limit maxBirth rootMemory.allocation.2 rootArchive.forget_authority.output_rows)
    exact (Nat.mul_le_mul_left 3 (count.trans (Nat.le_succ _))).trans_lt packed
  have keepInPass : Keep passState.1 passState.2 := by
    change passState =
      ((onlineStep program n m 0 T ε G false S ω)^[2] rootState.1,rootState.2) at gateRaw
    have frameRaw : SchedulerAdministrativeFrame rootState.1.machine passState.1.machine := enteredFrame
    rw [gateRaw] at frameRaw
    refine ⟨?_,rfl,calibrationAfterGate⟩
    rw [gateRaw]
    apply commonParked.advance_admin packedInRoot gateHistory frameRaw
    intro i bound
    dsimp only
    intro hit
    have prefixHistory := bernstein_no_draw_prefix program n m T ε G S ω rootState.1 gateHistory i bound.le
    have agrees := schedulerRouted_of_no_draw slots program n m T ε G S rootState.1 rootState.2 ω i prefixHistory
    change step^[i] rootState =
      ((onlineStep program n m 0 T ε G false S ω)^[i] rootState.1,rootState.2) at agrees
    apply False.elim (gateQuiet.avoid i bound ?_)
    change (step^[i] rootState).1.machine.pc ∈ publicationProtected
    rw [agrees]
    change ((onlineStep program n m 0 T ε G false S ω)^[i] rootState.1).machine.pc ∈ publicationProtected
    rw [hit]
    exact List.mem_cons_self
  have keepAdmin : ∀ q unread ticks, Keep q unread → 3*q.machine.nm 0 < 8*2^bits →
      let r := (onlineStep program n m 0 T ε G false S ω)^[ticks] q
      r.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine r.machine →
      (∀ i < ticks, pieceEntry+1 ≤ ((onlineStep program n m 0 T ε G false S ω)^[i] q).machine.pc) →
      Keep r unread := by
    intro q unread ticks before space r noDraw frame window
    refine ⟨before.1.advance_admin space noDraw frame (fun i bound atEntry => ?_),before.2.1,?_⟩
    · have lower := window i bound
      omega
    · exact BernsteinReplayCalibrated.advance before.2.2 frame.calibration
  have observeAdminLater : ∀ q unread ticks {before after : List PieceBatch}
      (oldLedger : SchedulerLiveLedger regs before q.machine),
      let t := (onlineStep program n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerLiveLedger regs after t.machine,
      ObserveLater q oldLedger unread → 3*q.machine.nm 0 < 8*2^bits →
      q.machine.nr 2 = bits → q.machine.nr 56 = floor → q.machine.nr 57 = 8*2^bits →
      t.history.2.2 = q.history.2.2 → SchedulerAdministrativeFrame q.machine t.machine →
      (∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = oldLedger.slot b.start.key ∧
        next.paused b.start.key = oldLedger.paused b.start.key) →
      (∀ i < ticks, let pc := ((onlineStep program n m 0 T ε G false S ω)^[i] q).machine.pc
        pieceEntry+1 ≤ pc ∧ pc ∉ «protected») → ObserveLater t next unread := by
    intro q unread ticks before after oldLedger t next known packedNow width offset descriptor draws frame survive window
    have rootAbove : 18*2^bits ≤ savedRoot.buffer.nr 17 := by
      rw [rootBufferAddresses 17 (by decide) (by decide)]
      exact mountedBufferAbove 17 (by decide) (by decide)
    obtain ⟨geometry,arena⟩ :=
      samplerMemory_administrative rfl width offset descriptor packedNow rootAbove frame known.2.1 known.2.2 survive
    exact ⟨BernsteinPublicObservations.administrative known.1 ω rfl draws frame.allocation.symm.le
      survive (fun i bound => (window i bound).2),geometry,arena⟩
  let baseRecords := (old.charge.accounts.map ChildWorkAccount.records).sum
  let baseWork := (old.charge.accounts.map ChildWorkAccount.work).sum
  let oldRows := (old.publication.root.outputs.map fun frame => frame.H.length).sum
  let inputBase := 18*2^bits+childInputCells n G.length+4*(oldRows-baseRecords)
  have established : baseRecords ≤ oldRows := by
    apply old.charge.records.trans
    dsimp only [oldRows]
    cases old.publication.root.outputs <;> simp
  have reportRecords : frameRecordCount edits = sourceFrame.H.length :=
    installedBoundary_pieceEditRecords_sum_of_decode (show decodeEdits sourceFrame.H.length sourceFrame.H = some edits from
      by simpa only [sourceFrameShape] using rootDecoded)
  have totalRows : oldRows+frameRecordCount edits ≤ maxBirth := by
    have frames : nextRoot.outputs.length ≤ T+1 := by
      rw [nativeReported,List.length_append,List.length_singleton,old.publication.rootCount]
      omega
    have bound := yieldedRoot.arena_rows sourceGood rootUnitPrefix dense mTwo hK horizon frames
    rw [nativeReported,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,← reportRecords] at bound
    simpa only [oldRows,maxBirth,max_eq_right mTwo,exponent,kappa] using bound
  have width : m < 2^bits := (installedBoundary_capacity_lt_two_pow_bits m).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_mul_of_pos_left _ (by omega)))
  have passAllocation : passState.1.machine.nr 59 = state.1.machine.nr 59 :=
    enteredFrame.allocation.trans (rootControls 59 (by decide))
  let chargedAtEntry : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase 0 0
      passState.1.machine := by
    constructor
    · exact ⟨old.charge.sampler_frame_start,old.accountSlots.trans passAllocation.symm⟩
    · rw [enteredFrame.inputCursor,rootControls 58 (by decide)]
      change state.1.machine.nr 58 ≤ 18*2^bits+childInputCells n G.length+4*(oldRows-baseRecords)+4*(baseRecords+0)
      change state.1.machine.nr 58 ≤ 18*2^bits+childInputCells n G.length+4*oldRows at publicCredit
      omega
  have lifetimeAtEntry : Lifetime entered.pieces chargedAtEntry.charge.charge.accounts := by
    apply BernsteinLifetimeAccounts.transport publicLifetime
    · intro b hb
      have prior : b ∈ old.publication.samplers := hb
      obtain ⟨slot,paused⟩ := gateIdentity.parked b prior
      exact ⟨prior,slot.trans (congrFun samplerSlots b.start.key),paused.trans (congrFun samplerPauses b.start.key)⟩
    · intro b hb
      have prior : b ∈ old.publication.samplers := hb
      obtain ⟨slot,_⟩ := gateIdentity.parked b prior
      change old.charge.accounts[passState.1.machine.nr 59-1-entered.pieces.slot b.start.key]? = _
      rw [slot,congrFun samplerSlots b.start.key,passAllocation]
  have replayRun := bernstein59_execute_later_frame (authority := authority) program
    scanPre scanPost replayPre replayPost retirePre retirePost regs gatePre.length erasePre.length birthPre.length
    nextRoot.machine.pc bits floor slots limit n m T strength maxBirth birthRate eraseRate ε η samplerBounds
    G sourceFrame.H S ω edits old.publication.samplers passState.1 passState.2 rootState.1.machine
    baseRecords baseWork inputBase scanShape retireShape replayShape (pieceEntry+1) scanAbove retireAbove replayAbove
    «protected» protection rootFits (by simpa only [sourceFrameShape] using rootDecoded) enteredEdits entered enteredArchive
    enteredMemory allocationInPass Keep keepInPass keepAdmin ObserveLater observedInPass observeAdminLater Lifetime
    (by
      intro before after q t old next entries unchanged retained linked
      exact BernsteinLifetimeAccounts.transport linked retained (fun b hb => by rw [unchanged,(retained b hb).2.1]))
    chargedAtEntry lifetimeAtEntry
    (by rfl) packed (fun _ _ parked => parked.1.arena_registers)
  have replayed := replayRun (by
    intro scan key parents edges rest q unread records spent cursor member logical archive memory kept observed
      allocation survives recordBound charged linked
    -- The same native birth runner used by the first frame is valid after initialization.
    have validBirth := logical.create_valid survives enteredRelated (by rwa [sourceGraph] at enteredDecomposition)
    have room : q.machine.nr 59 < limit := by
      rw [List.countP_cons_of_pos (p := PieceEdit.creates) (by rfl), ← Nat.add_assoc] at allocation
      exact Nat.lt_of_succ_le ((Nat.succ_le_succ (Nat.le_add_right _ _)).trans allocation)
    have arrayRoom : q.machine.nr 58+childInputCells parents.length edges.length ≤ floor := by
      apply bernsteinBirth_array_room (established := oldRows) (consumed := records) (ceiling := maxBirth)
        dense cap width rootFits _ _ widthRoom
      · have bounds := charged.inputCursor
        dsimp [inputBase] at bounds
        omega
      · simpa only [pieceEditRecords,Nat.add_assoc] using
          (Nat.add_le_add_left recordBound oldRows).trans totalRows
    have rowFit : edges.length ≤ maxBirth := by
      have bounds := recordBound.trans ((Nat.le_add_left _ _).trans totalRows)
      simp only [pieceEditRecords] at bounds
      omega
    obtain ⟨birthTime,⟨saved⟩⟩ := kept.1
    have branch := (schedulerReplay_live_unmarked cursor key (Or.inr ⟨parents,edges,rfl⟩)
      (congrArg FrameScanState.ranks logical.identity) survives).2
    have beforeHeader : ∀ pc ∈ publicationProtected, pc < replayPre.length ∨
        replayPre.length+(schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).length ≤ pc := by
      intro pc member
      rcases List.mem_cons.mp member with rfl|other
      · exact Or.inl (by omega)
      · exact protection.replay pc other
    have beforeLaunch : ∀ pc ∈ publicationProtected, pc < birthPre.length ∨
        birthPre.length+(schedulerBirthLaunchCode birthPre.length pieceEntry regs).length ≤ pc := by
      intro pc member
      simp only [publicationProtected,«protected»,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl
      · exact Or.inl (by omega)
      · exact Or.inl birthAfterRoot
      · exact Or.inr (by simpa only [birthEnds] using birthBeforeCallbacks.1)
      · exact Or.inr (by simpa only [birthEnds] using birthBeforeCallbacks.2)
    have header := bernsteinReplay_birthHeader_quiet replayPre replayPost gatePre.length erasePre.length birthPre.length
      nextRoot.machine.pc bits 1 floor slots n m T ε G S ω sourceFrame.H key parents edges rest q unread publicationProtected
      cursor.cursor cursor.cursor.running branch arrayRoom beforeHeader
    dsimp only at header
    rw [← replayShape] at header
    have physical := schedulerRouted_of_no_draw slots program n m T ε G S q unread ω (4*bits+48)
      (header.1.raw_history ω)
    change (bernsteinRoutedStep slots program n m T ε G S)^[4*bits+48] (q,unread) = _ at physical
    have covered := bernsteinInitializedScheduler_register_cover C K samplingK d decomposer
    have supported := bernsteinRouted_registers_supported program regs slots n m T ε G S full covered (4*bits+48+birthTime) 0
    rw [Function.iterate_add_apply,saved.reach.position,physical] at supported
    have mounted := bernstein59_prepare_installed_birth program replayPre replayPost birthPre birthPost regs
      gatePre.length erasePre.length pieceEntry nextRoot.machine.pc bits floor slots n m T limit ε G sourceFrame.H S ω
      key parents edges rest q unread publicationProtected replayShape launchShape cursor.cursor cursor.cursor.running branch
      arrayRoom memory room kept.2.2.1 saved.parameters.registers.logStride beforeHeader beforeLaunch
      (by rw [physical]; exact supported) seed
    let rate := ⌈nativeRate*logCapacity m^88*ε⁻¹^4⌉₊
    have actual := bernstein59_birth_on_fresh_tape childLead childTail parkPre parkPost replayPre replayPost birthPre birthPost
      regs (rootCallback := coord) (callback := loc.child) (resume := loc.resume) (gate := gatePre.length)
      (erase := erasePre.length) (slots := slots) (n := n) (m := m) (T := T) (K := samplingK)
      (confidence := confidence) (ε := ε) (G := G) (S := S) (ω := ω) (full := full) (unread := unread)
      (time := birthTime) cursor logical memory survives nonnegative tracked seed arrayRoom room tapeRoom widthRoom
      rowFit validBirth.1 validBirth.2 rate
    dsimp only [bernstein59BirthSpec] at actual
    rw [← childProgram,childEntry] at actual
    have initFee := samplingCost parents.length edges.length (max_le twoFits rowFit)
    obtain ⟨ticks,next,stored,mem,sameOut,sameGraph,work,issued,arrays,cost,selected,ordinal,retained,count,
      ⟨visit⟩,seen,others,storedInput⟩ :=
      actual kept.2.2.1 saved.parameters.registers.logStride kept.2.2.2.1 saved.parameters.tolerance packed
        saved.parameters.registers.descriptor saved.parameters.inputBase archive samplerPositive initFee replayShape
        launchShape parkShape parkPC parkPast supported
        ((schedulerBirthHeader_calibration (ω := ω) replayShape cursor.cursor branch arrayRoom).samplerStrength.trans
           kept.2.2.2.2)
        saved.reach (by
          refine ⟨mounted.1.noread,?_⟩
          intro i within
          dsimp only
          intro found
          exact mounted.1.avoid i within
            ((List.mem_singleton.mp found).symm ▸ List.mem_cons_self))
        clean childGood
    have preservedRoot := Bernstein59ParkedAt.advance_child saved ⟨ticks+birthTime,seen⟩ rfl packed
      memory.allocation.1 (by have := memory.limitFits; rw [cursor.cursor.width] at this; omega) arrays
      (next.cursor.offset.trans cursor.cursor.offset.symm)
    have rootTape : (step^[ticks] (q,unread)).2 root = passState.2 root := by
      apply (others root ?_).trans kept.2.1
      change 1 ≠ q.machine.nr 59
      have reserved := memory.allocation.1
      omega
    obtain ⟨⟨known,parkedRoot⟩,geometry,⟨arena⟩⟩ := observed
    let slot : Fin (slots+1) := ⟨q.machine.nr 59,room.trans_le tapeRoom⟩
    have returns : loc.child < (step^[ticks] (q,unread)).1.machine.pc := by
      rw [next.cursor.pc,replayPC]
      have order : loc.prepass ≤ loc.replay := by dsimp [loc,schedulerCoordinatorLocations]; omega
      exact callbackBeforeScan.2.1.trans_le order
    have performed : visit.index < ticks := by
      by_contra! atEnd
      have equal := Nat.le_antisymm visit.beforeReturn atEnd
      have hit := visit.callbackPC
      rw [equal] at hit
      exact (ne_of_gt returns) hit
    have setup : BernsteinQuiet program slots n m T ε G S (q,unread)
        (4*bits+48+(((regs.length+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents.length+26*edges.length+43))))
        «protected» := by
      refine ⟨mounted.1.noread,?_⟩
      intro i bound
      dsimp only
      intro hit
      exact mounted.1.avoid i bound (List.mem_cons_of_mem pieceEntry hit)
    have nativeContext := installedSampler_context childProgram childEntry visit.toSchedulerPrivateVisit visit.mountedSlot
    have visitScope := SchedulerChildVisit.monitorScope slot visit setup rootBeforeChild
      nativeBeforeResume callbackEnd.le returns nativeContext
    have before : ∀ b ∈ (advanceFrameReplay scan (.create key parents edges)).batches,
        b = initialPieceBatch (newPiece key parents edges) ∨ b ∈ scan.batches := by
      have rank : scan.ranks key = 0 := by
        rw [congrArg FrameScanState.ranks logical.identity,lastRemovalRank_eq_zero]
        simpa using survives
      intro b hb
      simpa [advanceFrameReplay,advancePieceBatches,rank,or_comm] using hb
    have chosenKey (b : PieceBatch) (hb : b ∈ (advanceFrameReplay scan (.create key parents edges)).batches)
        (chosen : next.pieces.slot b.start.key = slot.val) : b.start.key = key := by
      rcases before b hb with rfl|prior
      · rfl
      · by_contra different
        have older := (cursor.pieces.allocated b prior).2
        rw [(retained b.start.key different).1] at chosen
        exact (Nat.ne_of_lt older) chosen
    have children : ∃ continued : BernsteinLedgerObservation program slots coord loc.child loc.resume n m T ε G S full
        (step^[ticks] (q,unread)).1 next.pieces (step^[ticks] (q,unread)).2,
        continued.time = ticks+known.time := by
      refine bernstein59_observe_birth known slot rfl visit setup nativeBeforeRoot nativeBeforeChild
        rootBeforeChild nativeBeforeResume callbackEnd.le performed returns nativeContext next.pieces issued ?_ ?_ ?_ ?_
      · intro b hb different
        rcases before b hb with rfl|prior
        · exact (different selected).elim
        · have keyNe := logical.create_fresh b prior
          exact ⟨b,prior,(retained b.start.key keyNe).1,congrArg InteractionState.history (retained b.start.key keyNe).2⟩
      · intro b hb chosen
        have trace := stored.native_transcript b hb slot chosen
        rw [trace.1,chosenKey b hb chosen]
        exact ordinal
      · intro b hb chosen
        exact (stored.native_transcript b hb slot chosen).2
      · intro b hb chosen
        rw [chosenKey b hb chosen]
        exact count full _ (bernsteinMonitor_reached (decomposition := coord) (piece := loc.child) known.position.reached).2
    have observerNext : ObserveLater (step^[ticks] (q,unread)).1 next.pieces (step^[ticks] (q,unread)).2 := by
      obtain ⟨continued,clock⟩ := children
      have other : root ≠ slot := by
        intro eq
        have value := congrArg Fin.val eq
        have space := memory.allocation.1
        change 1 = q.machine.nr 59 at value
        omega
      have stays := parkedRoot.advance_other known.position (ticks := ticks) (by
        intro i duration
        dsimp only
        intro event slotEq
        have selectedAt := visitScope.1 i duration (event.elim Or.inl (fun draw => Or.inr (Or.inl draw)))
        exact other (slotEq.symm.trans selectedAt)) (by
        intro i within here
        exact visitScope.2 i within here.2.2.1)
      have childFits : q.machine.nr 59 < 2^bits := by
        have fits := memory.limitFits
        rw [cursor.cursor.width] at fits
        omega
      have rootAbove : 18*2^bits ≤ savedRoot.buffer.nr 17 := by
        rw [rootBufferAddresses 17 (by decide) (by decide)]
        exact mountedBufferAbove 17 (by decide) (by decide)
      have retainedMemory (b : PieceBatch) (previous : b ∈ scan.batches)
          (member : b ∈ (advanceFrameReplay scan (.create key parents edges)).batches) :=
        samplerInput_retained_at_birth (next := next.pieces) (geometry b previous) arena previous member
          (retained b.start.key (logical.create_fresh b previous)).1
          (retained b.start.key (logical.create_fresh b previous)).2
          cursor.cursor.width saved.parameters.registers.descriptor
          (next.cursor.offset.trans cursor.cursor.offset.symm) childFits
          (by rw [cursor.cursor.offset]; exact (Nat.le_add_right _ _).trans arrayRoom)
          saved.parameters.inputBase rootAbove packed arrays
      refine ⟨⟨continued,clock.symm ▸ stays⟩,?_,?_⟩
      · intro b hb
        rcases before b hb with rfl|prior
        · exact samplerInput_of_birth storedInput saved.parameters.inputBase arrayRoom arrays.base.ge
        · exact (retainedMemory b prior hb).1
      · refine ⟨arena.append_birth (initialPieceBatch (newPiece key parents edges)) ?_ ?_ selected ?_ ?_ ?_ ?_⟩
        · rw [arrays.base]
          omega
        · rwa [arrays.base]
        · rw [arrays.base]
          exact storedInput.block.arrays
        · have rank : scan.ranks key = 0 := by
            rw [congrArg FrameScanState.ranks logical.identity,lastRemovalRank_eq_zero]
            simpa using survives
          simp [advanceFrameReplay,advancePieceBatches,rank]
        · exact storedInput.block.labelEnd.trans arrays.base.ge
        · intro b hb different
          rcases before b hb with rfl|prior
          · exact (different rfl).elim
          · exact ⟨b,prior,rfl,(retained b.start.key different).1,rfl,(retainedMemory b prior hb).2⟩
    let atBirth := charged.charge.birth cost
    let chargedNext : BernsteinReplayAccount birthRate eraseRate baseRecords baseWork inputBase
        (records+pieceEditRecords (.create key parents edges)) (spent+ticks) (step^[ticks] (q,unread)).1.machine :=
      ⟨⟨atBirth.charge,atBirth.slots.trans issued.symm⟩,(charged.birth arrays issued cost).inputCursor⟩
    have linkedNext : Lifetime next.pieces chargedNext.charge.charge.accounts := by
      intro b hb actual accepted
      rcases before b hb with rfl|prior
      · refine ⟨⟨pieceEditRecords (.create key parents edges),0,ticks,0⟩,?_,?_⟩
        · change (⟨pieceEditRecords (.create key parents edges),0,ticks,0⟩ ::
              charged.charge.charge.accounts)[(step^[ticks] (q,unread)).1.machine.nr 59-1-next.pieces.slot key]? = _
          rw [issued,selected]
          simp
        · exact BernsteinLifetimeCost.at_birth actual ordinal
      · have different := logical.create_fresh b prior
        obtain ⟨slotKept,paused⟩ := retained b.start.key different
        have allocated := (cursor.pieces.allocated b prior).2
        have shift : (step^[ticks] (q,unread)).1.machine.nr 59-1-next.pieces.slot b.start.key =
            (q.machine.nr 59-1-cursor.pieces.slot b.start.key)+1 := by rw [issued,slotKept]; omega
        change ∃ account, (⟨pieceEditRecords (.create key parents edges),0,ticks,0⟩ ::
            charged.charge.charge.accounts)[(step^[ticks] (q,unread)).1.machine.nr 59-1-next.pieces.slot b.start.key]? =
            some account ∧ Nonempty (BernsteinLifetimeCost actual callbackRate account)
        rw [shift,List.getElem?_cons_succ]
        revert actual accepted
        rw [slotKept,paused]
        exact linked b prior
    exact ⟨⟨ticks,next,stored,mem,sameOut,sameGraph,work,by
      change (step^[ticks] (q,unread)).1.machine.nr 59 = q.machine.nr 59+1
      exact issued,
      ⟨preservedRoot,rootTape,kept.2.2.advance arrays.calibration⟩,chargedNext,linkedNext,observerNext⟩⟩) (by
    intro scan key id rest q unread records spent cursor member logical archive memory kept observed
      allocation survives charged linked
    obtain ⟨⟨known,parkedRoot⟩,geometry,⟨arena⟩⟩ := observed
    obtain ⟨batch,memberBatch,sameKey,present⟩ := logical.erase_present survives
    obtain ⟨fit,liveSampler,_,authorityAt⟩ := archive batch memberBatch
    let slot : Fin (slots+1) := ⟨cursor.pieces.slot batch.start.key,fit⟩
    have alive := cursor.pieces.allocated batch memberBatch
    have rootAboveErase : 18*2^bits ≤ savedRoot.buffer.nr 17 := by
      rw [rootBufferAddresses 17 (by decide) (by decide)]
      exact mountedBufferAbove 17 (by decide) (by decide)
    have eraseShape : program = erasePre++schedulerEraseCode erasePre.length resumePre.length regs++erasePost := by
      simpa only [erasePC,resumePC] using eraseLayout
    have trackedHeader : RegistersSupported regs
        (activeChildState ((onlineStep program n m 0 T ε G false S ω)^[4*bits+38] q).machine 0) := by
      obtain ⟨time,⟨before⟩⟩ := kept.1
      have guard : ∀ pc ∈ [pieceEntry], pc < replayPre.length ∨
          replayPre.length+(schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).length ≤ pc := by
        simpa using Or.inl (show pieceEntry < replayPre.length by omega)
      have branch := (schedulerReplay_live_unmarked cursor key (Or.inl ⟨id,rfl⟩)
        (congrArg FrameScanState.ranks logical.identity) survives).2
      have header := bernsteinReplay_eraseHeader_quiet replayPre replayPost gatePre.length erasePre.length birthPre.length
        nextRoot.machine.pc bits 1 floor slots n m T ε G S ω sourceFrame.H key id rest q unread [pieceEntry]
        cursor.cursor cursor.cursor.running branch guard
      dsimp only at header
      rw [← replayShape] at header
      have eq := schedulerRouted_of_no_draw slots program n m T ε G S q unread ω (4*bits+38) (header.1.raw_history ω)
      have covered := bernsteinInitializedScheduler_register_cover C K samplingK d decomposer
      have supported := bernsteinRouted_registers_supported program regs slots n m T ε G S full covered (4*bits+38+time) 0
      change (step^[4*bits+38] (q,unread)) = _ at eq
      rwa [Function.iterate_add_apply,before.reach.position,eq] at supported
    have actualErase := bernstein59_erase_delivered childLead childTail parkPre parkPost replayPre replayPost
      erasePre erasePost resumePre resumePost regs (rootCallback := coord) (callback := loc.child)
      (gate := gatePre.length) (birth := birthPre.length) (dispatchLimit := targets.length)
      (slots := slots) (limit := limit) (n := n) (m := m) (T := T) (strength := strength) (maxBirth := maxBirth)
      (ε := ε) (η := η) (B := samplerBounds) (G := G) (S := S) (ω := ω) (full := full) (unread := unread)
      cursor logical memory cursor.pieces.keys survives
      (by exact_mod_cast strengthPositive)
      (by
        have conductancePositive : 0 < φ :=
          (schedulerConductance_spec (K := (K : ℝ)) (by exact_mod_cast (show 0 < K from hK)) m).1
        change 0 < ε*φ^5/(2*(C : ℝ)^2)
        have cPositive : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
        positivity)
      tracked widthRoom
      kept.2.2.1 (kept.1.arena_registers).2 kept.2.2.2.1
    dsimp only [bernstein59EraseSpec] at actualErase
    rw [← childProgram] at actualErase
    have buffers : ∀ b ∈ scan.batches, b.start.key = key →
        let data := cursor.pieces.buffers b.start.key
        let target := schedulerChildEntry childLead.length child (cursor.pieces.paused b.start.key).machine.pc
        (∃ before after : List ℕ, program = resumePre++(resumeDispatchCode resumePre.length (before++target::after)).map .core++
          resumePost ∧ (∀ addr ∈ before, addr < target) ∧ before.length ≤ targets.length) ∧
        (∃ old, ChildInputArrays data b.start.parent.length b.start.live.length η b.start.live old) ∧
        data.nr 54 = target ∧ data.nr 17+data.nr 21 ≤ data.nr 19 ∧
        ChildArray data.nm (data.nr 19+4) b.start.parent.length b.start.parent ∧
        data.nr 19+4+b.start.parent.length ≤ floor ∧ 3*(limit*maxBirth+1) < data.nr 19 ∧
        (∀ a ∈ scan.batches, 3*(limit*maxBirth+1) < metadataHead (atContext q.machine (cursor.pieces.slot a.start.key)) ∧
          metadataHead (atContext q.machine (cursor.pieces.slot a.start.key))+9 ≤ data.nr 19) ∧
        (∀ j, 17 ≤ j → j ≤ 20 → 3*(limit*maxBirth+1) < data.nr j ∧
          metadataHead (atContext q.machine (cursor.pieces.slot b.start.key))+9 ≤ data.nr j) := by
      intro b hb keyAt
      have layout : program = resumePre++(resumeDispatchCode resumePre.length targets).map .core++resumePost := by
        simpa only [resumePC] using resumeLayout
      obtain ⟨dispatch,input,target,beforeUpdate,labels,labelEnd,space,metadata⟩ :=
        BernsteinSamplerGeometry.erase_inputs geometry b hb (show pieceEntry = entry+schedulerBodyLength decomposer from rfl) layout cursor.cursor.width
          (kept.1.arena_registers).1 packed
      refine ⟨by simpa only [childEntry] using dispatch,input,by simpa only [childEntry] using target,
        beforeUpdate,labels,labelEnd,space,metadata,?_⟩
      intro j lo hi
      have lower : 18*2^bits ≤ arena.lower b.start.key := by
        apply le_trans _ (arena.reservedBefore b hb 17 (by decide) (by decide))
        simp only [bernsteinRootInputEnd,show (17 : ℕ) ≤ 18 by decide,if_true]
        have := rootAboveErase
        omega
      have above := lower.trans ((arena.inside b hb).1 j lo hi).1
      have issuedFit : cursor.pieces.slot b.start.key < 2^bits :=
        ((cursor.pieces.allocated b hb).2.trans_le cursor.pieces.nextFits).trans_le
          (Nat.le_of_eq (congrArg (fun k : ℕ => 2^k) cursor.cursor.width))
      have head : metadataHead (atContext q.machine (cursor.pieces.slot b.start.key))+9 ≤ 18*2^bits := by
        simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),
          (kept.1.arena_registers).1]
        omega
      exact ⟨packed.trans_le (by omega),head.trans above⟩
    have scheduled := (schedulerReplay_live_unmarked cursor key (Or.inl ⟨id,rfl⟩)
      (congrArg FrameScanState.ranks logical.identity) survives).2
    have headerQuiet := bernsteinReplay_eraseHeader_quiet replayPre replayPost gatePre.length erasePre.length birthPre.length
      nextRoot.machine.pc bits 1 floor slots n m T ε G S ω sourceFrame.H key id rest q unread «protected»
      cursor.cursor cursor.cursor.running scheduled protection.replay
    dsimp only at headerQuiet
    rw [← replayShape] at headerQuiet
    have handlerBeforePiece : erasePre.length+
        (schedulerEraseCode erasePre.length resumePre.length regs).length ≤ loc.child := by
      rw [schedulerErase_size,erasePC]
      change loc.birth ≤ loc.child
      exact (show loc.birth ≤ loc.publish from Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have rootBeforeErase : coord < erasePre.length := by
      rw [erasePC]
      exact callbackBeforeRetire.trans_le (show loc.retire ≤ loc.erase from Nat.le_add_right _ _)
    have timing {mount selected : ℕ} (trace : SchedulerEraseMountTrace program bits regs.length erasePre.length
        (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
        resumePre.length n m T mount selected ε G S ω q) := by
      have quiet : BernsteinQuiet program slots n m T ε G S (q,unread) (4*bits+38)
          [coord,loc.child,resumePre.length] := by simpa only [resumePC] using headerQuiet.1
      exact trace.routed quiet rootBeforeErase rootBeforeChild handlerBeforePiece (resumePC.symm ▸ resumeStrict)
    have anchors : ∀ b ∈ scan.batches, b.start.key = key → ∀ chosen : Fin (slots+1),
        chosen.val = cursor.pieces.slot b.start.key →
        ∀ mount, SchedulerEraseMountTrace program bits regs.length erasePre.length
          (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
          resumePre.length n m T mount chosen.val ε G S ω q →
        ∃ time, Bernstein59ResumeAnchor program slots coord loc.child resumePre.length n m T ε G S full
          chosen (cursor.pieces.paused b.start.key).history time
          (schedulerEraseDeliveryTicks bits regs.length) q unread := by
      intro b hb keyAt chosen address mount trace
      obtain ⟨stored,storedAddress,parked⟩ := known.live b hb
      have equalSlot : stored = chosen := Fin.ext (storedAddress.trans address.symm)
      subst stored
      refine ⟨known.time,?_⟩
      rw [resumePC]
      exact parked.resume_anchor known.position (by simpa only [resumePC] using (timing trace).1)
    have eraseArchive : BernsteinSamplerArchive strength maxBirth slots samplerBounds η cursor.pieces unread
        (some (bernsteinSamplerAuthority program slots coord loc.child resumePre.length n m T ε G S full)) := by
      simpa only [resumePC] using archive
    have slotAtKey : cursor.pieces.slot key = slot.val :=
      (congrArg cursor.pieces.slot sameKey).symm
    have rankZero : scan.ranks key = 0 := by
      rw [congrArg FrameScanState.ranks logical.identity,lastRemovalRank_eq_zero]
      simpa using survives
    obtain ⟨ticks,next,archive',memory',sameOut,sameGraph,work,issued,arrays,cost,otherArrays,
      slotsKept,pausedKept,counter,parkedInput,⟨mount,trace,⟨rawVisit⟩⟩⟩ :=
      actualErase eraseArchive replayShape eraseShape parkShape parkPC trackedHeader buffers anchors
    change (step^[ticks] (q,unread)).1.machine.nr 59 = q.machine.nr 59 at issued
    have visit : SchedulerChildVisit program (fun i => (step^[i] (q,unread)).1) mount loc.child
        childLead.length (schedulerChildEntry childLead.length child child.length) slot.val ticks
        (schedulerCallbackEnd parkPre.length replayPre.length regs) := by
      simpa only [slot,sameKey,childEntry] using rawVisit
    have prepared := (timing trace).2
    have mountedQuiet := prepared.1
    have mountDelivery : ∀ i < mount, let stateAt := (step^[i] (q,unread)).1
        stateAt.machine.pc = loc.resume → stateAt.machine.nr 1 = slot.val := by
      simpa only [resumePC,slot,sameKey] using prepared.2
    have returns : loc.child < (step^[ticks] (q,unread)).1.machine.pc := by
      rw [next.cursor.pc,replayPC]
      have later : loc.prepass ≤ loc.replay := by dsimp [loc,schedulerCoordinatorLocations]; omega
      exact callbackBeforeScan.2.1.trans_le later
    have scope := SchedulerChildVisit.monitorScope_with_delivery slot visit mountedQuiet mountDelivery rootBeforeChild
      (by rw [childEntry]; exact nativeBeforeResume)
      callbackEnd.le returns
      (SchedulerPrivateVisit.context_of_layout childProgram visit.toSchedulerPrivateVisit visit.mountedSlot)
    have updated : BernsteinSlotObservation program slots coord loc.child loc.resume n m T ε G S full
        slot (next.pieces.paused batch.start.key).history (ticks+known.time) := by
      have oldSlot := known.live batch memberBatch
      obtain ⟨slot',exactSlot,oldObserved⟩ := oldSlot
      have sameSlot : slot' = slot := Fin.ext exactSlot
      subst slot'
      let changed := {batch with erasedRev := id::batch.erasedRev}
      have memberAfter : changed ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches := by
        exact selected_batch_mem_after_erase rankZero memberBatch sameKey
      have afterward := archive'.native_transcript changed memberAfter slot (by simp [changed,slotsKept,slot])
      have before := archive.native_transcript batch memberBatch slot rfl
      obtain ⟨_,newOutput,_,_,_⟩ := cost
      have nextOrdinal : childYieldCount (next.pieces.paused batch.start.key).history =
          childYieldCount (cursor.pieces.paused batch.start.key).history+1 := by
        have computed := afterward.1
        change childYieldCount (next.pieces.paused batch.start.key).history =
          (next.pieces.paused batch.start.key).outputs.length at computed
        rw [computed,before.1]
        simpa only [sameKey] using newOutput
      have nativeRange : schedulerChildEntry childLead.length child child.length ≤ coord := by
        simp [childEntry,coord,pieceEntry,schedulerChildEntry,schedulerBodyLength]
      have beforeEnd : visit.index < ticks := by
        by_contra! atEnd
        have equal := Nat.le_antisymm visit.beforeReturn atEnd
        have hit := visit.callbackPC
        rw [equal] at hit
        exact (Nat.ne_of_gt returns) hit
      have growth : (cursor.pieces.paused batch.start.key).history.2.2.length ≤
          (next.pieces.paused batch.start.key).history.2.2.length := by
        simpa only [sameKey] using (parkedInput batch memberBatch sameKey).drawPrefix.length_le
      exact oldObserved.after_erase known.position visit mountedQuiet (Or.inr nativeRange)
        (Or.inr (nativeRange.trans rootBeforeChild.le)) rootBeforeChild callbackEnd.le beforeEnd returns
        nextOrdinal growth (by simpa only [changed] using afterward.2)
        (by
          have agrees := (bernsteinMonitor_reached (decomposition := coord) (piece := loc.child)
            known.position.reached).2
          simpa only [sameKey,slot] using counter full _ (by simpa only [sameKey] using fit) agrees)
    have observationAfter : ObserveLater (step^[ticks] (q,unread)).1 next.pieces (step^[ticks] (q,unread)).2 := by
      have notRoot : root ≠ slot := by
        intro equal
        have value := congrArg Fin.val equal
        change 1 = cursor.pieces.slot batch.start.key at value
        omega
      have moved := BernsteinPublicObservations.advance_sampler known parkedRoot notRoot next.pieces
        (by
          intro b hb different
          have away : b.start.key ≠ key := by
            intro atKey
            apply different
            exact (congrFun slotsKept _).trans ((congrArg cursor.pieces.slot atKey).trans slotAtKey)
          have priorMember := prior_batch_after_erase rankZero hb away
          exact ⟨b,priorMember,congrFun slotsKept _,congrArg InteractionState.history (pausedKept _ away)⟩)
        (by
          intro b hb atSlot
          have atKey : b.start.key = key := by
            let changed := {batch with erasedRev := id::batch.erasedRev}
            have changedMember : changed ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches := by
              exact selected_batch_mem_after_erase rankZero memberBatch sameKey
            have collision : next.pieces.slot b.start.key = next.pieces.slot changed.start.key := by
              rw [atSlot,slotsKept]
            have equal := List.inj_on_of_nodup_map next.pieces.slots hb changedMember collision
            rw [equal]
            exact sameKey
          have sameHistory := congrArg (fun k => (next.pieces.paused k).history) (atKey.trans sameKey.symm)
          rw [sameHistory]
          exact updated)
        issued.ge (by rw [issued]; exact alive.2) scope
      have sameFloor := next.cursor.offset.trans cursor.cursor.offset.symm
      have bump : q.machine.nr 58 ≤ (step^[ticks] (q,unread)).1.machine.nr 58 := by
        rw [arrays.base,Nat.add_zero]
      have allBefore (b : PieceBatch) (hb : b ∈ scan.batches) :
          18*2^bits ≤ arena.lower b.start.key := by
        apply le_trans _ (arena.reservedBefore b hb 17 (by decide) (by decide))
        simp only [bernsteinRootInputEnd,show (17 : ℕ) ≤ 18 by decide,if_true]
        have := rootAboveErase
        omega
      have selectedHead : metadataHead (atContext q.machine (cursor.pieces.slot key))+9 ≤ 18*2^bits := by
        have fitWidth : cursor.pieces.slot key < 2^bits := by
          rw [slotAtKey]
          exact (alive.2.trans_le cursor.pieces.nextFits).trans_le
            (Nat.le_of_eq (congrArg (fun k : ℕ => 2^k) cursor.cursor.width))
        simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),
          (kept.1.arena_registers).1]
        omega
      have identify (b : PieceBatch) (hb : b ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches)
          (selected : b.start.key = key) : b = {batch with erasedRev := id::batch.erasedRev} := by
        exact selected_batch_eq_after_erase rankZero cursor.pieces.keys memberBatch sameKey hb selected
      have retained (b : PieceBatch)
          (hb : b ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches) (away : b.start.key ≠ key) :
          BernsteinSamplerInput child pieceEntry bits floor limit maxBirth η next.pieces b ∧
            ∀ j, 17 ≤ j → j ≤ 24 → (next.pieces.buffers b.start.key).nr j = (cursor.pieces.buffers b.start.key).nr j := by
        have prior := prior_batch_after_erase rankZero hb away
        have otherSlot : cursor.pieces.slot b.start.key ≠ cursor.pieces.slot key := by
          intro collision
          have same := List.inj_on_of_nodup_map cursor.pieces.slots prior memberBatch
            (collision.trans (congrArg cursor.pieces.slot sameKey).symm)
          exact away ((congrArg (fun p : PieceBatch => p.start.key) same).trans sameKey)
        have descriptor (i : ℕ) (lo : i < 9) :
            (step^[ticks] (q,unread)).1.machine.nm (metadataHead (atContext q.machine
              (cursor.pieces.slot b.start.key))+i) =
            q.machine.nm (metadataHead (atContext q.machine (cursor.pieces.slot b.start.key))+i) := by
          obtain ⟨space,room⟩ := (buffers batch memberBatch sameKey).2.2.2.2.2.2.2.1 b prior
          have low : (cursor.pieces.buffers key).nr 19+4+batch.start.parent.length ≤ floor := by
            simpa only [sameKey] using (geometry batch memberBatch).labelEnd
          have outside : metadataHead (atContext q.machine (cursor.pieces.slot b.start.key))+i <
                metadataHead (atContext q.machine (cursor.pieces.slot key)) ∨
              metadataHead (atContext q.machine (cursor.pieces.slot key))+9 ≤
                metadataHead (atContext q.machine (cursor.pieces.slot b.start.key))+i := by
            simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1)]
            omega
          let address := metadataHead (atContext q.machine (cursor.pieces.slot b.start.key))+i
          have beforeUpdate : address < (cursor.pieces.buffers key).nr 19 := by
            have bound : address < (cursor.pieces.buffers batch.start.key).nr 19 :=
              (Nat.add_lt_add_left lo _).trans_le room
            exact bound.trans_eq (congrArg (fun k => (cursor.pieces.buffers k).nr 19) sameKey)
          have belowFloor : address < q.machine.nr 56 := by
            have finish : (cursor.pieces.buffers key).nr 19 ≤ floor := by omega
            exact beforeUpdate.trans_le (finish.trans_eq cursor.cursor.offset.symm)
          exact (otherArrays address (space.trans_le (Nat.le_add_right _ _)) belowFloor
            (Or.inl beforeUpdate) outside).1

        have sameSlot := congrFun slotsKept b.start.key
        refine ⟨?_,cursor.pieces.retained_input_registers b b prior hb sameSlot arrays.metadata descriptor⟩
        apply (geometry b prior).transport_region (lower := arena.lower b.start.key) (upper := arena.upper b.start.key)
          prior hb sameSlot (pausedKept b.start.key away) sameFloor arrays.metadata bump descriptor
        · exact fun j lo hi => ((arena.inside b prior).1 j lo hi).1
        · exact fun j lo hi => ((arena.inside b prior).1 j lo hi).2
        · exact arena.labelRoom b prior
        · intro i lo hi
          have base := (allBefore b prior).trans lo
          have below := hi.trans_le (arena.inside b prior).2.2
          exact otherArrays i (packed.trans_le (by omega)) (by rwa [cursor.cursor.offset])
            (by
              simpa only [sameKey] using (arena.outside_other_update b batch prior memberBatch
                (by simpa only [sameKey] using otherSlot) lo hi))
            (Or.inr (selectedHead.trans base))
      have selectedReceipt := parkedInput batch memberBatch sameKey
      refine ⟨moved,?_,?_⟩
      · intro b hb
        by_cases selected : b.start.key = key
        · rw [identify b hb selected]
          have previous := geometry batch memberBatch
          have bases (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 22) :
              (next.pieces.buffers key).nr j = (cursor.pieces.buffers batch.start.key).nr j := by
            simpa only [sameKey] using selectedReceipt.bases j lo hi
          simp only [sameKey] at bases previous
          refine ⟨⟨([1,id],[]),?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
          · simpa only [sameKey] using selectedReceipt.input
          · simpa only [sameKey,childEntry] using selectedReceipt.resumePC
          · simpa only [sameKey] using selectedReceipt.nativeFits
          · simpa only [sameKey,bases 17 (by decide) (by decide),bases 21 (by decide) (by decide),
              bases 19 (by decide) (by decide)] using previous.inputsBeforeUpdate
          · simpa only [sameKey] using selectedReceipt.labels
          · simpa only [sameKey,bases 19 (by decide) (by decide)] using previous.labelEnd
          · simpa only [sameKey,bases 19 (by decide) (by decide)] using previous.updateBase
          · simpa only [sameKey,bases 19 (by decide) (by decide)] using previous.labelAllocated.trans bump
        · exact (retained b hb selected).1
      · refine ⟨arena.retain_resized bump ?_⟩
        intro b hb
        by_cases selected : b.start.key = key
        · have same := identify b hb selected
          have parent : b.start.parent = batch.start.parent := by rw [same]
          refine ⟨batch,memberBatch,selected.trans sameKey.symm,?_,parent,?_,?_⟩
          · rw [slotsKept,selected,sameKey]
          · intro j lo hi
            rw [selected]
            simpa only [sameKey] using selectedReceipt.bases j lo (by omega)
          · intro j lo hi
            have bounds := (arena.inside batch memberBatch).1
            have labels := arena.labelRoom batch memberBatch
            rw [selected]
            rw [selectedReceipt.bases j lo (by omega)]
            interval_cases j
            · rw [selectedReceipt.bases 21 (by decide) (by decide)]
              simpa only [sameKey] using (bounds 17 (by decide) (by decide)).2
            · rw [selectedReceipt.bases 22 (by decide) (by decide)]
              simpa only [sameKey] using (bounds 18 (by decide) (by decide)).2
            · rw [selectedReceipt.natLength]
              simp only [sameKey] at labels ⊢
              omega
            · rw [selectedReceipt.realLength,Nat.add_zero]
              have bound := (bounds 20 (by decide) (by decide)).2
              simp only [sameKey] at bound ⊢
              omega
        · have prior := prior_batch_after_erase rankZero hb selected
          have regsAt := (retained b hb selected).2
          refine ⟨b,prior,rfl,congrFun slotsKept b.start.key,rfl,fun j lo hi => regsAt j lo (by omega),?_⟩
          intro j lo hi
          rw [regsAt j lo (by omega),regsAt (j+4) (by omega) (by omega)]
          exact ((arena.inside b prior).1 j lo hi).2
    obtain ⟨eraseTime,⟨parked⟩⟩ := kept.1
    have context := SchedulerPrivateVisit.context_of_layout childProgram visit.toSchedulerPrivateVisit visit.mountedSlot
    have preparedForChild : BernsteinQuiet program slots n m T ε G S (q,unread) mount [pieceEntry] := by
      have guard : ∀ pc ∈ [pieceEntry], pc < replayPre.length ∨
          replayPre.length+(schedulerFrameReplayCode replayPre.length gatePre.length erasePre.length birthPre.length).length ≤ pc := by
        simpa using Or.inl (show pieceEntry < replayPre.length by omega)
      have header := bernsteinReplay_eraseHeader_quiet replayPre replayPost gatePre.length erasePre.length birthPre.length
        nextRoot.machine.pc bits 1 floor slots n m T ε G S ω sourceFrame.H key id rest q unread [pieceEntry]
        cursor.cursor cursor.cursor.running scheduled guard
      dsimp only at header
      rw [← replayShape] at header
      refine ⟨mountedQuiet.noread,?_⟩
      intro i hi
      by_cases early : i < 4*bits+38
      · exact header.1.avoid i early
      have history := bernstein_no_draw_prefix program n m T ε G S ω q trace.unchanged i hi.le
      have routed := schedulerRouted_of_no_draw slots program n m T ε G S q unread ω i history
      have childBelowErase := pieceBeforeCoord.trans rootBeforeErase
      have childBelowResume : pieceEntry < resumePre.length :=
        (pieceBeforeCoord.trans (rootBeforeChild.trans resumeStrict)).trans_eq resumePC.symm
      change (step^[i] (q,unread)).1.machine.pc ∉ [pieceEntry]
      rw [show step^[i] (q,unread) = _ from routed]
      by_cases handler : i < schedulerEraseDeliveryTicks bits regs.length
      · have lo := (trace.handler i (Nat.le_of_not_gt early) handler).1
        exact fun found => (ne_of_gt (childBelowErase.trans_le lo)) (List.mem_singleton.mp found)
      · have lo := (trace.dispatch i (Nat.le_of_not_gt handler) hi).1
        exact fun found => (ne_of_gt (childBelowResume.trans_le lo)) (List.mem_singleton.mp found)
    have advanced := BernsteinReplayReach.advance_child_visit parked.reach visit preparedForChild
      (pieceBeforeCoord.trans rootBeforeChild)
      context fit issued.ge
      (by rw [issued]; exact alive.2)
    have replayReach : ∃ time, BernsteinReplayReach program slots pieceEntry n m T ε G S full time
        (step^[ticks] (q,unread)).1 (step^[ticks] (q,unread)).2 :=
      ⟨ticks+eraseTime,advanced.1⟩
    have rootRetained : Bernstein59ParkedAt program decomposer entry regs slots pieceEntry n m T bits false
        ε φ η G S full rootState.1.machine nextRoot.machine (step^[ticks] (q,unread)).1
        (step^[ticks] (q,unread)).2 := by
      apply Bernstein59ParkedAt.advance_erase parked replayReach _ _ packed _ _ arrays
        (next.cursor.offset.trans cursor.cursor.offset.symm)
      · intro j lower upper
        have reserved := arena.reservedBefore batch memberBatch j lower upper
        have samplerBound := ((arena.inside batch memberBatch).1 19 (by decide) (by decide)).1
        have endBound : bernsteinRootInputEnd parked.saved.buffer j ≤ arena.lower batch.start.key := by
          rw [bernsteinRootInputEnd_congr (parked.saved.input_registers_agree savedRoot) lower upper]
          exact reserved
        simpa only [sameKey] using
          (parked.reservation.occupied_le lower upper).trans (endBound.trans samplerBound)
      · have layout := geometry batch memberBatch
        simpa only [sameKey] using layout.updateBase
      · simpa only [sameKey] using alive.1
      · have bounded := alive.2.trans_le cursor.pieces.nextFits
        simpa only [cursor.cursor.width,sameKey] using bounded
    have keptNext : Keep (step^[ticks] (q,unread)).1 (step^[ticks] (q,unread)).2 := by
      have different : root.val ≠ slot.val := by
        change 1 ≠ cursor.pieces.slot batch.start.key
        exact Nat.ne_of_lt (Nat.lt_of_succ_le alive.1)
      exact ⟨rootRetained,(advanced.2 root different).trans kept.2.1,kept.2.2.advance arrays.calibration⟩
    have selectedBatch : ∀ b ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches,
        b.start.key = key → b = {batch with erasedRev := id::batch.erasedRev} := by
      intro b hb hit
      exact selected_batch_eq_after_erase rankZero cursor.pieces.keys memberBatch sameKey hb hit
    let changed := {batch with erasedRev := id::batch.erasedRev}
    have changedMember : changed ∈ (advanceFrameReplay scan (.eraseEdge key id)).batches := by
      exact selected_batch_mem_after_erase rankZero memberBatch sameKey
    obtain ⟨_,advancedSampler,_,authorizedNext⟩ := archive' changed changedMember
    have reportedSlot : next.pieces.slot changed.start.key = cursor.pieces.slot batch.start.key := by
      exact congrFun slotsKept _
    have authorizedNew : Authorized (cursor.pieces.slot batch.start.key)
        advancedSampler.strategy advancedSampler.tape := by
      simpa only [resumePC,reportedSlot] using authorizedNext
    have strategyAndTape := sameAuthority authorizedNew authorityAt
    let index := q.machine.nr 59-1-cursor.pieces.slot batch.start.key
    let entry := charged.charge.charge.accounts[index]'(charged.charge.allocated_index alive.1 alive.2)
    obtain ⟨oldCost,entryAt,⟨oldLifetime⟩⟩ := linked batch memberBatch liveSampler authorityAt
    have entryEq : oldCost = entry := by
      have atIndex : charged.charge.charge.accounts[index]? = some entry := List.getElem?_eq_getElem _
      exact Option.some.inj (entryAt.symm.trans atIndex)
    subst oldCost
    have startup : entry.startupWork ≤ birthRate*entry.creationRecords :=
      (charged.charge.charge.samplers entry (List.getElem_mem _)).1
    have childRate : ∀ j, updateBudget samplerBounds batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1) :=
      (rates batch.start.parent.length m batch.start.live.length (max_le twoFits liveSampler.capacity) ε ep).2.2
    have receipt : BernsteinDeletionReceipt (cursor.pieces.paused batch.start.key)
        (next.pieces.paused changed.start.key) callbackRate ticks := by
      simpa only [changed,sameKey,callbackRate] using cost
    obtain ⟨within,⟨newLifetime⟩⟩ := oldLifetime.erase receipt strategyAndTape.1 strategyAndTape.2 startup childRate
    let nextChargeAt := charged.charge.erase_at alive.1 alive.2 within
    let nextCharge : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork
        (records+pieceEditRecords (.eraseEdge key id)) (spent+ticks) ((step^[ticks] (q,unread)).1.machine.nr 59) := by
      exact ⟨nextChargeAt.charge,nextChargeAt.slots.trans issued.symm⟩
    let chargedNext := charged.erase arrays nextCharge
    have entries := charged.charge.erase_at_entries alive.1 alive.2 within
    have accountList : chargedNext.charge.charge.accounts = nextChargeAt.charge.accounts := rfl
    have linkedNext : Lifetime next.pieces chargedNext.charge.charge.accounts := by
      intro b hb actual accepted
      by_cases same : b.start.key = key
      · have eq := selectedBatch b hb same
        subst b
        have accepted' : Authorized (cursor.pieces.slot batch.start.key) actual.strategy actual.tape := by
          rwa [reportedSlot] at accepted
        have agreement := sameAuthority accepted' authorizedNew
        refine ⟨_,?_,⟨newLifetime.change_run agreement.1 agreement.2⟩⟩
        rw [accountList]
        have position : (step^[ticks] (q,unread)).1.machine.nr 59-1-next.pieces.slot changed.start.key = index := by
          rw [issued,reportedSlot]
        rw [position]
        exact entries.1
      · have prior : b ∈ scan.batches := by
          have rank : scan.ranks key = 0 := by
            rw [congrArg FrameScanState.ranks logical.identity,lastRemovalRank_eq_zero]
            simpa using survives
          exact prior_batch_after_erase rank hb same
        have slotAt := congrFun slotsKept b.start.key
        have distinct : cursor.pieces.slot b.start.key ≠ cursor.pieces.slot batch.start.key := by
          intro collision
          have equal := List.inj_on_of_nodup_map cursor.pieces.slots prior memberBatch collision
          exact same ((congrArg (fun q : PieceBatch => q.start.key) equal).trans sameKey)
        have distinctIndex : q.machine.nr 59-1-cursor.pieces.slot b.start.key ≠ index := by
          have earlier := (cursor.pieces.allocated b prior).2
          have latest := alive.2
          dsimp [index]
          omega
        have lookup :
            chargedNext.charge.charge.accounts[(step^[ticks] (q,unread)).1.machine.nr 59-1-next.pieces.slot b.start.key]? =
            charged.charge.charge.accounts[q.machine.nr 59-1-cursor.pieces.slot b.start.key]? := by
          rw [accountList]
          have atIndex : (step^[ticks] (q,unread)).1.machine.nr 59-1-next.pieces.slot b.start.key =
              q.machine.nr 59-1-cursor.pieces.slot b.start.key := by rw [issued,slotAt]
          rw [atIndex]
          exact entries.2 _ distinctIndex
        rw [lookup]
        revert actual accepted
        rw [slotAt,pausedKept b.start.key same]
        exact linked b prior
    exact ⟨⟨ticks,next,(by simpa only [resumePC] using archive'),memory',sameOut,sameGraph,work,
      (by simpa only [PieceEdit.creates, Bool.false_eq_true,if_false,Nat.add_zero] using issued),keptNext,
      chargedNext,linkedNext,observationAfter⟩⟩)
  let adminBudget := (28*bits+158)*edits.length+(8*bits+75)*entered.pieces.retirementRows edits+(8*bits+25)
  have passValid : ValidGraph n passState.1.G := by
    rw [passGraph]
    exact currentValid
  have passCapacity : passState.1.G.length ≤ m := by
    rw [passGraph]
    exact currentCap
  have passUnit : UnweightedInput passState.1.G := by
    rw [passGraph]
    exact currentUnit
  let ObserveExit (q : InteractionState) {children : List PieceBatch}
      (ledger : SchedulerLiveLedger regs children q.machine) (unread : Fin (slots+1) → BucketTape) : Prop :=
    ObserveLater q ledger unread ∧ Calibrated q
  have replayExit := bernstein59_later_pass_exit (authority := authority) (arrival := 2+(rootTicks+absolute))
    (scanBudget := adminBudget) root ObserveExit Lifetime enteredTime passValid passCapacity passUnit enteredRelated
    (sourceGraph ▸ enteredDecomposition) packed uniform (by
      obtain ⟨ticks,cursor,archive,memory,outputs,graph,issued,kept,admin,active,work,scanCharge,accounts,observed⟩ := replayed
      exact ⟨ticks,cursor,archive,memory,outputs,graph,issued,kept.1,kept.2.1,admin,active,
        work,scanCharge,accounts,observed,kept.2.2⟩)
  obtain ⟨replayTicks,exit,exitRoot,exitPieces,exitTime,exitOutputs,exitGraph,exitTag,exitAllocation,exitParked,
    exitTape,exitMemory,scanTicks,childTicks,exitWork,scanCharge,⟨accounts,exitLifetime⟩,⟨exitObserved,exitCalibration⟩⟩ := replayExit
  let finished := step^[replayTicks] passState
  have phases : step^[replayTicks+(2+rootTicks)] state = finished := by
    rw [Function.iterate_add_apply,passRun]
  have exactOutput : finished.1.outputs = state.1.outputs := exitOutputs.trans passOutputs
  have exactGraph : nextRoot.G = finished.1.G := by
    change finished.1.G = passState.1.G at exitGraph
    exact nativeGraph.trans (passGraph.symm.trans exitGraph.symm)
  have stagedWork : finished.1.work = state.1.work+rootTicks+2+scanTicks+childTicks := by
    change finished.1.work = passState.1.work+scanTicks+childTicks at exitWork
    rw [exitWork,passWork]
  obtain ⟨parkedTime,⟨saved⟩⟩ := exitParked
  have remaining : BernsteinSourceContinuation decomposer n m T C φ G rootStrategy (full root) nextRoot exit.pieces := by
    rw [exitPieces]
    exact continuation
  have retiredBound : entered.pieces.retirementRows edits ≤ sourceFrame.H.length+1 := by
    apply bernstein59_retirement_bound enteredArchive old.publication.related enteredRelated published.valid
      old.publication.decomposition enteredDecomposition
    · simpa only [sourceFrameShape] using published.deliver running
    · simpa only [sourceFrameShape] using rootDecoded
    · exact enteredEdits
  have editCount : edits.length ≤ sourceFrame.H.length := by
    have encoded := installedBoundary_pieceEditRecords_sum_of_decode (show decodeEdits sourceFrame.H.length sourceFrame.H = some edits from
      by simpa only [sourceFrameShape] using rootDecoded)
    exact (frameRecordCount_ge_length edits).trans_eq encoded
  have actualAllocations : finished.1.machine.nr 59 ≤ state.1.machine.nr 59+sourceFrame.H.length := by
    have creates := creation_count_le_edit_records edits
    have recordCost := installedBoundary_pieceEditRecords_sum_of_decode (show decodeEdits sourceFrame.H.length sourceFrame.H = some edits from
      by simpa only [sourceFrameShape] using rootDecoded)
    have issued : finished.1.machine.nr 59 ≤ passState.1.machine.nr 59+edits.countP PieceEdit.creates :=
      exitAllocation
    exact issued.trans (Nat.add_le_add passAllocation.le (creates.trans_eq recordCost))
  have nativeStartBound : old.nativeFirst.work ≤ old.publication.root.work := by
    apply sourceYield_snapshot_work_le native
    have head := old.nativeHead
    cases outputs : old.publication.root.outputs with
    | nil => simp [outputs] at head
    | cons first rest =>
      rw [outputs] at head
      exact List.mem_cons.mpr (Or.inl (Option.some.inj head).symm)
  have totalRootWork : nextRoot.work = old.publication.root.work+(nativeTicks+1) := nativeWork
  have rootCharge : rootTicks ≤ rootRate*((nativeTicks+1)+1) := by
    have prefixFits : «prefix».length ≤ targets.length := by
      change «prefix».length ≤ (schedulerReturnTargets entry decomposer child).length
      rw [addresses,List.length_append]
      exact Nat.le_add_right _ _
    have width : regs.length+«prefix».length+1 ≤ regs.length+targets.length+1 :=
      Nat.add_le_add_right (Nat.add_le_add_left prefixFits _) _
    dsimp only [rootRate]
    rw [stateBits] at chargedRoot
    exact chargedRoot.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_right (bits+1) (Nat.mul_le_mul_left 128 width)) (Nat.le_succ _))
  exact bernstein59_finish_update h c decomposer C K samplingK sizeRate nativeRate n m T ε G S full
    nonnegative scanPre replayPre replayPost replayPC birthPre erasePre publishPre publishPost
    gatePre gatePost restorePre restorePost replayShape gateShape restoreShape publishShape
    publicationQuiet widthPositive restoredMarks first previous state old absolute position room
    rootMetadata frameBudget nativeTicks rootTicks edits sourceFrame nativeReported
    rootReads rootTapes savedRoot yieldedRoot rootControls rootUnitPrefix entered
    enteredTape rootFloor established reportRecords width replayTicks exit exitRoot exitTag exitTape exitMemory
    scanTicks childTicks scanCharge accounts exitLifetime exitObserved exitCalibration phases exactOutput
    exactGraph stagedWork parkedTime saved remaining retiredBound editCount actualAllocations nativeStartBound
    totalRootWork rootCharge

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

theorem solution : Bernstein59InstalledPhase (some true) :=
  bernstein59_installed_update

#print axioms solution
