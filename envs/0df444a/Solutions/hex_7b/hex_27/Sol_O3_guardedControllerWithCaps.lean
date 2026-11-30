-- Prove2me | solution 1 for O3.guardedControllerWithCaps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:05.991966+00:00
-- url     : https://prove2.me/submissions/9843a868-003f-41c3-b8f8-e4fdc76c5a8e

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
import Theorems.hex_de.hex_7e.Thm_O3_initialControllerState_accounting
import Theorems.hex_ff.hex_e8.Thm_O3_initialControllerState_historyAccounting
import Theorems.hex_50.hex_f5.Thm_O3_runController_accounting
import Theorems.hex_27.hex_bb.Thm_O3_runController_historyAccounting
import Theorems.hex_7e.hex_95.Thm_O3_controllerNext_wellFounded
import Theorems.hex_1c.hex_50.Thm_O3_controllerStep_done_queried
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (caps : ControllerCaps cfg L R)
    (hvalid : ∀ state,
      state.scaleEpoch ≤ caps.scaleCap →
      state.radiusLevel ≤ caps.radiusCap →
      TrialValid oracle gradientSize cfg.eps L R
        (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state)) :
    ∃ fuel finish,
      runController routine cfg fuel (initialControllerState cfg) = .success finish ∧
      finish.Accounting cfg ∧
      finish.HistoryAccounting cfg ∧
      ∃ terminalReport ∈ finish.history,
        WasQueried terminalReport.observations finish.point ∧
        gradientSize (oracle.gradient finish.point) ≤ cfg.eps := by
  let Rel := fun state' state : ControllerState d =>
    state.scaleEpoch ≤ caps.scaleCap ∧
    state.radiusLevel ≤ caps.radiusCap ∧
    ControllerNext routine cfg state' state
  have hwf : WellFounded Rel :=
    controllerNext_wellFounded oracle gradientSize routine cfg L R caps hvalid
  have hterminate : ∀ state : ControllerState d,
      state.scaleEpoch ≤ caps.scaleCap →
      state.radiusLevel ≤ caps.radiusCap →
      ∃ fuel finish,
        runController routine cfg fuel state = .success finish ∧
        ∃ terminalReport ∈ finish.history,
          WasQueried terminalReport.observations finish.point ∧
          gradientSize (oracle.gradient finish.point) ≤ cfg.eps := by
    intro state
    induction state using hwf.induction with
    | h state ih =>
        intro hs hj
        let report := currentTrial routine cfg state
        have hv := hvalid state hs hj
        cases hstep : controllerStep cfg state report with
        | done finish =>
            have hmem : report ∈ finish.history := by
              cases hout : report.outcome with
              | success x =>
                  simp [controllerStep, hout] at hstep
                  subst finish
                  simp
              | scale kind => simp [controllerStep, hout] at hstep
              | radius x => simp [controllerStep, hout] at hstep
            refine ⟨1, finish, ?_, report, hmem, ?_⟩
            · simp [runController, report, hstep]
            · exact controllerStep_done_queried hv hstep
        | next state' =>
            have hrel : Rel state' state := by
              refine ⟨hs, hj, ?_⟩
              simpa [ControllerNext, report] using hstep
            have hs' : state'.scaleEpoch ≤ caps.scaleCap := by
              unfold report at hstep
              generalize hh : currentTrial routine cfg state = r at hv hstep
              cases hout : r.outcome with
              | success x => simp [controllerStep, hout] at hstep
              | scale kind =>
                  have hML : state.scale cfg < L := by
                    simpa [TrialValid, hout] using hv.2.2
                  have hslt : state.scaleEpoch < caps.scaleCap := by
                    by_contra hnot
                    exact (not_lt_of_ge (caps.scaleDominates state.scaleEpoch
                      (Nat.le_of_not_gt hnot))) hML
                  simp [controllerStep, hout] at hstep
                  subst state'
                  simpa using (Nat.succ_le_iff.mpr hslt)
              | radius x =>
                  simp [controllerStep, hout] at hstep
                  subst state'
                  exact hs
            have hj' : state'.radiusLevel ≤ caps.radiusCap := by
              unfold report at hstep
              generalize hh : currentTrial routine cfg state = r at hv hstep
              cases hout : r.outcome with
              | success x => simp [controllerStep, hout] at hstep
              | scale kind =>
                  simp [controllerStep, hout] at hstep
                  subst state'
                  exact Nat.zero_le _
              | radius x =>
                  have hsem := hv.2.2
                  rw [hout] at hsem
                  have hDR : state.radius cfg < R := hsem.2
                  have hjlt : state.radiusLevel < caps.radiusCap := by
                    by_contra hnot
                    exact (not_lt_of_ge (caps.radiusDominates state.scaleEpoch
                      state.radiusLevel hs (Nat.le_of_not_gt hnot))) hDR
                  simp [controllerStep, hout] at hstep
                  subst state'
                  simpa using (Nat.succ_le_iff.mpr hjlt)
            obtain ⟨fuel, finish, hrun, terminalReport, hmem, hgood⟩ :=
              ih state' hrel hs' hj'
            refine ⟨fuel + 1, finish, ?_, terminalReport, hmem, hgood⟩
            simp [runController, report, hstep, hrun]
  obtain ⟨fuel, finish, hrun, terminalReport, hmem, hgood⟩ :=
    hterminate (initialControllerState cfg) (by simp [initialControllerState])
      (by simp [initialControllerState])
  refine ⟨fuel, finish, hrun, ?_, ?_, terminalReport, hmem, hgood⟩
  have hacc := runController_accounting routine cfg
    (fuel := fuel) (state := initialControllerState cfg)
    (initialControllerState_accounting cfg (d := d))
  simpa [hrun] using hacc
  have hhist := runController_historyAccounting routine cfg
    (fuel := fuel) (state := initialControllerState cfg)
    (initialControllerState_historyAccounting cfg (d := d))
  simpa [hrun] using hhist
end O3
