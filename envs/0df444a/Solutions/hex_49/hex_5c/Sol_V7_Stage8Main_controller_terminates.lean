-- Prove2me | solution 1 for V7.Stage8Main.controller_terminates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:01.959568+00:00
-- url     : https://prove2.me/submissions/e7cadf1c-2d71-4a3b-afe4-38fd194d125c

import Definitions.hex_79.hex_17.Def_V7_Proofs_Stage8Main_LocalSpec
import Definitions.hex_fb.hex_11.Def_O3_Controller
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller


section
set_option autoImplicit true
namespace V7.Stage8Main
private theorem next_rank_lt (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0))
    (caps : O3.ControllerCaps (controllerConfig data) inst.L inst.R)
    (state state' : RuntimeControllerState d)
    (hs : state.scaleEpoch ≤ caps.scaleCap)
    (hj : state.radiusLevel ≤ caps.radiusCap)
    (hstep : controllerStep data state
      (controllerReport data inst hcached hlarge state) = .exhausted state') :
    runtimeRank caps state' < runtimeRank caps state := by
  let spec := controllerLocalSpec data state inst hcached hlarge
  have hreport : controllerReport data inst hcached hlarge state = spec.report := rfl
  rw [hreport] at hstep
  rcases spec.certificate with ⟨_, _, _, _, hscale, hradius⟩
  cases hout : spec.report.outcome with
  | success terminal => simp [controllerStep, hout] at hstep
  | scale failed =>
      have hML : state.M data < inst.L := (hscale failed hout).2.2.2.2
      have hslt : state.scaleEpoch < caps.scaleCap := by
        by_contra hnot
        have hdom := caps.scaleDominates state.scaleEpoch (Nat.le_of_not_gt hnot)
        exact (not_lt_of_ge (by simpa using hdom)) hML
      simp [controllerStep, hout] at hstep
      subst state'
      simp only [runtimeRank, nextScale]
      have hsub : caps.scaleCap - state.scaleEpoch =
          caps.scaleCap - (state.scaleEpoch + 1) + 1 := by omega
      rw [hsub, Nat.add_mul]
      omega
  | radius terminal =>
      have hDR : state.D data < inst.R := (hradius terminal hout).2.2.2.2
      have hjlt : state.radiusLevel < caps.radiusCap := by
        by_contra hnot
        have hdom := caps.radiusDominates state.scaleEpoch state.radiusLevel hs
          (Nat.le_of_not_gt hnot)
        exact (not_lt_of_ge (by simpa using hdom)) hDR
      simp [controllerStep, hout] at hstep
      subst state'
      simp only [runtimeRank, nextRadius]
      have hsub : caps.radiusCap - state.radiusLevel =
          caps.radiusCap - (state.radiusLevel + 1) + 1 := by omega
      rw [hsub]
      omega
end V7.Stage8Main
end

set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0)) :
    ∃ fuel finish,
      runController data inst hcached hlarge fuel initialRuntimeControllerState =
        .success finish := by
  let caps := runtimeCaps data inst
  let Rel := fun state' state : RuntimeControllerState d =>
    state.scaleEpoch ≤ caps.scaleCap ∧
    state.radiusLevel ≤ caps.radiusCap ∧
    controllerStep data state (controllerReport data inst hcached hlarge state) =
      .exhausted state'
  have hwf : WellFounded Rel := by
    apply Subrelation.wf ?_ (measure (runtimeRank caps)).wf
    intro state' state h
    exact next_rank_lt data inst hcached hlarge caps state state'
      h.1 h.2.1 h.2.2
  have hterm : ∀ state : RuntimeControllerState d,
      state.scaleEpoch ≤ caps.scaleCap → state.radiusLevel ≤ caps.radiusCap →
      ∃ fuel finish,
        runController data inst hcached hlarge fuel state = .success finish := by
    intro state
    induction state using hwf.induction with
    | h state ih =>
        intro hs hj
        let report := controllerReport data inst hcached hlarge state
        cases hstep : controllerStep data state report with
        | success finish =>
            refine ⟨1, finish, ?_⟩
            simp [runController, report, hstep]
        | exhausted state' =>
            have hrel : Rel state' state := ⟨hs, hj, by simpa [report] using hstep⟩
            have hrank := next_rank_lt data inst hcached hlarge caps state state'
              hs hj (by simpa [report] using hstep)
            have hs' : state'.scaleEpoch ≤ caps.scaleCap := by
              let spec := controllerLocalSpec data state inst hcached hlarge
              have hre : report = spec.report := rfl
              rw [hre] at hstep
              rcases spec.certificate with ⟨_, _, _, _, hscale, _⟩
              cases hout : spec.report.outcome with
              | success terminal => simp [controllerStep, hout] at hstep
              | scale failed =>
                  have hML := (hscale failed hout).2.2.2.2
                  have hslt : state.scaleEpoch < caps.scaleCap := by
                    by_contra hnot
                    have hdom := caps.scaleDominates state.scaleEpoch
                      (Nat.le_of_not_gt hnot)
                    have hdom' : inst.L ≤ state.M data := by simpa using hdom
                    exact (not_lt_of_ge hdom') hML
                  simp [controllerStep, hout] at hstep
                  subst state'
                  simpa [nextScale] using (Nat.succ_le_iff.mpr hslt)
              | radius terminal =>
                  simp [controllerStep, hout] at hstep
                  subst state'
                  exact hs
            have hj' : state'.radiusLevel ≤ caps.radiusCap := by
              let spec := controllerLocalSpec data state inst hcached hlarge
              have hre : report = spec.report := rfl
              rw [hre] at hstep
              rcases spec.certificate with ⟨_, _, _, _, _, hradius⟩
              cases hout : spec.report.outcome with
              | success terminal => simp [controllerStep, hout] at hstep
              | scale failed =>
                  simp [controllerStep, hout] at hstep
                  subst state'
                  exact Nat.zero_le _
              | radius terminal =>
                  have hDR := (hradius terminal hout).2.2.2.2
                  have hjlt : state.radiusLevel < caps.radiusCap := by
                    by_contra hnot
                    have hdom := caps.radiusDominates state.scaleEpoch
                      state.radiusLevel hs (Nat.le_of_not_gt hnot)
                    have hdom' : inst.R ≤ state.D data := by simpa using hdom
                    exact (not_lt_of_ge hdom') hDR
                  simp [controllerStep, hout] at hstep
                  subst state'
                  simpa [nextRadius] using (Nat.succ_le_iff.mpr hjlt)
            obtain ⟨fuel, finish, hrun⟩ := ih state' hrel hs' hj'
            refine ⟨fuel + 1, finish, ?_⟩
            simp [runController, report, hstep, hrun]
  exact hterm initialRuntimeControllerState (by simp [initialRuntimeControllerState])
    (by simp [initialRuntimeControllerState])
end V7.Stage8Main
