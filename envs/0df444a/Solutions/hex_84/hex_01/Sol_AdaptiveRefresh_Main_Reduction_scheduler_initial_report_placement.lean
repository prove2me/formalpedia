-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_report_placement
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T09:24:26.243997+00:00
-- url     : https://prove2.me/submissions/1d3213bc-c8b5-49f8-ab9c-ef82ec97db0c

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportLocations initialReportGates
  from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

private theorem bernsteinInitializedScheduler_initial_blocks (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    let child := configurableAdditiveProgram 2000 2001
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child)
      (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
    let base := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
    let normalize := base+4
    let scan := schedulerInitialReportCode normalize loc.prepass
    let restore := normalize+scan.length
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    SchedulerBlockAt P base [.core (.natConst 8 0),.core (.natBranch 63 8 normalize loc.prepass)] ∧
    SchedulerBlockAt P (base+2) [.core (.natConst 8 1),.core (.natBranch 63 8 restore loc.publish)] ∧
    SchedulerBlockAt P normalize (scan.map .core) ∧
    SchedulerBlockAt P restore ((schedulerInitialRestoreCode restore loc.publish).map .core) := by
  dsimp only
  let child := configurableAdditiveProgram 2000 2001
  let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
  let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
  let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child)
    (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
  let ordinary := bernsteinSchedulerProgram C K samplingK d decomposer true
  let base := ordinary.length
  let normalize := base+4
  let scan := schedulerInitialReportCode normalize loc.prepass
  let restore := normalize+scan.length
  let initial := ordinary.set (loc.dispatch-1) (.core (.jump base))
  let installed := initial.set (loc.replay+3) (.core (.natBranch 60 8 (base+2) (loc.replay+4)))
  let rootGate : OnlineProgram := [.core (.natConst 8 0),.core (.natBranch 63 8 normalize loc.prepass)]
  let endGate : OnlineProgram := [.core (.natConst 8 1),.core (.natBranch 63 8 restore loc.publish)]
  let output := (schedulerInitialRestoreCode restore loc.publish).map OnlineInstruction.core
  have formula : bernsteinInitializedSchedulerProgram C K samplingK d decomposer =
      installed++rootGate++endGate++scan.map .core++output := by
    simp [bernsteinInitializedSchedulerProgram,initialReportLocations,initialReportGates,child,entry,coordinator,
      loc,ordinary,base,normalize,scan,restore,initial,installed,rootGate,endGate,output,List.append_assoc]
  have len : installed.length = base := by simp [installed,initial,base]
  have rootLen : rootGate.length = 2 := rfl
  have gateLen : endGate.length = 2 := rfl
  refine ⟨⟨installed,endGate++scan.map .core++output,len,?_⟩,
    ⟨installed++rootGate,scan.map .core++output,by simp only [List.length_append,len,rootLen]; rfl,?_⟩,
    ⟨installed++rootGate++endGate,output,by simp only [List.length_append,len,rootLen,gateLen]; rfl,formula⟩,
    ⟨installed++rootGate++endGate++scan.map .core,[],by
      simp only [List.length_append,List.length_map,len,rootLen,gateLen]
      rfl,?_⟩⟩
  · simpa only [List.append_assoc] using formula
  · simpa only [List.append_assoc] using formula
  · simpa only [List.append_nil] using formula

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  ∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child)
      (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
    let base := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
    let normalize := base+4
    let scan := schedulerInitialReportCode normalize loc.prepass
    let restore := normalize+scan.length
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    SchedulerBlockAt P base [.core (.natConst 8 0),.core (.natBranch 63 8 normalize loc.prepass)] ∧
    SchedulerBlockAt P (base+2) [.core (.natConst 8 1),.core (.natBranch 63 8 restore loc.publish)] ∧
    SchedulerBlockAt P normalize (scan.map .core) ∧
    SchedulerBlockAt P restore ((schedulerInitialRestoreCode restore loc.publish).map .core) :=
  @bernsteinInitializedScheduler_initial_blocks

#print axioms solution
