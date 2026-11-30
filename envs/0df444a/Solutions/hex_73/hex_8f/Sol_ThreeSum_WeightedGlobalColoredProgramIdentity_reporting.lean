-- Prove2me | solution 1 for ThreeSum.WeightedGlobalColoredProgramIdentity.reporting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T02:37:25.426497+00:00
-- url     : https://prove2.me/submissions/70b246bf-22db-4ee4-a259-5ca7fc7b4374

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_c4.hex_e9.Def_Submission_Weighted_Global_TernaryColoredLoopSetup
import Definitions.hex_6e.hex_c2.Def_Submission_Weighted_Global_TernaryColoredPrefixCall
import Definitions.hex_89.hex_bb.Def_Submission_Weighted_Global_TernaryColoredProgramIdentity
import Theorems.hex_82.hex_d1.Thm_ThreeSum_SharedReportingBankData_Tables_reporting
import Theorems.hex_9a.hex_bd.Thm_ThreeSum_WeightedGlobalArenaPhaseBudget_threshold
import Theorems.hex_8e.hex_31.Thm_ThreeSum_WeightedGlobalArenaPhaseFrames_output


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalColoredProgramIdentity
open Light WeightedGlobalConcreteProfile WeightedGlobalArenaSourceSetup
variable {κ : ℕ}
namespace ThreeSum.WeightedGlobalColoredProgramIdentity
theorem _root_.solution (P : Profile κ) (r : ℕ) (I : Input) :
    let S:=setup (r:=r) P.maps P.threshold P.cap P.output I
    WeightedGlobalExecutable.reporting P.maps P.cap P.K=
      LightWeightedGlobalPreparedPostSelection.closedProgram S.left.xs S.left.ys S.left.zs
        S.right.xs S.right.ys S.right.zs P.H := by
  rfl
end ThreeSum.WeightedGlobalColoredProgramIdentity
