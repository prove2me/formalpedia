-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC_Cxc_rmLaws__f941040c4a20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:11:07.910977+00:00
-- url     : https://prove2.me/submissions/56e00cde-7f01-4941-87c8-a361e891cfcb

import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Definitions.hex_2a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_GtCharZero
import Theorems.hex_5d.hex_63.Thm_PositivityTheory_RgBcC_Cxc_rm_mul
import Theorems.hex_32.hex_92.Thm_PositivityTheory_RgBcC_Cxc_rm_one
import Theorems.hex_a4.hex_ae.Thm_PositivityTheory_RgBcC_Cxc_rm_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory.ChartRestriction.TR.Weyl (gtChar alt delta wden interl wsum)
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxc
open PositivityTheory.RgTw (Mat)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxc
theorem _root_.solution : RmLaws := fun n lam => ⟨rm_one lam, rm_mul lam, rm_smooth lam⟩
end PositivityTheory.RgBcC.Cxc
