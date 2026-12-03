-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.Der.isOpen_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:47.794653+00:00
-- url     : https://prove2.me/submissions/f93c161e-4bd0-4099-bbe2-c0773aedea7d

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
import Definitions.hex_6a.hex_4a.Def_P2M_ArchDetOneAddSingle
import Theorems.hex_fd.hex_03.Thm_PositivityTheory_RgBcC_Cxc_det_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2 PositivityTheory.RgBcC.Cxd2.Der
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxd2.Der
theorem _root_.solution : IsOpen (GLs n) := isOpen_ne_fun Cxc.det_smooth.continuous continuous_const
end PositivityTheory.RgBcC.Cxd2.Der
