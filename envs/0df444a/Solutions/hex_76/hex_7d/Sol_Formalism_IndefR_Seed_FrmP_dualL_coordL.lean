-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmP.dualL_coordL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:24:46.038005+00:00
-- url     : https://prove2.me/submissions/5b265dea-1671-4543-8e0e-76af2cabe731

import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Theorems.hex_47.hex_76.Thm_Formalism_IndefR_Seed_FrmP_dualSet_coordL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Seed.FrmP
theorem _root_.solution (V : HSp D) : Formalism.L2.Herm.dualL D.sp.cm V (coordL V) = coordL V := by
  unfold Formalism.L2.Herm.dualL
  rw [dualSet_coordL, Submodule.span_eq]
end Formalism.IndefR.Seed.FrmP
