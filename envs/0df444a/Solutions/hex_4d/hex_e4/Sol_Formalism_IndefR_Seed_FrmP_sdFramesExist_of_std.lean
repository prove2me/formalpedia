-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmP.sdFramesExist_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:53:57.064493+00:00
-- url     : https://prove2.me/submissions/e12c11f8-6ffb-4b1b-9f9b-bcf75c1c0bae

import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Theorems.hex_43.hex_26.Thm_Formalism_IndefR_Seed_FrmP_isSDFrame_std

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
theorem _root_.solution (hY : ∀ j, FrmC.StdLat (D.sp.Y j)) (hX : FrmC.StdLat D.sp.X')
    (hV : ∀ j, FrmC.StdLat (D.sp.V j)) (hW : ∀ j, FrmC.StdLat (D.sp.W j)) : SDFramesExist D :=
  ⟨fun j => coordL (Yc D j), coordL D.sp.X', fun i => coordL (Vc D i), fun i => coordL (Wc D i),
    fun _ => 1, 1, fun _ => 1, fun _ => 1,
    fun j _ => isSDFrame_std _ (hY _) _, isSDFrame_std _ hX _, fun i => isSDFrame_std _ (hV _) _,
    fun i => isSDFrame_std _ (hW _) _⟩
end Formalism.IndefR.Seed.FrmP
