-- Prove2me | solution 1 for Formalism.MainNotions.FamCore.L_ez
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:23:55.542595+00:00
-- url     : https://prove2.me/submissions/fc7b4435-f31e-4569-a513-4c2d86009753

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions
namespace FamCore
theorem _root_.solution {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (i : Fm.Ix x) : (Fm.L x i).sc.ez = Fm.ez := by
  show (Fm.L x i).sc.eps / (Fm.L x i).sc.J = eps / Fm.J
  rw [Fm.L_eps, Fm.L_J]
end FamCore
end Formalism.MainNotions
