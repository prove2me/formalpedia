-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.isClosed_KAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:04:26.224134+00:00
-- url     : https://prove2.me/submissions/90e81645-d880-4220-accf-07a4d362aeeb

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution (G s : Matrix (Fin n) (Fin n) ℂ) : IsClosed (KAt G s) := by

  have e : KAt G s = {g | gᴴ * G * g = G} ∩ {g | g * s = s * g} := Set.ext fun _ => Iff.rfl
  rw [e]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ ?_)
  · exact (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id
  · exact continuous_id.matrix_mul continuous_const
  · exact continuous_const.matrix_mul continuous_id
end Formalism.IndefR.Tow.SobPf
