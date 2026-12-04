-- Prove2me | solution 1 for Formalism.IndefR.Fin.psi_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:08:48.990681+00:00
-- url     : https://prove2.me/submissions/02142b0f-8cfa-4b63-9eb2-34b026d027be

import Definitions.hex_76.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceInst
import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {a : AF D.host.F} (h : ψ a = 1) : ψ (-a) = 1 := by
  have := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, one_mul] at this
  exact this.symm
end Formalism.IndefR.Fin
