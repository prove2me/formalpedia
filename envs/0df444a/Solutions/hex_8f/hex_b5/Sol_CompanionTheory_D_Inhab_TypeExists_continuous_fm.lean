-- Prove2me | solution 1 for CompanionTheory.D.Inhab.TypeExists.continuous_fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:24:00.420293+00:00
-- url     : https://prove2.me/submissions/67aca514-dc5a-4f32-a1a7-95785898a8a2

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
import Theorems.hex_7c.hex_74.Thm_CompanionTheory_D_Inhab_TypeExists_fm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeExists
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P CompanionTheory.D.Inhab
variable {k r : ℕ}
namespace CompanionTheory.D.Inhab.TypeExists
theorem _root_.solution (B : Fin k → Fin (2 * r + k + 1) → ℂ) : Continuous (fm B) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [fm_eq]
  fun_prop
end CompanionTheory.D.Inhab.TypeExists
