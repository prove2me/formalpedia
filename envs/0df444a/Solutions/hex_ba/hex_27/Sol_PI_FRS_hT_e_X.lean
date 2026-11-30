-- Prove2me | solution 1 for PI.FRS.hT_e_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:23:47.938074+00:00
-- url     : https://prove2.me/submissions/80e3f72f-2974-4f54-91bc-db2245f74699

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (j : Fin r) : ∀ y ∈ F.X, S.hT (F.e j) y = 0 := by
  have h1 : F.X ≤ LinearMap.ker (S.hT (F.e j)) :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact F.e_iso j k)
  intro y hy
  exact LinearMap.mem_ker.1 (h1 hy)
end PI.FRS
