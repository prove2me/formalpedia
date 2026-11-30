-- Prove2me | solution 1 for PI.FlagFrameDeterminants.e_mem_xa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:31.150442+00:00
-- url     : https://prove2.me/submissions/7c811b27-d230-4411-a263-7ed85d28fd49

import Mathlib
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
import Definitions.hex_13.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.IsoDetDefs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
namespace PI.FlagFrameDeterminants
theorem _root_.solution (F : FlagG S r T) {j : ℕ} (a : Fin r) (ha : a.val < j) : F.e a ∈ F.Xa j :=
  Submodule.subset_span ⟨a, ha, rfl⟩
end PI.FlagFrameDeterminants
