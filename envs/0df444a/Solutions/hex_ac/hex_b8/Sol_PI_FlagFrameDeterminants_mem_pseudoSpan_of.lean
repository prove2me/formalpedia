-- Prove2me | solution 1 for PI.FlagFrameDeterminants.mem_pseudoSpan_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:33.908532+00:00
-- url     : https://prove2.me/submissions/95fbabf5-76b0-402d-b602-f76b7d270dfa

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
theorem _root_.solution {n : ℕ} (𝔞 : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (e : Fin n → S.V) (c : Fin n → E) (hc : ∀ a, c a ∈ 𝔞 a) : ∑ a, c a • e a ∈ pseudoSpan 𝔞 e := by
  refine Submodule.sum_mem _ fun a _ => ?_
  refine (le_iSup (fun a => ((𝔞 a : Submodule (𝓞 E) E)).map
    ((LinearMap.toSpanSingleton E S.V (e a)).restrictScalars (𝓞 E))) a) ?_
  exact ⟨c a, hc a, rfl⟩
end PI.FlagFrameDeterminants
