-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.exists_retr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:30:25.355501+00:00
-- url     : https://prove2.me/submissions/9aa58094-1b1c-4988-81fa-00b8c18611d2

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_bd.hex_10.Thm_Formalism_ExponentWindows_exists_isCompl_of_saturated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (U : Submodule O (Fin r → O)) (hU : Saturated ϖ U) :
    ∃ π : (Fin r → O) →ₗ[O] (Fin r → O), (∀ v, π v ∈ U) ∧ ∀ v ∈ U, π v = v := by
  obtain ⟨Q, hQ⟩ := exists_isCompl_of_saturated hϖ U hU
  refine ⟨U.subtype ∘ₗ Submodule.projectionOnto U Q hQ, fun v => ?_, fun v hv => ?_⟩
  · exact (Submodule.projectionOnto U Q hQ v).2
  · have := Submodule.projectionOnto_apply_left hQ ⟨v, hv⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [this]
end Formalism.ExponentWindows.G.BR
