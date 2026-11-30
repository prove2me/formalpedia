-- Prove2me | solution 1 for Formalism.ExponentWindows.saturation_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:00:42.031888+00:00
-- url     : https://prove2.me/submissions/7ff3be3c-bb47-40a7-b1dc-724c00d7eced

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Module
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (T : Submodule O (Fin r → O)) (v : Fin r → O)
    (h : ϖ • v ∈ saturation ϖ T) : v ∈ saturation ϖ T := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ϖ ^ n • ϖ • v ∈ T := h
  exact show ∃ n : ℕ, ϖ ^ n • v ∈ T from ⟨n + 1, by rwa [pow_succ, mul_smul]⟩
end Formalism.ExponentWindows
