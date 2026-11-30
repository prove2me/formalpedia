-- Prove2me | solution 1 for Formalism.ExponentWindows.finrank_saturation_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:35:57.308648+00:00
-- url     : https://prove2.me/submissions/2a1fe540-6f36-4b3d-84dc-bd5f787e01ab

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Theorems.hex_44.hex_8f.Thm_Formalism_ExponentWindows_le_saturation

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
theorem _root_.solution (hϖ : Irreducible ϖ) (T : Submodule O (Fin r → O)) :
    finrank O (saturation ϖ T) ≤ finrank O T := by
  have hle : T ≤ saturation ϖ T := le_saturation T
  have htor : Module.rank O ((saturation ϖ T) ⧸ T.comap (saturation ϖ T).subtype) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ϖ ^ n • (v : Fin r → O) ∈ T := v.2
    refine ⟨ϖ ^ n, pow_ne_zero n hϖ.ne_zero, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hn
  have h : Module.rank O ((saturation ϖ T) ⧸ T.comap (saturation ϖ T).subtype) +
      Module.rank O (T.comap (saturation ϖ T).subtype) = Module.rank O (saturation ϖ T) := by
    first
      | exact HasRankNullity.rank_quotient_add_rank _
      | exact Submodule.rank_quotient_add_rank _
      | exact rank_quotient_add_rank_of_divisionRing _
  rw [htor, zero_add, (Submodule.comapSubtypeEquivOfLe hle).rank_eq] at h
  exact le_of_eq (congrArg Cardinal.toNat h.symm)
end Formalism.ExponentWindows
