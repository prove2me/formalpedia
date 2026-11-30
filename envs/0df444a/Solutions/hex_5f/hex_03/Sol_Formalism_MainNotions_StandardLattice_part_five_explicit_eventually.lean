-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.part_five_explicit_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:35:49.706596+00:00
-- url     : https://prove2.me/submissions/5a55580c-4df3-4758-87c5-8a939894ddb9

import Definitions.hex_3e.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogWeightMinusLogBBound
import Definitions.hex_21.hex_fc.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogFactorialProductDifference
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Theorems.hex_74.hex_a9.Thm_Formalism_MainNotions_StandardLattice_logXuD_upper_bound_eventually
import Theorems.hex_4c.hex_ad.Thm_Formalism_MainNotions_StandardLattice_part_five_explicit_of_propositions
import Theorems.hex_80.hex_73.Thm_Formalism_MainNotions_StandardLattice_part_five_lower_eventually
import Theorems.hex_7f.hex_be.Thm_Formalism_MainNotions_StandardLattice_vandermonde_variation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (eps C0 CY : ℝ) (heps : 0 < eps) :
    ∃ x0 : ℝ, ∀ (D : D7) (sc : Scale), sc.eps = eps → x0 ≤ sc.x → VandermondeCountExplicitBound D sc C0 CY := by
  obtain ⟨xa, ha⟩ := part_five_lower_eventually eps C0 CY heps
  obtain ⟨xb, hb⟩ := logXuD_upper_bound_eventually eps C0 CY heps
  refine ⟨max xa xb, fun D sc he hx h2 h3 _ _ h4B => ?_⟩
  have h5 : Conclusion5Sharp D sc C0 CY := fun Δ w hA u =>
    ⟨ha D sc he (le_trans (le_max_left _ _) hx) h2.2.2.1 h2.2.1 h3 h4B Δ w hA u,
      hb D sc he (le_trans (le_max_right _ _) hx) h2.2.2.1 h2.2.1 h3 h4B Δ w hA u⟩
  exact part_five_explicit_of_propositions D sc C0 CY h5 (vandermonde_variation_holds D sc C0 CY)
end Formalism.MainNotions.StandardLattice
