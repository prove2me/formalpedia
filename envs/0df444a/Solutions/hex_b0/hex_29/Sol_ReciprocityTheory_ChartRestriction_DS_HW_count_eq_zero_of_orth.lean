-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.count_eq_zero_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:58:44.040537+00:00
-- url     : https://prove2.me/submissions/e7a3ea4e-2b27-434d-b52a-750a6a055957

import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_87.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Finrank
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_a5.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensRepB
import Definitions.hex_ca.hex_63.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensHW
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_4a.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_CountNotTwoOfFinrankLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m : ℕ}
    (A : Fin m → Submodule ℂ V) (htop : (⨆ k, A k) = ⊤) (x : V)
    (h : ∀ k, ∀ z ∈ A k, ⟪x, z⟫_ℂ = 0) : x = 0 := by
  have hle : (⨆ k, A k) ≤ (ℂ ∙ x)ᗮ :=
    iSup_le fun k z hz => (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (h k z hz)
  rw [htop] at hle
  have hx : x ∈ (ℂ ∙ x)ᗮ := hle Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx
  exact inner_self_eq_zero.mp hx
end ReciprocityTheory.ChartRestriction.DS.HW
