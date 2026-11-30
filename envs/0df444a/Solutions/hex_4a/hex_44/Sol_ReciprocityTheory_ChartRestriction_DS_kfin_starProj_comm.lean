-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.kfin_starProj_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:24:14.802306+00:00
-- url     : https://prove2.me/submissions/f2115665-49f2-4690-ac3f-3f3eae03a1b2

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Theorems.hex_81.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_kfin_mapsTo_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] [S.HasOrthogonalProjection] (hS : ∀ x ∈ S, U x ∈ S) (w : H) :
    S.starProjection (U w) = U (S.starProjection w) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hS _ (Submodule.starProjection_apply_mem S w)
  · intro x hx
    have hmem : w - S.starProjection w ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have h2 := kfin_mapsTo_orth U hU S hS hmem
    rw [map_sub] at h2
    exact Submodule.inner_left_of_mem_orthogonal hx h2
end ReciprocityTheory.ChartRestriction.DS
