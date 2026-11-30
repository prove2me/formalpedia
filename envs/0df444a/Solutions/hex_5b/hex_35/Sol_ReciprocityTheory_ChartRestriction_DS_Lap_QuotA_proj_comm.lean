-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.proj_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:52.597559+00:00
-- url     : https://prove2.me/submissions/86c22fd3-4b88-4516-aac6-3dd4b2a0944c

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
import Theorems.hex_2a.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_orth_stable
import Theorems.hex_50.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_orth_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (C : Submodule ℂ H) [C.HasOrthogonalProjection]
    (hC : ∀ g ∈ UJset ε, ∀ x ∈ C, σ g x ∈ C) : ∀ g ∈ UJset ε, ∀ v : H,
      Cᗮ.starProjection (σ g v) = σ g (Cᗮ.starProjection v) := by
  intro g hg v
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (orth_stable hσ C hC g hg _ (Cᗮ.starProjection_apply_mem v)) ?_
  intro w hw
  rw [← map_sub]
  have hm : v - Cᗮ.starProjection v ∈ C := by
    have := Cᗮ.sub_starProjection_mem_orthogonal v
    rwa [Submodule.orthogonal_orthogonal] at this
  exact (Submodule.mem_orthogonal _ _).1 hw _ (hC g hg _ hm)
end ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
