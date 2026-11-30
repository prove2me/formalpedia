-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.integrable_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:21.160581+00:00
-- url     : https://prove2.me/submissions/ce1a0229-94bd-4fe6-a2bc-8c8974382404

import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_8a.hex_7d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecRepro
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_82.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_range_toM
import Theorems.hex_a3.hex_1b.Thm_UpperTheory_Reformulated_B_Qk16_isClosedEmbedding_toM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro
theorem _root_.solution (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure] {β φ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hβ : Continuous β) (hβc : HasCompactSupport β) (hφ : ContinuousOn φ (UJset ε))
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) :
    Continuous (fun y : S7.UJ ε => φ (g * S7.toM y)) ∧
      Integrable (fun y : S7.UJ ε => β (S7.toM y) * φ (g * S7.toM y)) ν := by
  obtain ⟨u, rfl⟩ : g ∈ Set.range (fun g : S7.UJ ε => S7.toM g) := by rw [S7.range_toM]; exact hg
  have hc : Continuous (fun y : S7.UJ ε => φ (S7.toM u * S7.toM y)) :=
    hφ.comp_continuous (continuous_const.matrix_mul (S7.continuous_toM ε)) fun y => (u * y).2
  exact ⟨hc, ((hβ.comp (S7.continuous_toM ε)).mul hc).integrable_of_hasCompactSupport
    (hβc.comp_isClosedEmbedding (S7.isClosedEmbedding_toM ε)).mul_right⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro
