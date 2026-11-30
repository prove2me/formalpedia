-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cell_good_cab441e3467d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:43.641122+00:00
-- url     : https://prove2.me/submissions/43f88220-c298-41f4-9f2d-e90680a577e8

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_64.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cellChart_mem_d182b281da33
import Theorems.hex_75.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_eq_chartCell_0e11c7255772


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
theorem _root_.solution {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} (J : KH.Cell K ι 0)
    (hJ : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0) : ∀ k, ∀ i ∈ J.1 k, y ⟨k, i⟩ ≠ 0 := by
  intro k i hi
  have eJ := eq_chartCell (cellChart_mem J)
  rw [eJ] at hi
  rw [Finset.mem_singleton.mp hi]
  exact hJ k
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
