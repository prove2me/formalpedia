-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.puniq_eabV_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:17:47.00739+00:00
-- url     : https://prove2.me/submissions/8faa93f7-ed37-4b5c-b21d-5d40e88236c9

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_12.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PuniqSmoothAddSmul
import Theorems.hex_5b.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_smooth_add_smul
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds
import Theorems.hex_d7.hex_e5.Thm_Formalism_REAL_rdSmoothV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (a b : Fin n) {φ : Matrix (Fin n) (Fin n) ℂ → E}
    (hφ : Formalism.REAL.SmoothOnGV ε φ) : Formalism.REAL.SmoothOnGV ε (Formalism.REAL.EabV ε a b φ) := by
  have hc := Formalism.REAL.complex_parts_mem_lie_algebra_holds n ε (Matrix.single a b 1)
  exact puniq_smooth_add_smul (Formalism.REAL.rdSmoothV n ε E φ _ hφ hc.1)
    (Formalism.REAL.rdSmoothV n ε E φ _ hφ hc.2.1) Complex.I
end ReciprocityTheory.ChartRestriction.DS
