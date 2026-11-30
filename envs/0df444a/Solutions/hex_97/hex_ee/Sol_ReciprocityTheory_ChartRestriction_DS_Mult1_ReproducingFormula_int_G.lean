-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.int_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:53.378+00:00
-- url     : https://prove2.me/submissions/813e8403-66db-47d4-97e3-70b88e6d71f4

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Theorems.hex_d2.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_continuous_gN
import Theorems.hex_a6.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_gN_nonneg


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
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution (hGI : GNIntSharp) (μ : Measure (Mt k r)) (hμ : IsHaarOn (GV k r) μ) {b : ℝ} (hb : AB k r ≤ b) :
    Integrable (fun y : Mt k r => gN (Matrix.of y) ^ (-b)) μ := by
  have hlt := hGI k r μ b hμ hb
  have hm : Measurable (fun y : Mt k r => gN (Matrix.of y) ^ (-b)) :=
    Measurable.pow_const (show Continuous (fun y : Mt k r => gN (Matrix.of y)) from continuous_gN).measurable _
  have := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hlt.ne
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (gN_nonneg _) _)
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
