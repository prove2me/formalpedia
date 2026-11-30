-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals.integrable_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:05:54.221558+00:00
-- url     : https://prove2.me/submissions/a037bbe1-3542-4861-8c3f-02ebd06a44d6

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_37.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HilbertSchmidtContinuousFunctional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
variable [CompleteSpace Wp] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals
theorem _root_.solution {U : α → Wp →L[ℂ] Wp} (hU : Integrable U μ) :
    Integrable (fun a => ContinuousLinearMap.adjoint (U a)) μ := by
  refine hU.congr' (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hU.1) ?_
  exact Filter.Eventually.of_forall fun a => (ContinuousLinearMap.adjoint.norm_map (U a)).symm
end ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals
