-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.test_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:05.313053+00:00
-- url     : https://prove2.me/submissions/c8e30bef-a4a9-4dc1-84b5-ae66cc839a7f

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution {φ : Mat k r → ℂ} (hφ : IsTestG φ) : ContinuousOn φ (GV k r) := by
  intro g₀ hg₀
  obtain ⟨U, f', hU, hg₀U, hf', hφf⟩ := hφ.1 g₀ hg₀
  have hc : ContinuousAt f' g₀ := hf'.continuousOn.continuousAt (hU.mem_nhds hg₀U)
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (hφf g₀ hg₀U hg₀)
  filter_upwards [inter_mem_nhdsWithin (GV k r) (hU.mem_nhds hg₀U)] with g hg using hφf g hg.2 hg.1
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
