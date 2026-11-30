-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.haarUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:30:24.868529+00:00
-- url     : https://prove2.me/submissions/e216b6ad-664d-4ffe-a2ab-e491ed738971

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp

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
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution (hSF : HaarUniqueSF) {k r : ℕ} {U : Set (Mat k r)} {μ₀ μ : Measure (Mt k r)}
    (hU : IsClosedSubgroup U) (h₀ : Formalism.FourierDecayAlt.B.IsHaarOn U μ₀) (hμ : Formalism.MainNotions.S.IsHaarOn U μ) :
    Formalism.FourierDecayAlt.B.IsHaarOn U μ := by
  obtain ⟨c, hc0, rfl⟩ := hSF k r U μ₀ μ hU h₀ hμ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.smul_apply, h₀.conc, smul_zero]
  · intro a ha
    rw [Measure.map_smul, h₀.left a ha]
  · intro a ha
    rw [Measure.map_smul, h₀.right a ha]
  · intro K hK
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (h₀.finite_compact K hK)
  · exact smul_ne_zero hc0 h₀.ne_zero
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
