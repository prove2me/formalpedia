-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.lintegral_pmat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:47:53.213831+00:00
-- url     : https://prove2.me/submissions/4694e54b-6ea7-473b-aa79-ee2d2a9f5f67

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_5d.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBound
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (ε : Fin n → Bool) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ H : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞,
      ∫⁻ z : PCoord ε → ℂ, H (pmat z) ≤ c * ∫⁻ B : Pt ε → Qt ε → ℂ, H (pOfB ε B) := by
  let e : (Pt ε → Qt ε → ℂ) ≃L[ℝ] (PCoord ε → ℂ) := (phiL ε).toContinuousLinearEquiv
  let eM := e.toHomeomorph.toMeasurableEquiv
  have h1 : ∀ _ : Pt ε, (volume : Measure (Qt ε → ℂ)).IsAddHaarMeasure := fun _ => inferInstance
  have h2 : ∀ _ : Pt ε, SigmaFinite (volume : Measure (Qt ε → ℂ)) := fun _ => inferInstance
  have h3 : ∀ _ : Pt ε, MeasurableAdd (Qt ε → ℂ) := fun _ => inferInstance
  have h0 : (volume : Measure (Pt ε → Qt ε → ℂ)).IsAddHaarMeasure := inferInstance
  have : (Measure.map eM (volume : Measure (Pt ε → Qt ε → ℂ))).IsAddHaarMeasure :=
    ContinuousLinearEquiv.isAddHaarMeasure_map e volume
  have hv := Measure.isAddLeftInvariant_eq_smul (volume : Measure (PCoord ε → ℂ))
    (Measure.map eM (volume : Measure (Pt ε → Qt ε → ℂ)))
  refine ⟨((volume : Measure (PCoord ε → ℂ)).addHaarScalarFactor
    (Measure.map eM (volume : Measure (Pt ε → Qt ε → ℂ))) : ℝ≥0∞), ENNReal.coe_ne_top, fun H => le_of_eq ?_⟩
  conv_lhs => rw [hv]
  rw [lintegral_smul_measure, lintegral_map_equiv]
  congr 2
  funext B
  show H (pmat (phiF ε B)) = _
  rw [pmat_phiF]
end ReciprocityTheory.ChartRestriction.DS.S7
