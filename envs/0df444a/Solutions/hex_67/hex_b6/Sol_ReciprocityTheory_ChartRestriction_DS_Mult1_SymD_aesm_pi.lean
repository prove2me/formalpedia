-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymD.aesm_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:59:49.435366+00:00
-- url     : https://prove2.me/submissions/0956a819-4001-451c-8455-a0dbf45e734f

import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
import Definitions.hex_8a.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PiInvApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymD
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
  ReciprocityTheory.ChartRestriction.DS.Mult1.SymB ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymD
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (hclW : IsClosed (UWset k r D.z)) :
    AEStronglyMeasurable (fun x : Mt k r => D.π (Matrix.of x)) D.μW := by
  have hof : Continuous (⇑(Matrix.of : Mt k r ≃ Mat k r)) := by exact continuous_id
  have h : ContinuousOn (fun x : Mt k r => D.π (Matrix.of x)) (Matrix.of ⁻¹' UWset k r D.z) :=
    D.π_cont.comp hof.continuousOn (Set.mapsTo_preimage _ _)
  have h2 := h.aestronglyMeasurable (μ := D.μW) (hclW.preimage hof).measurableSet
  have hae : ∀ᵐ x ∂D.μW, x ∈ (Matrix.of ⁻¹' UWset k r D.z : Set (Mt k r)) :=
    ae_iff.2 (measure_mono_null (fun x hx => hx) D.haarW.conc)
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h2
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymD
