-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.meas_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:36.117694+00:00
-- url     : https://prove2.me/submissions/922d0ba4-c1f0-470b-8e7c-7523a5196cd6

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_6d.hex_c5.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_continuousOn
import Theorems.hex_f8.hex_9f.Thm_Formalism_MainNotions_LeviCoordinates_isClosed_unitary_group
import Theorems.hex_5d.hex_d5.Thm_Formalism_MainNotions_LeviCoordinates_BData_ae_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) (v : X.H) : AEStronglyMeasurable (fun y => X.σ (Matrix.of y) v) X.μG := by
  have hc : ContinuousOn (fun y : Formalism.QuantumDeterminants.Mt X.k X.r => X.σ (Matrix.of y) v) {y | Matrix.of y ∈ X.G} :=
    discrete_series_continuousOn hX.2.1 v
  have hm : MeasurableSet {y : Formalism.QuantumDeterminants.Mt X.k X.r | Matrix.of y ∈ X.G} :=
    (show IsClosed {y : Formalism.QuantumDeterminants.Mt X.k X.r | Matrix.of y ∈ X.G} from isClosed_unitary_group X.k X.r).measurableSet
  have := hc.aestronglyMeasurable (μ := X.μG) hm
  have hae : ∀ᵐ y ∂X.μG, y ∈ {y : Formalism.QuantumDeterminants.Mt X.k X.r | Matrix.of y ∈ X.G} := ae_mem hX
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at this
end Formalism.MainNotions.LeviCoordinates.BData
