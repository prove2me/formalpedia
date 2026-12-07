-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.inE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:19.385536+00:00
-- url     : https://prove2.me/submissions/9f940f2c-28ca-40fd-bb0b-ff3f327f235c

import Definitions.hex_f3.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdRearrange
import Definitions.hex_03.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
theorem solution (p : α × (β × γ)) : inE p = (p.2.1, (p.1, p.2.2)) := by 
  rfl
