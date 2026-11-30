-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.inE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:41.349441+00:00
-- url     : https://prove2.me/submissions/58ae35ee-8d6f-43a8-9e3f-5b169e5587e6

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
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE
theorem _root_.solution (p : α × (β × γ)) : inE p = (p.2.1, (p.1, p.2.2)) := rfl
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE
