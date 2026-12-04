-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gr.jetExists_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:43.417326+00:00
-- url     : https://prove2.me/submissions/34ecfe0a-1766-4c54-9094-3245efa22065

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gr
theorem _root_.solution (r : ℕ) (TT : ℝ) (u : MA.Qp r TT → ℂ) (hu : u ∈ smSubM r TT ⊤) (q : MA.Qp r TT) :
    ∃ g : MA.SmQ r TT, JetEq ⊤ q g.1 u :=
  ⟨⟨u, hu⟩, fun _ _ => rfl⟩
end Formalism.FourierDecayAlt.P.CutMP.Gr
