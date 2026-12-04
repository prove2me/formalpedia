-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gr.fflM_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:14.365019+00:00
-- url     : https://prove2.me/submissions/558d9697-b157-4053-bef4-f617f552e36c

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.Gr
theorem _root_.solution {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
    (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (π : Q.Mx k r → (Wp →L[ℂ] Wp)) (π' : Q.Mx k r → (Wq →L[ℂ] Wq))
    (i : Fin (r + 1)) (Dm : Set (Q.Mx k r)) : FFlM ⊤ k r z z' π π' i Dm = Q.FFl k r z z' π π' i Dm := rfl
end Formalism.FourierDecayAlt.P.CutMP.Gr
