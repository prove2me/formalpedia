-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBJ.Om.eD_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:02.784131+00:00
-- url     : https://prove2.me/submissions/61781d4f-a110-408e-a179-78a6e4865b7f

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
theorem solution (n : ℕ) (q : ((Fin 1 → Fin n → ℂ) × (Fin n → Fin 1 → ℂ)) × (G.UT n → ℂ)) :
    eD n q = (q.1.1 0, q.2, G.upper q.2 *ᵥ fun i => q.1.2 i 0) := by 
  rfl
