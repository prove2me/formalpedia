-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBASM.thrPos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:36.755658+00:00
-- url     : https://prove2.me/submissions/501e698e-e944-4982-a6b6-00edb1a886a2

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_75.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
import Theorems.hex_22.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBASM_thrS_pos
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField
noncomputable section
theorem solution : ThresholdsPositive := by
  intro Cb
  refine ⟨1, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S p f χ A₀ hB b s v _ _
  exact thrS_pos one_pos hB b s v
