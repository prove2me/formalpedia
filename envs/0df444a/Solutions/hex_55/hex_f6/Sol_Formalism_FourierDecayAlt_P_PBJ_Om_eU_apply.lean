-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.eU_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:31:48.899406+00:00
-- url     : https://prove2.me/submissions/c4e2abe6-1662-42cb-bebc-dd78c10de9a5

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
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution {m : ℕ} (σ : Equiv.Perm (Fin m)) [IsEmpty (U.LW σ)] (η : U.XiH m 0 σ) : eU σ η = η.2.2 := rfl
end Formalism.FourierDecayAlt.P.PBJ.Om
