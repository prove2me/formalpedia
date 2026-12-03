-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.model_frame_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:46.483616+00:00
-- url     : https://prove2.me/submissions/789df5c5-5199-4c62-a3dc-49602a21b216

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ModelFrameDOfParts := by
  intro hSign hQ hQS hCPos hCPosCut hFA hFW hCD hTy hR hCA hAJ hLE hLS hSt P hP l hl hlk D hD
  obtain ⟨L, hL⟩ := hLE P D hD
  have hstar := hLS P D hD L hL
  have hst := hSt P hP D hD l L hL
  refine ⟨L, hL, hstar, hst, ?_⟩
  intro S _ _ w hw
  have hadm : Fr.admitted (startM P D l) w := (hAJ P D l S w).2 (hCA hSign hQ hQS hTy hR P hP l hl hlk S w hw)
  obtain ⟨-, -, f1, -, -⟩ := hFW (A P D) S P.r L (startM P D l) w hstar hst hadm
  refine ⟨hFA (A P D) S P.r L (startM P D l) w hstar hst hadm, f1, ?_, ?_⟩
  · exact (hCD (A P D) S P.r L (startM P D l) (M.Ty P) (kap P D) (M.x0 P l) (fun _ => rfl) (fun _ => rfl) w).2.2
  · intro e π
    exact hCPosCut hSign hQ hQS hCPos S P.k P.u P.u' (M.rho P π) l P.T P.T' w hl hlk (hTy P hP π)
      hP.T_pos hP.T'_pos hw.2.1 hw.2.2 e
end Formalism.FourierDecayAlt.P
