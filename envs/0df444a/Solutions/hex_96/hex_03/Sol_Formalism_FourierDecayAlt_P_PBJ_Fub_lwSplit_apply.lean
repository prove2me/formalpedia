-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.lwSplit_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:33:32.619578+00:00
-- url     : https://prove2.me/submissions/f538f274-7db4-4b38-a73a-a087420c86bb

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (v : U.LW (sigQ σh σb) → ℂ) :
    lwSplit σh σb v = ((v1 σh σb v, Matrix.of.symm (Am σh σb v)), v2 σh σb v) := by
  rfl
end Formalism.FourierDecayAlt.P.PBJ.Fub
