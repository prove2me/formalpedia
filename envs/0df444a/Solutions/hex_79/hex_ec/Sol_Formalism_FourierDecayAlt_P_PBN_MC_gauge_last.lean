-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBN.MC.gauge_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:49:07.14063+00:00
-- url     : https://prove2.me/submissions/8bfd4d27-05b5-4574-b24f-279cb666bf72

import Definitions.hex_20.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainX1
import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)
namespace Formalism.FourierDecayAlt.P.PBN.MC
theorem _root_.solution (c : Fin r → ℂ) :
    (∏ a : Fin r, (if a.val < (Fin.last r).val then ‖c a‖ ^ (Mdim k r a - 1) else 1)) =
      ∏ a : Fin r, ‖c a‖ ^ (Mdim k r a - 1) :=
  Finset.prod_congr rfl fun a _ => if_pos a.isLt
end Formalism.FourierDecayAlt.P.PBN.MC
