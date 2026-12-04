-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jdr_kap_DG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:23:48.466222+00:00
-- url     : https://prove2.me/submissions/6de3bac0-3906-46ff-a2b0-923f80f34200

import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_69.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MirrorResidueSplittingHolds
import Theorems.hex_26.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_kap_comm_DG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (g : M.Ty P → ℂ) {z : A P (DQ P)} (hz : z ∈ Formalism.FourierDecayAlt.P.MAx3.H.DG P) :
    kap P (DQ P) g * z = z * kap P (DQ P) g := Formalism.FourierDecayAlt.P.MAx3.H.kap_comm_DG P g hz
end Formalism.FourierDecayAlt.P.CutMP
