-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.omega_polynomial_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:28:56.336769+00:00
-- url     : https://prove2.me/submissions/d7ef4240-3483-427d-9e68-977e9e1f4d18

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Theorems.hex_3f.hex_cc.Thm_Formalism_FourierDecayAlt_P_TLC_om_facts_of
import Theorems.hex_92.hex_72.Thm_Formalism_FourierDecayAlt_P_TLC_om_cell
import Theorems.hex_79.hex_9b.Thm_Formalism_FourierDecayAlt_P_TLC_omp_poly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.TLC
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : TL.OmFacts := by
  exact om_facts_of (fun k r Wp Wq _ _ _ _ _ Bs B0 _ j => omp_poly Bs B0 j)
    (fun k r Wp Wq _ _ _ _ _ Bs B0 _ x hx j => om_cell Bs x hx j)
end Formalism.FourierDecayAlt.P
