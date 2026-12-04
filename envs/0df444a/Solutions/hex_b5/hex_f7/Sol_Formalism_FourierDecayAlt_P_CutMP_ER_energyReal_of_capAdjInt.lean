-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.energyReal_of_capAdjInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:29:44.623897+00:00
-- url     : https://prove2.me/submissions/3ccf0233-aa55-4e02-a832-af0e2976986e

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_4e.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERComm
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Definitions.hex_d9.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERAsm
import Theorems.hex_a1.hex_a7.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_energyReal_of_capAdj
import Theorems.hex_8e.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capAdj_of_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution (hI : CapAdjInt) : Formalism.FourierDecayAlt.P.CutMP.EnergyReal :=
  energyReal_of_capAdj (capAdj_of_int hI)
end Formalism.FourierDecayAlt.P.CutMP.ER
