-- Prove2me | solution 1 for Formalism.ThetaLiftIndependence.final_gaussOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T12:34:32.565138+00:00
-- url     : https://prove2.me/submissions/aa6a9f7a-3582-475b-a39f-dd7b0f99b8b4

import Definitions.hex_66.hex_a0.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_OrbitSum
import Definitions.hex_ed.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Ipindep
import Definitions.hex_89.hex_94.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ChainScalar
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_9c.hex_d9.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_GaussOp
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
import Definitions.hex_13.hex_7d.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_EigenSwap
import Definitions.hex_f5.hex_20.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_FFPlancherel
import Definitions.hex_d6.hex_8b.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_DetSwap
import Definitions.hex_9f.hex_94.Def_Formalism_ThetaLiftIndependence_FinalThetaLiftAMFKIndep
import Theorems.hex_c4.hex_59.Thm_Formalism_ThetaLiftIndependence_gaussOp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ThetaLiftIndependence
namespace Formalism.ThetaLiftIndependence
theorem _root_.solution : GaussOp := gaussOp_eq
end Formalism.ThetaLiftIndependence
