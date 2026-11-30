-- Prove2me | solution 1 for GlobalTheory.DSProj.inner_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:23:39.119149+00:00
-- url     : https://prove2.me/submissions/7cb62e85-57ef-4e27-9549-901443f51f1b

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarJacLeExpStatement
import Definitions.hex_66.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix MeasureTheory
open GlobalTheory GlobalTheory.DSProj
variable {p q : ℕ}
variable {T : GrpData p q}
namespace GlobalTheory.DSProj
theorem _root_.solution (U : URep T) (g : T.G) (x y : U.H) : inner ℂ (U.π g x) (U.π g y) = inner ℂ x y :=
  (LinearIsometry.mk (U.π g).toLinearMap (U.isom g)).inner_map_map x y
end GlobalTheory.DSProj
