-- Prove2me | solution 1 for GlobalTheory.SgInf.AmpJ.measurable_mulP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:21:07.8619+00:00
-- url     : https://prove2.me/submissions/1adfa181-2ac2-4b60-ab35-61190f387c7a

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
import Theorems.hex_b1.hex_cf.Thm_GlobalTheory_SgInf_AmpJ_continuous_mulP
import Theorems.hex_59.hex_53.Thm_GlobalTheory_ProdHaar_continuous_mulP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
namespace GlobalTheory.SgInf.AmpJ
theorem _root_.solution : Measurable (mulP : Mt k r × Mt k r → Mt k r) := continuous_mulP.measurable
end GlobalTheory.SgInf.AmpJ
