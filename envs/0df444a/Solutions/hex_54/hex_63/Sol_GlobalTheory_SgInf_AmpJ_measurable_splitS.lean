-- Prove2me | solution 1 for GlobalTheory.SgInf.AmpJ.measurable_splitS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:30:19.492376+00:00
-- url     : https://prove2.me/submissions/117f8318-c89e-40ee-a4d9-2b1dd16ea698

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_SgInf_AmpJ_continuous_hPart
import Theorems.hex_76.hex_d0.Thm_GlobalTheory_SgInf_AmpJ_measurable_mulP
import Theorems.hex_56.hex_06.Thm_GlobalTheory_HaarInversion_measurable_invM
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_SgInf_measurable_invM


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
theorem _root_.solution : Measurable (splitS : Mt k r → Mt k r × Mt k r) := by
  have h0 : Measurable (α := Mt k r) (β := Mt k r) (fun s => hPart k r (Matrix.of s)) :=
    continuous_hPart.measurable
  have h1 : Measurable (fun s : Mt k r => (invM (hPart k r (Matrix.of s)), s)) :=
    (measurable_invM.comp h0).prodMk measurable_id
  exact h0.prodMk (measurable_mulP.comp h1)
end GlobalTheory.SgInf.AmpJ
