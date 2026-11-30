-- Prove2me | solution 1 for GlobalTheory.AmpOrb.meas_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:00.987375+00:00
-- url     : https://prove2.me/submissions/2da32f0f-6c9d-4688-a3b0-4320eb362270

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrable
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
import Theorems.hex_10.hex_eb.Thm_Formalism_FourierDecayAlt_P_B7_measurable_invM
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_SgInf_measurable_invM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpOrb
variable {k r : ℕ}
namespace GlobalTheory.AmpOrb
theorem _root_.solution {α : Type} [MeasurableSpace α] {f : α → Mt k r} (hf : Measurable f) :
    Measurable (fun x => (Matrix.of.symm (Matrix.of (f x))⁻¹ : Mt k r)) :=
  Formalism.FourierDecayAlt.P.B7.measurable_invM.comp hf
end GlobalTheory.AmpOrb
