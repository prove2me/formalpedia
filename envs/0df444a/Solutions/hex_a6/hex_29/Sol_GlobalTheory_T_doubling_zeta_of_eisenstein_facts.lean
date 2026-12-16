-- Prove2me | solution 1 for GlobalTheory.T.doubling_zeta_of_eisenstein_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:33:57.872615+00:00
-- url     : https://prove2.me/submissions/9787cc5a-6ba5-4660-a381-4b6ae19414e6

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_79.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMethodOfEisensteinFactsStatement
import Definitions.hex_93.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinResidues_AnisotropicGlobalForms_DmOfHyp
import Definitions.hex_d5.hex_11.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DoublingMethodOfEisensteinFacts
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_91.hex_78.Thm_ResidueKilled_dm_of_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.SiegelEisensteinContinuation → _root_.GlobalTheory.Published.UnusedSlot72 → _root_.GlobalTheory.Published.DoublingMethodLocalZetaIntegrals := by
  first | exact @_root_.ResidueKilled.dm_of_two | exact _root_.ResidueKilled.dm_of_two | (intros; apply _root_.ResidueKilled.dm_of_two <;> assumption)
end _root_.GlobalTheory.T
