-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.radM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:09:46.568167+00:00
-- url     : https://prove2.me/submissions/4db061dc-0032-4134-8e78-3655133fbf31

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_dd.hex_3b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatCap
import Theorems.hex_ee.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_GrpMA_mirror_residue_first_move
import Theorems.hex_9a.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_jDRRadM_of_parts
import Theorems.hex_13.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutMP_jDRvConseq_of
import Theorems.hex_f0.hex_6f.Thm_Formalism_FourierDecayAlt_P_CutMP_mirror_residue_beta_holds
import Theorems.hex_1f.hex_de.Thm_Formalism_FourierDecayAlt_P_CutMP_mirror_residue_continuity
import Theorems.hex_f1.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_mirror_residue_second_move
import Theorems.hex_0f.hex_b2.Thm_Formalism_FourierDecayAlt_P_CutMP_mirror_residue_top_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution : JDRRadM :=
  jDRRadM_of_parts mirror_residue_beta_holds mirror_residue_top_holds GrpMA.mirror_residue_first_move mirror_residue_second_move (jDRvConseq_of mirror_residue_continuity)
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
