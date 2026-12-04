-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TVG.toda_group_action_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:33:40.963129+00:00
-- url     : https://prove2.me/submissions/28613876-a96f-4409-ba94-b741d9a33e7d

import Definitions.hex_de.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrp
import Definitions.hex_a0.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVRules
import Definitions.hex_f2.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVChain
import Definitions.hex_ea.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrpAll
import Theorems.hex_3a.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_tVGrp_of
import Theorems.hex_97.hex_94.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_mirror_chain_expansion_holds
import Theorems.hex_76.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_mirror_left_rule_cell_holds
import Theorems.hex_8c.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_mirror_right_rule_holds
import Theorems.hex_1a.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_TVG_mirror_torus_cell_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.TVG
theorem _root_.solution : TVGrp :=
  tVGrp_of mirror_right_rule_holds mirror_left_rule_cell_holds mirror_torus_cell_holds mirror_chain_expansion_holds
end Formalism.FourierDecayAlt.P.CutMP.TVG
