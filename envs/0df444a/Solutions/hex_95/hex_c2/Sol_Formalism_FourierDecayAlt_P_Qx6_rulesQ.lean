-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.rulesQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:59:53.940237+00:00
-- url     : https://prove2.me/submissions/f1e3de8c-cddc-45fd-bf2f-c655a54b6cf0

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_e1.hex_f7.Thm_Formalism_FourierDecayAlt_P_generator_action_preserved
import Theorems.hex_2e.hex_71.Thm_Formalism_FourierDecayAlt_P_generator_gl_level
import Theorems.hex_98.hex_eb.Thm_Formalism_FourierDecayAlt_P_left_action_rule
import Theorems.hex_6a.hex_c4.Thm_Formalism_FourierDecayAlt_P_quantum_minor_left_hermitian
import Theorems.hex_ce.hex_e1.Thm_Formalism_FourierDecayAlt_P_right_action_rule
import Theorems.hex_79.hex_f0.Thm_Formalism_FourierDecayAlt_P_torus_action_rule
import Theorems.hex_b3.hex_18.Thm_Formalism_FourierDecayAlt_P_weyl_level_element_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
open Matrix Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : Rules :=
  ⟨Formalism.FourierDecayAlt.P.generator_gl_level, Formalism.FourierDecayAlt.P.generator_action_preserved, Formalism.FourierDecayAlt.P.quantum_minor_left_hermitian,
    Formalism.FourierDecayAlt.P.right_action_rule, Formalism.FourierDecayAlt.P.left_action_rule, Formalism.FourierDecayAlt.P.torus_action_rule,
    Formalism.FourierDecayAlt.P.weyl_level_element_properties⟩
end Formalism.FourierDecayAlt.P.Qx6
