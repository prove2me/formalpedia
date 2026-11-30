-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B2x5.lev_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T17:14:19.327935+00:00
-- url     : https://prove2.me/submissions/ced7450b-a8d7-4cd1-bb6e-dd7d233345c4

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Theorems.hex_df.hex_65.Thm_Formalism_FourierDecayAlt_P_B2x5_vec_ext
import Theorems.hex_44.hex_1e.Thm_Formalism_FourierDecayAlt_P_B2x5_lifted_vector_first
import Theorems.hex_37.hex_c4.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_iL
import Theorems.hex_ef.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x5_res_lift
import Theorems.hex_65.hex_bf.Thm_Formalism_FourierDecayAlt_P_B2x5_levi_action_first_coordinate
import Theorems.hex_4b.hex_e4.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_act_iL
import Theorems.hex_9f.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_act_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace Formalism.FourierDecayAlt.P.B2x5
theorem _root_.solution (k r' : ℕ) (g : Mat k r') (y : Fin (2 * r' + k + 1) → ℂ) :
    ιLev k 1 r' g *ᵥ liftVec k 1 r' y = liftVec k 1 r' (g *ᵥ y) := by
  apply vec_ext <;> simp [levi_action_first_coordinate, lev_act_res, lev_act_iL, res_lift, lifted_vector_first, lift_iL]
end Formalism.FourierDecayAlt.P.B2x5
