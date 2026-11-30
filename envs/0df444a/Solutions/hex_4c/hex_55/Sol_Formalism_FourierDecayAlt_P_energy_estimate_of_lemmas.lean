-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.energy_estimate_of_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:38:23.031496+00:00
-- url     : https://prove2.me/submissions/6c126f13-3bfc-45db-9b4b-cfd69c7115bf

import Definitions.hex_67.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2ConstMul
import Definitions.hex_61.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cauchy
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Theorems.hex_86.hex_e7.Thm_Formalism_FourierDecayAlt_P_LEx1_absorb
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_89.hex_5e.Thm_Formalism_FourierDecayAlt_P_LEx1_coefIntegrable
import Theorems.hex_59.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_csTerm
import Theorems.hex_c5.hex_6b.Thm_Formalism_FourierDecayAlt_P_LEx1_cutTheta
import Theorems.hex_f9.hex_53.Thm_Formalism_FourierDecayAlt_P_LEx1_domConv
import Theorems.hex_64.hex_c5.Thm_Formalism_FourierDecayAlt_P_LEx1_eFinite
import Theorems.hex_8d.hex_b1.Thm_Formalism_FourierDecayAlt_P_LEx1_energyStep
import Theorems.hex_6e.hex_61.Thm_Formalism_FourierDecayAlt_P_LEx1_fatouStep
import Theorems.hex_67.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_geomSum
import Theorems.hex_96.hex_b2.Thm_Formalism_FourierDecayAlt_P_LEx1_leibniz
import Theorems.hex_2c.hex_da.Thm_Formalism_FourierDecayAlt_P_LEx1_markovTerm
import Theorems.hex_6f.hex_63.Thm_Formalism_FourierDecayAlt_P_LEx1_shiftBound
import Theorems.hex_f4.hex_53.Thm_Formalism_FourierDecayAlt_P_LEx1_stepClaimFromSteps_full
import Theorems.hex_2d.hex_0f.Thm_Formalism_FourierDecayAlt_P_LEx1_termBound
import Theorems.hex_f8.hex_6d.Thm_Formalism_FourierDecayAlt_P_LEx1_termZero
import Theorems.hex_26.hex_51.Thm_Formalism_FourierDecayAlt_P_LEx1_thetaBound
import Theorems.hex_21.hex_15.Thm_Formalism_FourierDecayAlt_P_LEx1_thetaForm
import Theorems.hex_44.hex_b6.Thm_Formalism_FourierDecayAlt_P_LEx1_thetaLimit
import Theorems.hex_6f.hex_21.Thm_Formalism_FourierDecayAlt_P_LEx1_thetaRange
import Theorems.hex_a1.hex_4f.Thm_Formalism_FourierDecayAlt_P_LEx1_thetaSmooth
import Theorems.hex_21.hex_fe.Thm_Formalism_FourierDecayAlt_P_LEx1_uniformBound
import Theorems.hex_0e.hex_cb.Thm_Formalism_FourierDecayAlt_P_cauchy_theta_identity
import Theorems.hex_e0.hex_8c.Thm_Formalism_FourierDecayAlt_P_markov_inequality_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.LE.StepClaim :=
  Formalism.FourierDecayAlt.P.LEx1.stepClaimFromSteps_full Formalism.FourierDecayAlt.P.cauchy_theta_identity Formalism.FourierDecayAlt.P.markov_inequality_vector
    Formalism.FourierDecayAlt.P.LEx1.thetaForm Formalism.FourierDecayAlt.P.LEx1.thetaRange Formalism.FourierDecayAlt.P.LEx1.thetaSmooth Formalism.FourierDecayAlt.P.LEx1.thetaBound
    Formalism.FourierDecayAlt.P.LEx1.thetaLimit Formalism.FourierDecayAlt.P.LEx1.cutTheta Formalism.FourierDecayAlt.P.LEx1.leibniz Formalism.FourierDecayAlt.P.LEx1.termZero
    Formalism.FourierDecayAlt.P.LEx1.coefIntegrable Formalism.FourierDecayAlt.P.LEx1.adj Formalism.FourierDecayAlt.P.LEx1.eFinite Formalism.FourierDecayAlt.P.LEx1.csTerm
    Formalism.FourierDecayAlt.P.LEx1.shiftBound Formalism.FourierDecayAlt.P.LEx1.markovTerm Formalism.FourierDecayAlt.P.LEx1.termBound Formalism.FourierDecayAlt.P.LEx1.geomSum
    Formalism.FourierDecayAlt.P.LEx1.energyStep Formalism.FourierDecayAlt.P.LEx1.absorb Formalism.FourierDecayAlt.P.LEx1.uniformBound Formalism.FourierDecayAlt.P.LEx1.fatouStep
    Formalism.FourierDecayAlt.P.LEx1.domConv
end Formalism.FourierDecayAlt.P
