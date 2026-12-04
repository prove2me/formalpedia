-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.analytic_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:13:10.196468+00:00
-- url     : https://prove2.me/submissions/56c9a5c7-f2a1-4318-950d-f5fc9a3f4bdd

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_5a.hex_7a.Thm_Formalism_FourierDecayAlt_P_analytic_leibniz
import Theorems.hex_49.hex_fa.Thm_Formalism_FourierDecayAlt_P_analytic_coordinates
import Theorems.hex_bf.hex_0a.Thm_Formalism_FourierDecayAlt_P_analytic_commutation
import Theorems.hex_41.hex_b6.Thm_Formalism_FourierDecayAlt_P_analytic_units_hold
import Theorems.hex_4b.hex_8d.Thm_Formalism_FourierDecayAlt_P_analytic_nontrivial
import Theorems.hex_c2.hex_b2.Thm_Formalism_FourierDecayAlt_P_analytic_laws_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AnLaws :=
  analytic_laws_of_parts analytic_leibniz analytic_coordinates analytic_commutation analytic_units_hold
    analytic_nontrivial
end Formalism.FourierDecayAlt.P
