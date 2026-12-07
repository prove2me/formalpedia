-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_trace_eq_of_491336e294df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:43:11.851233+00:00
-- url     : https://prove2.me/submissions/b380fca5-8438-45ce-bd9f-43a4d862b826

import Mathlib
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_04.hex_ba.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmStatements
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
import Theorems.hex_06.hex_64.Thm_GroundTheory_Global_Quadratic_algebraMap_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
open NumberField Module Polynomial
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {d : ℕ} {x : K}
namespace GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
theorem _root_.solution (y : K) (q : ℚ) (h : y + GroundTheory.Global.Quadratic.conj K y = algebraMap ℚ K q) :
    Algebra.trace ℚ K y = q :=
  (algebraMap ℚ K).injective (by rw [GroundTheory.Global.Quadratic.algebraMap_trace, h])
end GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
