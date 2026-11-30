-- Prove2me | solution 1 for PI.PolynomialProperness.GN.polynomial_normInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T11:16:32.595925+00:00
-- url     : https://prove2.me/submissions/b31054cb-dc6e-42ae-87ff-d73ea865a324

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Theorems.hex_4f.hex_ff.Thm_PI_PolynomialProperness_GN_gN_inv
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.GN
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace PI.PolynomialProperness.GN
theorem _root_.solution : C2.NormInv := fun _ _ _ hg => ⟨gN_inv hg, gN_ge_one hg⟩
end PI.PolynomialProperness.GN
