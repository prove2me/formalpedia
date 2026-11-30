-- Prove2me | solution 1 for UpperTheory.Reformulated.B.P6.r03a.integer_smul_eq_algebraMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:23:50.192176+00:00
-- url     : https://prove2.me/submissions/5cbbbee2-2de1-445d-8b81-503422604f37

import Mathlib
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r03a
namespace UpperTheory.Reformulated.B.P6.r03a
theorem _root_.solution {K : Type} [Field K] [NumberField K] {n : ℕ}
    (r : NumberField.RingOfIntegers K) (x : Fin n → K) :
    r • x = (algebraMap (NumberField.RingOfIntegers K) K r) • x :=
  (algebraMap_smul K r x).symm
end UpperTheory.Reformulated.B.P6.r03a
