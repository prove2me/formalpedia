-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.star_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:24.233592+00:00
-- url     : https://prove2.me/submissions/e02f19d6-de54-4d2c-8967-6def36451799

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_10.hex_eb.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) (l : ℕ) (ρ ρ' : M.Ty P) :
    Pj d ρ * star (d.SS l) * Pj d ρ' = star (Pj d ρ' * d.SS l * Pj d ρ) := by
  rw [star_mul, star_mul, Pj_star hRel, Pj_star hRel, mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4.NO
