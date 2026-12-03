-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.NO.mid_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:04:11.876235+00:00
-- url     : https://prove2.me/submissions/c2c2a013-70e5-4cb1-9fec-55750cf0a7d4

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_71.hex_42.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_mul_ne
import Theorems.hex_9d.hex_c2.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_comm_Pj_of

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
theorem _root_.solution {ρ ρ' : M.Ty P} (hne : ρ' ≠ ρ) {B : A} (hB : ∀ f, Commute (d.κ f) B) :
    Pj d ρ' * B * Pj d ρ = 0 := by
  rw [mul_assoc, ← comm_Pj_of d hB ρ, ← mul_assoc, Pj_mul_ne d hne, zero_mul]
end Formalism.FourierDecayAlt.P.NFx4.NO
