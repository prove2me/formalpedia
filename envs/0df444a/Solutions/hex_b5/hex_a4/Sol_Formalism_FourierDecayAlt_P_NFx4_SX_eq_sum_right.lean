-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.eq_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:03:34.060279+00:00
-- url     : https://prove2.me/submissions/b933bf85-3de1-497c-aad9-39876c681a37

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_3a.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sum_Pj
import Theorems.hex_12.hex_a8.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_sum_Pj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par}
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (X : A) : X = ∑ ρ, X * Pj κ ρ := by rw [← Finset.mul_sum, sum_Pj, mul_one]
end Formalism.FourierDecayAlt.P.NFx4.SX
