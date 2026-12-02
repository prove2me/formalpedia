-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.kbs_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:36:47.450634+00:00
-- url     : https://prove2.me/submissions/c79274d7-dad4-45d9-8c7e-f7df53292ee7

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_2c.hex_c2.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatKBSOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution (R n N o A : ℝ) (hR : 0 ≤ R) (hn : 1 ≤ n) (hN : 0 ≤ N) (ho : o ≤ N * n)
    (hA : 18 * (R + 1) ^ 4 * (N * n ^ 2 + n ^ 3) ≤ A) : 12 * (R + 1) * n ^ 2 + 6 * R * o + 0 ≤ A := by
  have hρ4 : R + 1 ≤ (R + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn (by norm_num)
  have hn23 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by norm_num)
  have h1 : (R + 1) * n ^ 2 ≤ (R + 1) ^ 4 * n ^ 3 := mul_le_mul hρ4 hn23 (by positivity) (by positivity)
  have h2 : R * o ≤ (R + 1) ^ 4 * (N * n ^ 2) :=
    calc R * o ≤ R * (N * n) := mul_le_mul_of_nonneg_left ho hR
      _ ≤ (R + 1) ^ 4 * (N * n ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hn2 hN) (by positivity) (by positivity)
  have h3 : 0 ≤ (R + 1) ^ 4 * n ^ 3 := by positivity
  have h4 : 0 ≤ (R + 1) ^ 4 * (N * n ^ 2) := by positivity
  nlinarith
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
