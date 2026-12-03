-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.commutator_identity_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:57:52.805818+00:00
-- url     : https://prove2.me/submissions/55b328a2-f79c-4ebe-ac32-b45abb8f8e65

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_1d.hex_25.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lcs
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc
import Theorems.hex_c4.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_lcs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
variable {B : Type*} [Ring B] [Algebra ℂ B]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
theorem _root_.solution (N c G X L L' : B) (α β q : ℂ)
    (hNG : N * G = G * N - c * G) (hNX : N * X = X * N)
    (hGc : G * c = c * G)
    (hXG : X * G = G * X) (hXc : X * c = c * X)
    (hLG : L * G = G * L) (hLG' : L' * G = G * L')
    (h1 : (α - β) • (X * L' - L' * X) = X * (L - L')) :
    (α - β) • (q • (G * X) * (-N - β • c + G * L') - (-N - β • c + G * L') * (q • (G * X))) =
      q • (G * X) * ((-N - α • c + G * L) - (-N - β • c + G * L')) := by
  have h1' := congrArg (fun x => q • (G * (G * x))) h1
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_neg, smul_smul, mul_assoc, neg_neg, hNG, lcs hNG, hNX, lc hNX, hGc, lc hGc,
    hXG, lc hXG, hXc, lc hXc, hLG, lc hLG, hLG', lc hLG'] at h1' ⊢
  linear_combination (norm := module) h1'
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
