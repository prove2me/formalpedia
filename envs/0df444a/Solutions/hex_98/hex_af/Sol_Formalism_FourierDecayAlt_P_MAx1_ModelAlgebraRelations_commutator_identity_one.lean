-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.commutator_identity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:45.378912+00:00
-- url     : https://prove2.me/submissions/ae79bfef-0025-486e-95e7-c3701000c700

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_35.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc1
import Theorems.hex_17.hex_d7.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lca
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc
import Theorems.hex_a0.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx6_lc1
import Theorems.hex_90.hex_c8.Thm_Formalism_FourierDecayAlt_P_Mx6_lca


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
theorem _root_.solution (N c g G X L L' : B) (α β : ℂ)
    (hNg : N * g = g * N + g * c) (hNX : N * X = X * N)
    (hgG : g * G = 1) (hGg : G * g = 1) (hcg : c * g = g * c)
    (hXg : X * g = g * X) (hXG : X * G = G * X) (hXc : X * c = c * X)
    (hLg : L * g = g * L) (hLg' : L' * g = g * L')
    (h1 : (α - β) • (X * L' - L' * X) = -(X * (L - L'))) :
    (α - β) • (g * X * (-N - β • c + G * L') - (-N - β • c + G * L') * (g * X)) =
      -(g * X * ((-N - α • c + G * L) - (-N - β • c + G * L'))) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_neg, smul_smul, mul_assoc, neg_neg, hNg, lca hNg, hNX, lc hNX, hgG, lc1 hgG, hGg, lc1 hGg, hcg, lc hcg,
    hXg, lc hXg, hXG, lc hXG, hXc, lc hXc, hLg, lc hLg, hLg', lc hLg'] at h1 ⊢
  linear_combination (norm := module) h1
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
