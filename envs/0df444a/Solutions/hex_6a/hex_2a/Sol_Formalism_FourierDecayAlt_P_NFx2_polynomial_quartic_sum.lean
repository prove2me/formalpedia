-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx2.polynomial_quartic_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T17:47:12.527234+00:00
-- url     : https://prove2.me/submissions/ca5a0481-8279-4a7c-89c0-6a2dd08c6aa9

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Theorems.hex_65.hex_04.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_const
import Theorems.hex_a9.hex_80.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_mul
import Theorems.hex_59.hex_5d.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_sum
import Theorems.hex_40.hex_07.Thm_Formalism_FourierDecayAlt_P_NFx2_sn_isPF_xEx
import Theorems.hex_37.hex_23.Thm_UpperTheory_Reformulated_B_IsPFSum_isPF_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {L : R.LevelData A P.r}
  {κ : (M.Ty P → ℂ) →ₐ[ℂ] A} {SS : ℕ → A}
namespace Formalism.FourierDecayAlt.P.NFx2
theorem _root_.solution : IsPF fun Y => Q.NFData.S4 (⟨L, κ, SS⟩ : Q.NFData P A) Y := by
  unfold Q.NFData.S4
  exact isPF_sum _ fun l _ => isPF_sum _ fun j _ => isPF_mul (isPF_const _) (sn_isPF_xEx _)
end Formalism.FourierDecayAlt.P.NFx2
