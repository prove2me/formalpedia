-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx2.polynomial_raising
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T17:21:52.458505+00:00
-- url     : https://prove2.me/submissions/a2e688e5-6085-4d28-babe-dcc5ce105e91

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Theorems.hex_65.hex_04.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_const
import Theorems.hex_da.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_sub
import Theorems.hex_a9.hex_80.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_mul
import Theorems.hex_c6.hex_a3.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_algebraMap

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
theorem _root_.solution : IsPF fun Y => L.m0 Y := by
  have e : (fun Y => L.m0 Y) = fun Y => -L.nabs - algebraMap ℂ A ((X - C (1 / 2 : ℂ)).eval Y) * (L.ζ * L.GGi) := by
    funext Y; simp [R.LevelData.m0]
  rw [e]; exact isPF_sub (isPF_const _) (isPF_mul (isPF_algebraMap _) (isPF_const _))
end Formalism.FourierDecayAlt.P.NFx2
