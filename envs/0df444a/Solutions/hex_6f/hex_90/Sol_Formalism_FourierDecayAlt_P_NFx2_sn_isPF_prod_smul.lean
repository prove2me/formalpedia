-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx2.sn_isPF_prod_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T16:42:23.907973+00:00
-- url     : https://prove2.me/submissions/82e3c413-de1d-4454-a4ad-5184bbe18eca

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Theorems.hex_1a.hex_dd.Thm_Formalism_FourierDecayAlt_P_NFx2_isPF_smul_fun
import Theorems.hex_90.hex_1c.Thm_Formalism_FourierDecayAlt_P_NFx2_sn_prod_eval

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
theorem _root_.solution (s : Finset ℕ) (c : ℕ → ℂ) {f : ℂ → A} (hf : IsPF f) :
    IsPF fun Y => (∏ i ∈ s, (Y + c i)) • f Y := by
  have e : (fun Y => (∏ i ∈ s, (Y + c i)) • f Y) = fun Y => (∏ i ∈ s, (X + C (c i))).eval Y • f Y :=
    funext fun Y => by rw [sn_prod_eval]
  rw [e]; exact isPF_smul_fun _ hf
end Formalism.FourierDecayAlt.P.NFx2
