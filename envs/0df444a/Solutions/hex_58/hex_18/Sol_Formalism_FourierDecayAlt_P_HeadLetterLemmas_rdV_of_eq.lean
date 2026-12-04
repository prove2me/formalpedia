-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.HeadLetterLemmas.rdV_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:53.253394+00:00
-- url     : https://prove2.me/submissions/e42485f2-ddc9-4699-930e-d5ed11ec2b10

import Definitions.hex_8a.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleOfEq
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c3.hex_50.Thm_Formalism_FourierDecayAlt_Q_QRR_dag_smul
import Theorems.hex_6f.hex_2c.Thm_Formalism_FourierDecayAlt_Q_QRR_exp_mem_nlev
import Theorems.hex_04.hex_d1.Thm_Formalism_FourierDecayAlt_Q_QRR_hasDerivAt_psi
import Theorems.hex_ac.hex_1a.Thm_Formalism_FourierDecayAlt_Q_QRR_pat_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HeadLetterLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBG
variable {k r : ℕ}
open Formalism.FourierDecayAlt.Q.QRR
namespace Formalism.FourierDecayAlt.P.HeadLetterLemmas
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (z' : Fin (2 * r + k + 1) → ℂ)
    (hz : inWb k r z') (Φ : Q.Mx k r → E) (g : Q.Mx k r)
    (hΦ : ∀ n ∈ QuantumDeterminants.Nset k r, Φ (g * n) = psi k r z' cStd n • Φ g)
    (l : Fin r) (X : Q.Mx k r) (hX : Pat k r l X) (hS : dag k r X = -X) :
    RdV X Φ g = (ell k r z' X - star (ell k r z' X)) • Φ g := by
  unfold RdV
  have hfun : (fun t : ℝ => Φ (g * NormedSpace.exp ((t : ℂ) • X))) =
      fun t : ℝ => psi k r z' cStd (NormedSpace.exp ((t : ℂ) • X)) • Φ g := by
    funext t
    apply hΦ
    apply (exp_mem_nlev (pat_smul _ hX) _).1
    rw [dag_smul, hS, Complex.star_def, Complex.conj_ofReal, smul_neg]
  rw [hfun]
  exact ((hasDerivAt_psi z' hz X).smul_const (Φ g)).deriv
end Formalism.FourierDecayAlt.P.HeadLetterLemmas
