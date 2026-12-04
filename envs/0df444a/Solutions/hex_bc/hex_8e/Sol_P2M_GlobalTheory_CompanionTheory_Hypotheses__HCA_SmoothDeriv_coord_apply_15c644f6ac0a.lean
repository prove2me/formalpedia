-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_coord_apply_15c644f6ac0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:07:00.327487+00:00
-- url     : https://prove2.me/submissions/86297842-b386-48de-95cb-c8249c49bd0a

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothDeriv
open scoped Matrix.Norms.Operator
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothDeriv
theorem _root_.solution (A : Matrix (Fin n) (Fin n) ℂ) : coord A = Matrix.of.symm A := rfl
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothDeriv
