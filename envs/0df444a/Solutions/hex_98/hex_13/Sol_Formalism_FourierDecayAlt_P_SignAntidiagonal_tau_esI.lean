-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.tau_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:59:30.682078+00:00
-- url     : https://prove2.me/submissions/bc905472-4522-424a-b7ee-32429f4bd997

import Definitions.hex_f6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneAddProjectionMemIsotropicSet
import Definitions.hex_35.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInsertionVectorOrthogonal
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_52.hex_7f.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_tau_val
import Theorems.hex_77.hex_82.Thm_Formalism_FourierDecayAlt_Q_QRR_tau_val
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] NFOne.sg_val



set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants
noncomputable section
variable {k : ℕ}
variable (m : ℕ) (i : Fin (m + 1)) (Vc : Fin m → Fin (2 * (m + 1) + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution (c : Fin (m + 1)) : WeylGroupFacts.tau k (m + 1) (esI k (m + 1) c) = eI k (m + 1) c := by
  have := c.isLt
  ext; rw [tau_val, if_pos (by right; simp only [esI]; omega)]; simp only [esI, eI]; omega
end Formalism.FourierDecayAlt.P.SignAntidiagonal
