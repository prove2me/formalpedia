-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.ViF_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:54:23.127333+00:00
-- url     : https://prove2.me/submissions/512cac9a-76bb-4398-8acf-809337ca99a4

import Definitions.hex_f6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneAddProjectionMemIsotropicSet
import Definitions.hex_35.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInsertionVectorOrthogonal
import Theorems.hex_65.hex_e8.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_insertion_vector_zero_off_index
import Theorems.hex_f2.hex_99.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ViF_eI
import Theorems.hex_98.hex_13.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_tau_esI
import Theorems.hex_52.hex_7f.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_tau_val
import Theorems.hex_ad.hex_8b.Thm_Formalism_FourierDecayAlt_Q_QRR_tau_esI
import Theorems.hex_77.hex_82.Thm_Formalism_FourierDecayAlt_Q_QRR_tau_val
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants
noncomputable section
variable {k : ℕ} (m : ℕ) (i : Fin (m + 1)) (Vc : Fin m → Fin (2 * (m + 1) + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution (l : Fin (2 * (m + 1) + k + 1)) : ViF m i Vc l = 0 ∨ ViF m i Vc (WeylGroupFacts.tau k (m + 1) l) = 0 := by
  by_cases h1 : l = esI k (m + 1) i
  · right; rw [h1, tau_esI]; exact ViF_eI m i Vc
  by_cases h2 : l = eI k (m + 1) i
  · left; rw [h2]; exact ViF_eI m i Vc
  by_cases h3 : m + 1 ≤ l.val
  · left; exact insertion_vector_zero_off_index m i Vc l h3 h1
  · right
    apply insertion_vector_zero_off_index
    · rw [tau_val]; split_ifs <;> omega
    · intro h; apply h2
      have := congrArg (WeylGroupFacts.tau k (m + 1)) h
      rw [WeylGroupFacts.tau_tau, tau_esI] at this; exact this
end Formalism.FourierDecayAlt.P.SignAntidiagonal
