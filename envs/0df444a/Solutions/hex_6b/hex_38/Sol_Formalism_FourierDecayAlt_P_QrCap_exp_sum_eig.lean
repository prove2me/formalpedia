-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.exp_sum_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:01:59.257742+00:00
-- url     : https://prove2.me/submissions/3185feec-02fa-4a18-a453-114d9867589a

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
import Theorems.hex_08.hex_29.Thm_Formalism_FourierDecayAlt_P_QrCap_exp_eig
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {k : ℕ}
    (T : Fin k → (W →L[ℂ] W)) (θ μ : Fin k → ℝ) (x : W) (hx : ∀ c, T c x = (μ c : ℂ) • x) :
    NormedSpace.exp (∑ c, ((θ c : ℂ) * Complex.I) • T c) x = Complex.exp (((∑ c, μ c * θ c : ℝ) : ℂ) * Complex.I) • x := by
  rw [exp_eig _ (∑ c, ((θ c : ℂ) * Complex.I) * (μ c : ℂ)) x]
  · congr 2
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    ring
  · rw [_root_.sum_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro c _
    rw [_root_.smul_apply, hx, smul_smul]
end Formalism.FourierDecayAlt.P.QrCap
