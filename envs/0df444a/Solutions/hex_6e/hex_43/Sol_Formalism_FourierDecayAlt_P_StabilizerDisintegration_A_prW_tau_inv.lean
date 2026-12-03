-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.prW_tau_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:51:12.601997+00:00
-- url     : https://prove2.me/submissions/898f25bb-e547-47f6-a611-329249bf7578

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_24.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_prW_tau
import Theorems.hex_6b.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_isUnit_N
import Theorems.hex_a3.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_tau_N
import Theorems.hex_e9.hex_bf.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_hzz_ne
import Theorems.hex_e0.hex_26.Thm_Formalism_FourierDecayAlt_P_C2x5_hzz_ne
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hv : v ∈ C2.UTset (r + 1)) (x : Fin (2 * r + k + 1) → ℂ) :
    D.prW k r z ((C2.tauM k r z v)⁻¹ *ᵥ x) = D.prW k r z x := by
  have hu := isUnit_N (tau_N hz hv)
  have h := prW_tau hz.1 (hzz_ne hz) v ((C2.tauM k r z v)⁻¹ *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
  exact h.symm
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
