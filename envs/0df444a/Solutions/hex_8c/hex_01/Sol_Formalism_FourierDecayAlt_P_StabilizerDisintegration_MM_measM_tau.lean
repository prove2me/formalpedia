-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM.measM_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:38:07.15563+00:00
-- url     : https://prove2.me/submissions/90fdafec-251f-4071-8222-a3740428cf09

import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_a7.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMOfCont
import Theorems.hex_03.hex_e2.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_iff
import Theorems.hex_62.hex_95.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_mul
import Theorems.hex_49.hex_8a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_nEich
import Theorems.hex_ca.hex_6d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_submatrix_castSucc
import Theorems.hex_a8.hex_56.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_measM_mX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) {v : X → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hv : MeasM v) :
    MeasM (fun x => C2.tauM k r z (v x)) := by
  show MeasM fun x => C2.nEich k r z (fun a => v x a.castSucc (Fin.last r)) *
    C2.mX k r ((v x).submatrix Fin.castSucc Fin.castSucc)
  refine measM_mul (measM_nEich z ?_) (measM_mX (measM_submatrix_castSucc hv))
  exact measurable_pi_lambda _ fun a => (measM_iff.1 hv) _ _
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
