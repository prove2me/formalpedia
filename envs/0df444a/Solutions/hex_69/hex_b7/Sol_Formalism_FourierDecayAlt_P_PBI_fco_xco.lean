-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.fco_xco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:40.048807+00:00
-- url     : https://prove2.me/submissions/83234954-f502-46e8-a841-44994a8bd544

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_PBI_hco_symm
import Theorems.hex_5f.hex_00.Thm_Formalism_FourierDecayAlt_P_PBI_xco_fco


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (a b : Fin (r + 1)) :
    hco T' (fco T T' a) (xco T T' Zm b) = conj (Zm a b) := by
  rw [hco_symm, xco_fco T T' Zm hT hT' hdet]
end Formalism.FourierDecayAlt.P.PBI
