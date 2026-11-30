-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.Sm.det_ne_of_gPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:04:37.982057+00:00
-- url     : https://prove2.me/submissions/d3a22ec7-1fb3-4183-90e9-6fe5ac233fe3

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution (hT : 0 < T) (hT' : 0 < T') {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hU : 0 < gPoly (T * T') M) : M.det ≠ 0 := by
  intro h
  have h1 := Complex.normSq_nonneg ((M.submatrix Fin.castSucc Fin.castSucc).det)
  have h2 := mul_pos hT hT'
  unfold gPoly at hU
  rw [h, map_zero] at hU
  nlinarith
end Formalism.FourierDecayAlt.P.PBI.Sm
