-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.InvEig.core_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:28:36.580279+00:00
-- url     : https://prove2.me/submissions/c3cc61fd-14f2-4a84-854b-901085fd56c1

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_73.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_core_col
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.InvEig
theorem _root_.solution {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (η : Fin (N + 1) → ℂ) (h : η ᵥ* T = η)
    (j : Fin (N + 1)) :
    ∑ p, η p * ((-1 : ℂ) ^ (p : ℕ) * (T.submatrix j.succAbove p.succAbove).det) =
      (-1 : ℂ) ^ (j : ℕ) * (T.det * η j) := by
  have h' : Tᵀ *ᵥ η = η := by rw [mulVec_transpose]; exact h
  have := core_col Tᵀ η h' j
  rw [det_transpose] at this
  rw [← this]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← transpose_submatrix, det_transpose]
end Formalism.FourierDecayAlt.P.CutMP.InvEig
