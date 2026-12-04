-- Prove2me | solution 1 for GlobalTheory.wignerShiftedPlacesExist_proof.gap_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:03:05.357324+00:00
-- url     : https://prove2.me/submissions/912a3eba-9f21-4b16-973a-801dee7f0b2b

import Mathlib
import Definitions.hex_b9.hex_f0.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ShiftExists
import Definitions.hex_f3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerMapsThreePlacesExistsStatement
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
import Definitions.hex_54.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerShiftedPlacesExistProof
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutBP2
open GlobalTheory GlobalTheory.wignerShiftedPlacesExist_proof
namespace GlobalTheory.wignerShiftedPlacesExist_proof
theorem _root_.solution {P : M.Par} (h : P.OK) (i : ℕ) (hi : i ∈ Finset.Icc 1 (P.k - 1)) :
    P.u' (i + 1) + 1 ≤ P.u' i := by
  have hg := h.gap i hi
  unfold M.Par.lo M.Par.hi at hg
  have h1 := le_max_right (P.u (i + 1)) (P.u' (i + 1))
  have h2 := min_le_right (P.u i) (P.u' i)
  linarith
end GlobalTheory.wignerShiftedPlacesExist_proof
