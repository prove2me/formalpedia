-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.frozen_X_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:47:34.772103+00:00
-- url     : https://prove2.me/submissions/7c039a68-0a3e-4127-86b7-718d739456fa

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Theorems.hex_a6.hex_78.Thm_Formalism_FourierDecayAlt_P_CutHL_AAx_congr_rows
import Theorems.hex_fa.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutHL_comm_AAx
import Theorems.hex_16.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutHL_xi0_row_independent_of_tau
import Theorems.hex_02.hex_39.Thm_Formalism_FourierDecayAlt_P_CutHL_xi0_x0_eI_j_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution : FrozenX := by
  intro A _ _ k r j hj Eu Z τ τ' u γ hG hZ hτ hτ' hγ
  exact ⟨AAx_congr_rows Eu _ _ j _ u (fun a ha => xi0_row_independent_of_tau hj Z τ τ' γ a ha),
    comm_AAx Eu hG _ j hj u (fun a ha => xi0_x0_eI_j_eq_zero hj Z τ γ a ha)⟩
end Formalism.FourierDecayAlt.P.CutHL
