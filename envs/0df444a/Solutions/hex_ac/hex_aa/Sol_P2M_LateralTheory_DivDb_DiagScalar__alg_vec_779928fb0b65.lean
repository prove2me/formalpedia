-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DiagScalar__alg_vec_779928fb0b65
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:38.349713+00:00
-- url     : https://prove2.me/submissions/dc7b05bf-3319-490f-b60d-9c53c97871a3

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_6f.hex_d4.Def_Development_EtaleCohomology_DivisorCycles_DiagScalar2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DiagScalar₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.DiagScalar₂
theorem _root_.solution (c : C) (v : Fin N → C) : (algebraMap C (Mat C N) c) *ᵥ v = c • v := by
  rw [Matrix.algebraMap_eq_diagonal]; ext k; simp [Matrix.mulVec_diagonal]
end LateralTheory.DivDb.DiagScalar₂
