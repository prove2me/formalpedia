-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DiagScalar__root_of_eig_7c8fccdf18e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:44.48257+00:00
-- url     : https://prove2.me/submissions/36824b9a-c477-43d3-b1a1-48d574557a0e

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
theorem _root_.solution (Y : Mat C N) (μ : C) (v : Fin N → C) (hv : v ≠ 0) (h : Y *ᵥ v = μ • v) :
    Y.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h, Matrix.scalar_apply]
  ext k; simp [Matrix.mulVec_diagonal]
end LateralTheory.DivDb.DiagScalar₂
