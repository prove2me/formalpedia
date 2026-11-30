-- Prove2me | solution 1 for GlobalTheory.OddFrame.slash_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:47.673947+00:00
-- url     : https://prove2.me/submissions/eb266aa8-4c05-4fe6-9d64-3d461dc92176

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution (k : ℤ) (f : ℍ → ℂ) (x y : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[k] (x * y)) τ = (f ∣[k] x) (y • τ) * denom (y : GL (Fin 2) ℝ) τ ^ (-k) := by
  rw [SlashAction.slash_mul, ModularForm.SL_slash_apply]
end GlobalTheory.OddFrame
