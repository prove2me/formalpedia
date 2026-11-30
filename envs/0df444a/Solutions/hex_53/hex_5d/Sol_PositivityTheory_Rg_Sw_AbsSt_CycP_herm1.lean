-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.CycP.herm1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:06.882142+00:00
-- url     : https://prove2.me/submissions/e734f5ce-2ccb-43c9-9cf5-485f40c73675

import Mathlib
import Definitions.hex_94.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CycSecP
import Definitions.hex_f5.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CycSecM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.CycP
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {m n : ℕ} {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n}
namespace PositivityTheory.Rg.Sw.AbsSt.CycP
theorem _root_.solution (a b : Fin n) : (Matrix.single a b (1 : ℂ) + Matrix.single b a 1).IsHermitian := by
  show (_ : Matrix (Fin n) (Fin n) ℂ)ᴴ = _
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one, add_comm]
end PositivityTheory.Rg.Sw.AbsSt.CycP
