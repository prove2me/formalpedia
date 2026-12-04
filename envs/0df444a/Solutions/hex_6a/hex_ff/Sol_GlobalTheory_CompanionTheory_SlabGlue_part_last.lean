-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SlabGlue.part_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:31:56.731553+00:00
-- url     : https://prove2.me/submissions/5b53c3de-2e9a-4a31-b097-b7927999ab01

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_56.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabGlue
open PositivityTheory.Rg.Rs.An
namespace GlobalTheory.CompanionTheory.SlabGlue
theorem _root_.solution {n : ℕ} (c : Fin (n - 1) → ℝ) (i : Fin n) (hi : (i : ℕ) + 1 = n) :
    part n c i = 0 := by
  unfold part
  refine Finset.sum_eq_zero fun j _ => ?_
  have := j.2
  rw [if_neg (by omega)]
end GlobalTheory.CompanionTheory.SlabGlue
