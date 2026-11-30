-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ev_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:23:20.98854+00:00
-- url     : https://prove2.me/submissions/07453527-8e49-4c0c-ad17-68a797fb080c

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {G H Y : Type} [Group G] [Group H] [MulAction H Y] (ρ : G →* H) {m : ℕ}
    (c : ℝ) (F : (Fin (m + 1) → Y) → ℝ) (y : Y) (z : Chn G m) :
    ev ρ (fun p => c * F p) y z = c * ev ρ F y z := by
  simp [ev, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end PositivityTheory.KB.BlockInvariants
