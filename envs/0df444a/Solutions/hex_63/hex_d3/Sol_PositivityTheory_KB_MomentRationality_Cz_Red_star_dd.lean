-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Red.star_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:40:40.252771+00:00
-- url     : https://prove2.me/submissions/2d6784ba-1b46-423e-8313-10f395ee3508

import Mathlib
import Definitions.hex_5b.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_DdMemUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Red
namespace PositivityTheory.KB.MomentRationality.Cz.Red
theorem _root_.solution (N : ℕ) (c : ℂ) : star (dd N c) = dd N (star c) := by
  unfold dd
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply]
  split_ifs <;> simp
end PositivityTheory.KB.MomentRationality.Cz.Red
