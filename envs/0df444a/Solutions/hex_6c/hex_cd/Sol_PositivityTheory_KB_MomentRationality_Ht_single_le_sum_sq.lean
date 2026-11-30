-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.single_le_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:28.487901+00:00
-- url     : https://prove2.me/submissions/dd230a78-0d8d-4c29-b13e-0b816334b08b

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution (u : n → ℂ) (i : n) : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 :=
  Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
end PositivityTheory.KB.MomentRationality.Ht
