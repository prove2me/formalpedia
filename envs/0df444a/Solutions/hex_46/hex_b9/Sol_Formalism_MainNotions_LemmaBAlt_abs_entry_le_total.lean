-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.abs_entry_le_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:51:49.981393+00:00
-- url     : https://prove2.me/submissions/79dd13fd-f31a-4d1a-b3c3-4f5a7ac4bd3e

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (i : Fin (N + 1)) (m : Fin n) :
    |mu i m| ≤ ∑ i, ∑ m, |mu i m| := by
  calc |mu i m| ≤ ∑ m, |mu i m| := Finset.single_le_sum (f := fun m => |mu i m|) (fun _ _ => abs_nonneg _) (mem_univ m)
    _ ≤ ∑ i, ∑ m, |mu i m| :=
      Finset.single_le_sum (f := fun i => ∑ m, |mu i m|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
end Formalism.MainNotions.LemmaBAlt
