-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:53.535173+00:00
-- url     : https://prove2.me/submissions/288523b9-acfd-46a2-98ac-a9d5164b1175

import Mathlib
import Definitions.hex_d7.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_OneLeAbsNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {L : Type*} [Field L] [NumberField L]
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution (s : Finset L) : ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ s, IsIntegral ℤ ((d : L) * x) := by
  obtain ⟨d, hd, h⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨d, hd, fun x hx => ?_⟩
  have := h x hx
  rwa [zsmul_eq_mul] at this
end PositivityTheory.KB.MomentRationality.Ht
