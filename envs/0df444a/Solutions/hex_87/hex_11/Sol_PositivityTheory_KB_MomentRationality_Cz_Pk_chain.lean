-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:00.677118+00:00
-- url     : https://prove2.me/submissions/bebd5673-4bf3-4aff-a4bd-a15a853aabf4

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_44.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_AbsLeA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (t : ℕ → ℝ) {τ : ℝ} {n : ℕ} (h : ∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ) :
    ∀ d i, i + d ≤ n → t (i + d) ≤ t i + d * τ := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := h (i + d) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega]
    push_cast
    linarith
end PositivityTheory.KB.MomentRationality.Cz.Pk
