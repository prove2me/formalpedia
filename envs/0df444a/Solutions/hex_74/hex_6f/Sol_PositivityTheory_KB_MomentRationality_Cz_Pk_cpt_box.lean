-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.cpt_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:09.17876+00:00
-- url     : https://prove2.me/submissions/c2165a48-b142-4849-9f63-c335d233e166

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (R : ℝ) : IsCompact {A : Matrix (Fin N) (Fin N) ℂ | ∀ i j, ‖A i j‖ ≤ R} := by
  have : {A : Matrix (Fin N) (Fin N) ℂ | ∀ i j, ‖A i j‖ ≤ R} =
      Set.univ.pi (fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R) := by
    ext A
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h i _ j _ => by simpa using h i j, fun h i j => by simpa using h i trivial j trivial⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
end PositivityTheory.KB.MomentRationality.Cz.Pk
