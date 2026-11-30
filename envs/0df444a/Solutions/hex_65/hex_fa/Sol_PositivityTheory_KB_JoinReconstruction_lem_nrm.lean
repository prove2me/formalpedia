-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.lem_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:30:27.987039+00:00
-- url     : https://prove2.me/submissions/35718392-36f8-4e64-9ea1-fc65ca19c6a7

import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
import Definitions.hex_20.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_LemBound
import Theorems.hex_8b.hex_0c.Thm_PositivityTheory_KB_JoinReconstruction_norm_sq_le_sum
import Theorems.hex_11.hex_92.Thm_PositivityTheory_KB_JoinReconstruction_recon


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : HS L N [⋀^Fin (k + 1)]→L[ℝ] ℝ,
    ‖A‖ ^ 2 ≤ K * ∑ v : Fin (k + 1) → Fin (Module.finrank ℝ (HS L N)),
      (A fun i => Module.finBasis ℝ (HS L N) (v i)) ^ 2 := by
  obtain ⟨Ψ, hΨ⟩ := recon (ι := Fin (k + 1)) (Module.finBasis ℝ (HS L N))
  refine ⟨‖Ψ‖ ^ 2, sq_nonneg _, fun A => ?_⟩
  have h1 := Ψ.le_opNorm (fun v => A fun i => Module.finBasis ℝ (HS L N) (v i))
  rw [hΨ] at h1
  calc ‖A‖ ^ 2 ≤ (‖Ψ‖ * ‖fun v : Fin (k + 1) → Fin (Module.finrank ℝ (HS L N)) =>
          A fun i => Module.finBasis ℝ (HS L N) (v i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖Ψ‖ ^ 2 * ‖fun v : Fin (k + 1) → Fin (Module.finrank ℝ (HS L N)) =>
          A fun i => Module.finBasis ℝ (HS L N) (v i)‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le_sum _) (sq_nonneg _)
end PositivityTheory.KB.JoinReconstruction
