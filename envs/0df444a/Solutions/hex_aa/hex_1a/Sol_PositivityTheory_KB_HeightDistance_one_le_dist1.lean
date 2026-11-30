-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.one_le_dist1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:54.863043+00:00
-- url     : https://prove2.me/submissions/ee323350-bc19-4379-ae42-ec76dd278d03

import Mathlib
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution {ι : Type} [Fintype ι] {N : ℕ} (A : ι → Matrix (Fin N) (Fin N) ℂ) :
    1 ≤ dist1 A := by
  unfold dist1
  have h0 : 0 ≤ ∑ w, ∑ i, ∑ j, ‖A w i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  nlinarith
end PositivityTheory.KB.HeightDistance
