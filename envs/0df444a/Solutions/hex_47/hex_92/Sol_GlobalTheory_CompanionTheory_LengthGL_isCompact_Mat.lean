-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.isCompact_Mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:05.843603+00:00
-- url     : https://prove2.me/submissions/cf68eb7a-d5e5-44a6-a810-e3d931d43a6e

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_CompanionTheory_LengthGL_mem_GLs_val
import Theorems.hex_b2.hex_bd.Thm_GlobalTheory_CompanionTheory_LengthGL_isUnit_det_of_mem
import Theorems.hex_b0.hex_4a.Thm_GlobalTheory_CompanionTheory_LengthGL_isCompact_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LengthGL
theorem _root_.solution (R : ℝ) : IsCompact {y : Mat n | y ∈ GLs n ∧ lg y ≤ R} := by
  have e : {y : Mat n | y ∈ GLs n ∧ lg y ≤ R} = Units.val '' {y : G n | lg y.val ≤ R} := by
    ext y
    constructor
    · rintro ⟨hy, hl⟩
      obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det y).2 (isUnit_det_of_mem hy)
      exact ⟨u, hl, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mem_GLs_val u, hu⟩
  rw [e]
  exact (isCompact_G R).image Units.continuous_val
end GlobalTheory.CompanionTheory.LengthGL
