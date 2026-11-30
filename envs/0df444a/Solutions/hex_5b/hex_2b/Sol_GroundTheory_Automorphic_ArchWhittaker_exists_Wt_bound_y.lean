-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.exists_Wt_bound_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:19:53.890293+00:00
-- url     : https://prove2.me/submissions/8a0f0038-1d1d-46f4-9ba4-b901910a6f45

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_38.hex_1f.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_Wt_bound
import Theorems.hex_55.hex_16.Thm_GroundTheory_Automorphic_ArchWhittaker_exp_log_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
    (hl : hGL2.IsSmoothContinuous (πσ σ) l) {u : H} (hu : IsSm σ u) :
    ∃ (C : ℝ) (N : ℕ), ∀ y ≥ 1, ‖Wt σ l u (Real.log y / 2)‖ ≤ C * y ^ N := by
  obtain ⟨C, N, hC⟩ := exists_Wt_bound hl hu
  refine ⟨C, N, fun y hy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have := hC (Real.log y / 2) (div_nonneg (Real.log_nonneg hy) zero_le_two)
  rwa [exp_log_half hy0] at this
end GroundTheory.Automorphic.ArchWhittaker
