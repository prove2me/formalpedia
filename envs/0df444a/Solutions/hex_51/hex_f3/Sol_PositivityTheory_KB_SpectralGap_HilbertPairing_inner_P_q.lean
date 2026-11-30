-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.inner_P_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:36.744073+00:00
-- url     : https://prove2.me/submissions/3cd985e1-9187-4252-b924-7574ce9b922d

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : Submodule ℝ H) [W.HasOrthogonalProjection]
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
theorem _root_.solution (x : H) : ⟪W.starProjection x, q W x⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero x _ (W.starProjection_apply_mem x)
end PositivityTheory.KB.SpectralGap.HilbertPairing
