-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries.fd_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:03:26.759748+00:00
-- url     : https://prove2.me/submissions/6d2d00ce-76b2-438e-9c82-accc6b0143df

import Definitions.hex_f2.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_PointwiseNormSqPullbackTensorEqProd
import Definitions.hex_94.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_MemSpanBn
import Theorems.hex_68.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_I2_TiledBoundaries_fd_eq
import Theorems.hex_a8.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_I2_TiledBoundaries_fd_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries
open ReciprocityTheory.ChartRestriction.G.I2 MeasureTheory Complex Module
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries
theorem _root_.solution (X : PT E) (n : ℕ) : volume (X.fd n) ≠ 0 := by
  first
    | exact (fd_fund X n).measure_ne_zero (NeZero.ne volume)
    | (rw [fd_eq]; exact ZSpan.measure_fundamentalDomain_ne_zero (Bn X n))
end ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries
