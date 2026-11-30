-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.gap_le_norm_proj_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:33:56.008056+00:00
-- url     : https://prove2.me/submissions/dd4851e2-efa1-408d-9d18-c3cd0b27f68a

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Theorems.hex_31.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_proj_one_mem_realSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF}
variable (hI : IsSplit P I)
include hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {x : Vsp X.dim} (hx : x ∈ Ip X I) (hxI : x ∉ I) : P.th ≤ ‖p2 (IR I) x‖ := by
  have h := hI.thick x hx.1 hx.2 hxI
  refine h.trans ?_
  have := Metric.infDist_le_dist_of_mem (x := x) (proj_one_mem_realSpan hx)
  rw [dist_eq_norm] at this
  simpa [p2] using this
end ReciprocityTheory.ChartRestriction.G.I2.Col
