-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.ChA.prj_rsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:38.715945+00:00
-- url     : https://prove2.me/submissions/a784f49a-7539-4f4e-bffa-5cb27919a4ab

import Definitions.hex_16.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActOmegaExpand
import Definitions.hex_b0.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PrjMemOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA
theorem solution {dim : (E →+* ℂ) → ℕ} (σ : E →+* ℂ) (r : ℝ) (x : Vsp dim) :
    prj σ (r • x) = r • prj σ x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
