-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:36:35.748725+00:00
-- url     : https://prove2.me/submissions/c68f4f03-f586-43ae-98d9-c653880842da

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Theorems.hex_d2.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_out
import Theorems.hex_6e.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_mem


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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (c : Qc X I) : uQ X I c ∈ IR I := by
  rw [uQ_out]
  exact uc_mem _ _
end ReciprocityTheory.ChartRestriction.G.I2.Col
