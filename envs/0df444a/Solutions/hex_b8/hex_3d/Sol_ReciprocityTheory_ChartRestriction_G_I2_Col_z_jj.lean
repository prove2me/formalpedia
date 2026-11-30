-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.z_jj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:31:09.897611+00:00
-- url     : https://prove2.me/submissions/52413e01-6e9e-469b-aec3-3edc08db4b95

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_e4.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_mem
import Theorems.hex_48.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_coord_of_mem_complement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (t : EuclideanSpace ℂ (Fin (gB K))) (k : Fin (dK K)) : z K k (jj K t) = 0 := coord_of_mem_complement K (jj_mem K t) k
end ReciprocityTheory.ChartRestriction.G.I2.Col
