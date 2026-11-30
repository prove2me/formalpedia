-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.mem_of_proj_two_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:05:22.981568+00:00
-- url     : https://prove2.me/submissions/af662a3e-e272-4878-80f5-e90e46ebd264

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Theorems.hex_46.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_th_pos
import Theorems.hex_53.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_gap_le_norm_proj_two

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
theorem _root_.solution {x : Vsp X.dim} (hx : x ∈ Ip X I) (h0 : p2 (IR I) x = 0) : x ∈ I := by
  by_contra hxI
  have h1 := gap_le_norm_proj_two hI hx hxI
  rw [h0, norm_zero] at h1
  exact absurd h1 (not_le.2 (th_pos P))
end ReciprocityTheory.ChartRestriction.G.I2.Col
