-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.sign_eq_of_proj_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:01.900176+00:00
-- url     : https://prove2.me/submissions/a1ded600-4c5e-4d1f-b6af-75f9a9ddb1e9

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Theorems.hex_67.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_proj_two_sub
import Theorems.hex_a9.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_mem_of_proj_two_eq_zero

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
theorem _root_.solution {x y : Vsp X.dim} (hx : x ∈ Ip X I) (hy : y ∈ Ip X I)
    (h : p2 (IR I) x = p2 (IR I) y) : X.eps x = X.eps y := by
  have hd : x - y ∈ Ip X I := (Ip X I).sub_mem hx hy
  have hdI : x - y ∈ I := mem_of_proj_two_eq_zero hI hd (by rw [proj_two_sub, h, sub_self])
  have h1 := X.eps_add y hy.1 (x - y) (X.L.sub_mem hx.1 hy.1)
  rw [add_sub_cancel, hI.eps _ hdI, hy.2 _ hdI] at h1
  simp at h1
  exact_mod_cast h1
end ReciprocityTheory.ChartRestriction.G.I2.Col
