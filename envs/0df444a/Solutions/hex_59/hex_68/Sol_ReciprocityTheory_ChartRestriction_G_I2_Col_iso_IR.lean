-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.iso_IR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:02:39.721319+00:00
-- url     : https://prove2.me/submissions/e49af616-be44-4c1c-bb74-f16afd811621

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Theorems.hex_6b.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_im_span_iso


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
variable (X : PT E) (I : Submodule ℤ (Vsp X.dim))
variable {X I}
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (hiso : ∀ x ∈ I, ∀ y ∈ I, (Hf x y).im = 0) :
    ∀ a ∈ IR I, ∀ b ∈ IR I, (Hf a b).im = 0 :=
  Hf_im_span_iso (I : Set (Vsp X.dim)) hiso
end ReciprocityTheory.ChartRestriction.G.I2.Col
