-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.summable_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:06:49.131156+00:00
-- url     : https://prove2.me/submissions/0504894b-b2e1-4bb3-bb99-f2aa6dbf384e

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_88.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cond_tail
import Theorems.hex_93.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_tailQ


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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
include hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (a : ℝ) (ha : 1 / 2 ≤ a) :
    Summable (fun c : Qc X I => Real.exp (-(a * P.q) * ‖uQ X I c‖ ^ 2)) :=
  (Finset.summable_compl_iff {0}).1 (tailQ hI hP hA a (by linarith) (cond_tail hI a ha)).1
end ReciprocityTheory.ChartRestriction.G.I2.Col
