-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.exists_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:29.293661+00:00
-- url     : https://prove2.me/submissions/b806263a-c872-4ca0-8b6e-49920d846738

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf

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
variable {q β}
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (hS : GSupStatement) (hP : Ext.PackingCount) (hq : 1 ≤ q)
    (hβ : β ∈ (YB hI hP q).Sec q) :
    ∃ B, 0 ≤ B ∧ ∀ t, ‖β t‖ ^ 2 * Real.exp (-(q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2 := by
  have h := hS _ (YB hI hP q) q hq β hβ
  set C := 2 * (q : ℝ) ^ Fintype.card (Fin (gB (IR I))) *
      (1 + 4 * Real.sqrt (2 * Fintype.card (Fin (gB (IR I)))) /
        (Real.sqrt (q * Real.pi) * (YB hI hP q).la1)) ^ (2 * Fintype.card (Fin (gB (IR I)))) *
      (YB hI hP q).l2 q β
  have hC : 0 ≤ C := (by unfold GT.ptN2; positivity : 0 ≤ (YB hI hP q).ptN2 q β 0).trans (h 0)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun t => ?_⟩
  rw [Real.sq_sqrt hC]
  exact h t
end ReciprocityTheory.ChartRestriction.G.I2.Col
