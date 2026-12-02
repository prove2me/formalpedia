-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.PhiE_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:12:18.922613+00:00
-- url     : https://prove2.me/submissions/0c2550a2-8214-4711-80af-c7cf299a211c

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_86.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_term_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (γ : Vsp X.dim) (hγ : γ ∈ X.L) (v : Vsp X.dim) :
    PhiE hI hP β (v + γ) = PhiE hI hP β v := by
  unfold PhiE
  have := fun c => term_shift hI hP hβ ⟨γ, hγ⟩ c v
  simp only at this
  simp_rw [this]
  exact (Equiv.subRight (Submodule.Quotient.mk (⟨γ, hγ⟩ : X.L) : Qc X I)).tsum_eq
    (fun c => ENNReal.ofReal (wc X I P.q c v * (YB hI hP P.q).ptN2 P.q β
      (wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim)))))
end ReciprocityTheory.ChartRestriction.G.I2.Col
