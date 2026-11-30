-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.colonMul_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:43:04.954041+00:00
-- url     : https://prove2.me/submissions/b21e739e-8cae-450c-a993-4665c2d9554f

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable {R : Type*} [CommRing R]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (I : Ideal R) (g : R) :
    Function.Exact (colonMul I g) (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {g})) := by
  intro y
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro h
    change (Submodule.Quotient.mk r : R ⧸ (I ⊔ Ideal.span {g})) = 0 at h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    rw [colonMul, Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.eq]
    have hc : g * c - (a + c * g) = -a := by ring
    rw [hc]
    exact I.neg_mem ha
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [colonMul, Submodule.mapQ_apply, LinearMap.mulLeft_apply] at hx
    rw [← hx]
    change (Submodule.Quotient.mk (g * x) : R ⧸ (I ⊔ Ideal.span {g})) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x, mul_comm x g⟩)
end ReciprocityTheory.ChartRestriction.G.AI.I1
