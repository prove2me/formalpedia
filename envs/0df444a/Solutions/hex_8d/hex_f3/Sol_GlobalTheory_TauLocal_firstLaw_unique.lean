-- Prove2me | solution 1 for GlobalTheory.TauLocal.firstLaw_unique
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:36:13.978536+00:00
-- url     : https://prove2.me/submissions/b6ee25bb-1d55-4888-9739-cd95ded1f370

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {X U : Type} [AddCommGroup X] [CommGroup U]
theorem _root_.solution (θ : X → X → U) {I : Type} (b : Module.Basis I ℤ X) {f f' : X → U}
    (hf : ∀ a a', f (a + a') * θ a a' = f a * f a') (hf' : ∀ a a', f' (a + a') * θ a a' = f' a * f' a')
    (h : ∀ i, f (b i) = f' (b i)) : f = f' := by
  let g : X → U := fun a => f a * (f' a)⁻¹
  have hg : ∀ a a', g (a + a') = g a * g a' := by
    intro a a'
    have e1 : f (a + a') = f a * f a' * (θ a a')⁻¹ := eq_mul_inv_of_mul_eq (hf a a')
    have e2 : f' (a + a') = f' a * f' a' * (θ a a')⁻¹ := eq_mul_inv_of_mul_eq (hf' a a')
    simp only [g]
    rw [e1, e2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  let G : X →+ Additive U := AddMonoidHom.mk' (fun a => Additive.ofMul (g a)) (fun a a' => by
    simp only [hg, ofMul_mul])
  have hG : G.toIntLinearMap = 0 := by
    apply b.ext
    intro i
    show Additive.ofMul (g (b i)) = 0
    simp only [g, h i, mul_inv_cancel, ofMul_one]
  funext a
  have := LinearMap.congr_fun hG a
  have h3 : g a = 1 := Additive.ofMul.injective this
  exact mul_inv_eq_one.mp h3
