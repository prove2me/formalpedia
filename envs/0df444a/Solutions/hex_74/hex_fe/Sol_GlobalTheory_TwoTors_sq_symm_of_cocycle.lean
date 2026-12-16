-- Prove2me | solution 1 for GlobalTheory.TwoTors.sq_symm_of_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:19:11.321613+00:00
-- url     : https://prove2.me/submissions/4de98f36-5714-4b53-980c-191f66d7d945

import Mathlib
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulIncl
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFiniteCommGroupSchemeCoboundaStatement
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleFiberProductOverMulTwoIsPullbackStatement
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseGlobalUnitAbelianSchemeBaseChangeStatement
import Definitions.hex_21.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwo
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open GlobalTheory GlobalTheory.TwoTors
theorem _root_.solution {G M : Type} [CommGroup G] [CommGroup M] (c : G → G → M)
    (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) (h2 : ∀ x : G, x ^ 2 = 1) (x y : G) :
    c x y ^ 2 = c y x ^ 2 := by
  have hx1 : x * x = 1 := by rw [← pow_two]; exact h2 x
  have hr : ∀ a : G, c a 1 = c 1 1 := fun a => by
    have := hc a 1 1
    simp only [_root_.mul_one] at this
    exact (mul_right_cancel this)
  have hl : ∀ b : G, c 1 b = c 1 1 := fun b => by
    have := hc 1 1 b
    simp only [_root_.one_mul] at this
    exact (mul_right_cancel this).symm
  have E1 := hc x y x
  rw [mul_comm y x] at E1
  have E2 := hc y x x
  rw [hx1, hr, mul_comm y x] at E2
  have E3 := hc x x y
  rw [hx1, hl] at E3
  have key : c x y * c (x * y) x * (c x y * c x (x * y)) =
      c y x * c x (x * y) * (c y x * c (x * y) x) := by
    rw [E1, ← E3, ← E2]
  have h' : c x y ^ 2 * (c (x * y) x * c x (x * y)) = c y x ^ 2 * (c (x * y) x * c x (x * y)) := by
    calc _ = c x y * c (x * y) x * (c x y * c x (x * y)) := by rw [pow_two]; ac_rfl
      _ = c y x * c x (x * y) * (c y x * c (x * y) x) := key
      _ = _ := by rw [pow_two]; ac_rfl
  exact mul_right_cancel h'
