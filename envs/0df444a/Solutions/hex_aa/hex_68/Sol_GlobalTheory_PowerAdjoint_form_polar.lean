-- Prove2me | solution 1 for GlobalTheory.PowerAdjoint.form_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:15.090524+00:00
-- url     : https://prove2.me/submissions/16beb3e0-ebeb-47ba-a21b-2e8f67930f35

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegPreBundleMulLeft
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjoint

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PowerAdjoint
open GlobalTheory.CechPic
variable {M : Type} {V : Type 1} [AddCommGroup M] [AddCommGroup V] {n : Type} [Fintype n]
namespace GlobalTheory.PowerAdjoint
theorem _root_.solution (B : M →+ M →+ V) (hB : ∀ a b, B a b = B b a) (W : Matrix n n ℤ) (x y : n → M) :
    form B W (x + y) (x + y) - form B W x x - form B W y y + form B W 0 0 = form B (W + W.transpose) x y := by
  have hyx : ∑ u, ∑ v, W u v • B (y u) (x v) = ∑ u, ∑ v, W v u • B (x u) (y v) := by
    rw [Finset.sum_comm]
    simp only [hB (y _) (x _)]
  simp only [form, Pi.add_apply, Pi.zero_apply, map_add, map_zero, AddMonoidHom.add_apply,
    smul_add, smul_zero, Finset.sum_add_distrib, Finset.sum_const_zero, Matrix.add_apply, Matrix.transpose_apply, add_smul]
  rw [hyx]
  abel
end GlobalTheory.PowerAdjoint
