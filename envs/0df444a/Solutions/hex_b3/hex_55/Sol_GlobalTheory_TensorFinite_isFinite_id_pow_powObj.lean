-- Prove2me | solution 1 for GlobalTheory.TensorFinite.isFinite_id_pow_powObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:12.953128+00:00
-- url     : https://prove2.me/submissions/dba7e89a-085a-4d20-9eff-36248e5c74b9

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplit
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_TensorFinite_isFinite_tensorHom
import Theorems.hex_cb.hex_43.Thm_GlobalTheory_TensorFinite_id_pow_tensor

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
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TensorFinite
variable {S : Scheme.{0}}
namespace GlobalTheory.TensorFinite
theorem _root_.solution (G : Over S) [GrpObj G] (n : ℕ) (h : IsFinite ((𝟙 G) ^ n).left) :
    ∀ m : ℕ, IsFinite ((𝟙 (Out.powObj G m)) ^ n).left
  | 0 => by
    have e : (𝟙 (Out.powObj G 0)) ^ n = 𝟙 _ := toUnit_unique (X := Out.powObj G 0) _ _
    rw [e, Over.id_left]
    infer_instance
  | m + 1 => by
    have e : (𝟙 (Out.powObj G (m + 1))) ^ n = ((𝟙 G) ^ n ⊗ₘ (𝟙 (Out.powObj G m)) ^ n) :=
      id_pow_tensor G (Out.powObj G m) n
    rw [e]
    exact isFinite_tensorHom _ _ h (solution G n h m)
end GlobalTheory.TensorFinite
