-- Prove2me | solution 1 for GlobalTheory.TensorFinite.isFinite_id_pow_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:48.937983+00:00
-- url     : https://prove2.me/submissions/cf07cbce-182d-4dbe-8dd1-345665d81571

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplit
import Theorems.hex_ce.hex_17.Thm_GlobalTheory_TensorFinite_isFinite_of_comp
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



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
theorem _root_.solution {H K : Over S} [GrpObj H] [GrpObj K] [IsSeparated H.hom]
    [IsSeparated K.hom] (ρ : Retract H K) [IsMonHom ρ.i] (n : ℕ)
    (h : IsFinite ((𝟙 K) ^ n).left) : IsFinite ((𝟙 H) ^ n).left := by
  have hi : IsFinite ρ.i.left := isFinite_of_comp ρ.i ρ.r (by
    rw [ρ.retract, Over.id_left]; infer_instance)
  refine isFinite_of_comp _ ρ.i ?_
  have e : ((𝟙 H) ^ n) ≫ ρ.i = ρ.i ≫ ((𝟙 K) ^ n) := by
    simp [MonObj.pow_comp, MonObj.comp_pow]
  rw [e, Over.comp_left]
  infer_instance
end GlobalTheory.TensorFinite
