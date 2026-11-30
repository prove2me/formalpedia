-- Prove2me | solution 1 for GlobalTheory.TensorFinite.mapLeft_nsmul_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:16:25.313009+00:00
-- url     : https://prove2.me/submissions/10c24d83-fec5-4881-90fb-6a8cc7841a60

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplit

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
theorem _root_.solution {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
    {G H : Over S} [GrpObj G] [GrpObj H] [IsCommMonObj G] [IsCommMonObj H] {a : OAct O G}
    {b : OAct O H} (t : IsTensor H b G a M) (n : ℕ) :
    t.mapLeft t (n • LinearMap.id) = (𝟙 H) ^ n := by
  induction n with
  | zero => rw [zero_smul, IsTensor.mapLeft_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, IsTensor.mapLeft_add, ih, IsTensor.mapLeft_id, pow_succ]
end GlobalTheory.TensorFinite
