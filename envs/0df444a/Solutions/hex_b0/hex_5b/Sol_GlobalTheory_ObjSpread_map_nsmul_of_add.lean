-- Prove2me | solution 1 for GlobalTheory.ObjSpread.map_nsmul_of_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:21:43.144884+00:00
-- url     : https://prove2.me/submissions/c3841e0c-55c1-464f-962f-766b78f40682

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_3a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantConditionSpreadsFromGeometricPointStatement
import Definitions.hex_22.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryOfPointStatement
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackSelf
import Definitions.hex_de.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELTripleOfDenseFibres
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_12.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsometryPrimitiveRootBijectiveModN
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsometryOfFiniteLevelIsometries
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModuliObjectSpreadNormalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ObjSpread
namespace GlobalTheory.ObjSpread
theorem _root_.solution {L Q : Type} [AddCommGroup L] [Group Q] {f : L → Q} (h : ∀ a c, f (a + c) = f a * f c)
    (n : ℕ) (a : L) : f (n • a) = f a ^ n := by
  let φ : L →+ Additive Q := AddMonoidHom.mk' (fun a => Additive.ofMul (f a)) fun a c => congrArg Additive.ofMul (h a c)
  exact congrArg Additive.toMul (map_nsmul φ n a)
end GlobalTheory.ObjSpread
