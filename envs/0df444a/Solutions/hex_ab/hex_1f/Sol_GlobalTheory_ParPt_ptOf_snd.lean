-- Prove2me | solution 1 for GlobalTheory.ParPt.ptOf_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:46:10.696914+00:00
-- url     : https://prove2.me/submissions/1c24f8ab-8bbb-4203-96a3-3da89a939a38

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_a2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfDerHomEq
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeTangentEqOfCrystallineValuesEq
import Definitions.hex_b2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormTangentValueMulAbelianScheme
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentValuePullbackCrystallineFormDualNumbersStatement
import Definitions.hex_5e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueFormsFunctionalAbelianBaseChangeStatement
import Definitions.hex_5b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDualNumberPointInverseConstantTangentStatement
import Definitions.hex_52.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueVectorFieldOfGlobalOneFormValues
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
open MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParPt
variable {R : Type} [CommRing R] (A : Over (Sp R)) (V : A.left.affineOpens)
local notation "𝔰" => A.hom ≫ 𝟙 (Sp R)
local notation "𝔅" => Sec (A.hom ≫ 𝟙 (Sp R)) (Subtype.val V)
set_option quotPrecheck false in
local notation "𝔄" => (Over.pullback (spMap (algebraMap R (Sec (A.hom ≫ 𝟙 (Sp R)) (Subtype.val V))))).obj A
local notation "𝔣" => pullback.fst A.hom (spMap (algebraMap R (Sec (A.hom ≫ 𝟙 (Sp R)) (Subtype.val V))))
namespace GlobalTheory.ParPt
theorem _root_.solution (δ : Ω[𝔅⁄R] →ₗ[𝔅] 𝔅) :
    (ptOf A V δ).left ≫ pullback.snd A.hom (spMap (algebraMap R 𝔅)) = spMap (algebraMap 𝔅 (DualNumber 𝔅)) :=
  pullback.lift_snd _ _ _
end GlobalTheory.ParPt
