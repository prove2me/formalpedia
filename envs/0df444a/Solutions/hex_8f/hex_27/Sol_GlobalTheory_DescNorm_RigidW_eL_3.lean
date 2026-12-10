-- Prove2me | solution 1 for GlobalTheory.DescNorm.RigidW.eL_3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:13:13.486808+00:00
-- url     : https://prove2.me/submissions/c25d8f70-2cb2-4ddb-b32c-57b40d06268a

import Mathlib
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZbLeftWhiskerRight
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_86.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalUnitTripleFibreProductInvariantSetGroupCoo
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DescNorm GlobalTheory.DescNorm.RigidW
variable {K : Type} [Field K] {A A' B : Over (Sp K)} [GrpObj B] (q : A ⟶ A')
namespace GlobalTheory.DescNorm.RigidW
theorem _root_.solution : eL q ≫ pullback.snd _ _ ≫ pullback.snd (q ▷ B).left (q ▷ B).left = (E q (p3 q)).left := by
  rw [eL, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]
end GlobalTheory.DescNorm.RigidW
