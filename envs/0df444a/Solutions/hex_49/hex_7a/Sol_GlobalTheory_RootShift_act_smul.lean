-- Prove2me | solution 1 for GlobalTheory.RootShift.act_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:56:30.95014+00:00
-- url     : https://prove2.me/submissions/71a1c538-0891-418a-b513-51cc713b1fd0

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftExistsUniqueGlobalStatement
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_78.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOddStatement
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaGroupShiftHalfTorsionRoot
import Theorems.hex_31.hex_6a.Thm_GlobalTheory_RootShift_exists_lin_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.RootShift
open ThetaAct CommPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T : Over S}
namespace GlobalTheory.RootShift
theorem _root_.solution (hL : L.IsLB) (θ : ThetaGrp A L k T) (c : Γ(T.left, ⊤))
    {a b a' b' : LB.Sec (LPow A L k T)} (h : ∀ j, b.f j = liftFun A _ c * a.f j)
    (ha : IsActOf A L k θ a a') (hb : IsActOf A L k θ b b') :
    ∀ j, b'.f j = liftFun A _ c * a'.f j := by
  obtain ⟨f, hf⟩ := exists_lin_iff hL θ
  have e : SecM.ofSec A b = c • SecM.ofSec A a := Subtype.ext (funext h)
  have e' : SecM.ofSec A b' = c • SecM.ofSec A a' := by
    rw [← (hf _ _).1 ha, ← (hf _ _).1 hb, e, map_smul]
  exact fun j => congrFun (congrArg Subtype.val e') j
end GlobalTheory.RootShift
