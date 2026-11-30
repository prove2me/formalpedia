-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.level_p1_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:21:58.683751+00:00
-- url     : https://prove2.me/submissions/595bc763-d881-4e7e-b50e-f6196ddb8c2f

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion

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
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C : Type u} [Category.{0} C]
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (K : Cx C) {P P' : ObjectProperty C} (h : P ≤ P') :
    Function.Surjective (lvl K h).p1 := by
  classical
  intro c
  refine ⟨(fun T T' φ ↦ if hT : P T.obj ∧ P T'.obj then
      c.1 ⟨T.obj, hT.1⟩ ⟨T'.obj, hT.2⟩ (ObjectProperty.homMk φ.hom) else 0,
    fun T ↦ if hT : P T.obj then c.2 ⟨T.obj, hT⟩ else 0), ?_⟩
  refine Prod.ext (funext fun T ↦ funext fun T' ↦ funext fun φ ↦ ?_) (funext fun T ↦ ?_)
  · show (if hT : P T.obj ∧ P T'.obj then
      c.1 ⟨T.obj, hT.1⟩ ⟨T'.obj, hT.2⟩ (ObjectProperty.homMk φ.hom) else 0) = c.1 T T' φ
    rw [dif_pos ⟨T.property, T'.property⟩]; rfl
  · show (if hT : P T.obj then c.2 ⟨T.obj, hT⟩ else 0) = c.2 T
    rw [dif_pos T.property]
end GlobalTheory.CxTowerTwo
