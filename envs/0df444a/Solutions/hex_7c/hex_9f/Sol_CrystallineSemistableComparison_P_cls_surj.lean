-- Prove2me | solution 1 for CrystallineSemistableComparison.P.cls_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:07.607132+00:00
-- url     : https://prove2.me/submissions/d2ffa96b-1e6b-4d2d-a4db-71e6006ee001

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] (K : Cx.{w} R) (n : ℕ), (∀ x : K.H n, ∃ a ha, x = K.cls a ha) ∧ (∀ (a : K.X n) ha, K.cls a ha = 0 ↔ a ∈ K.B n) ∧ (∀ (a b : K.X n) ha hb, K.cls a ha = K.cls b hb ↔ a - b ∈ K.B n) ∧ (∀ (a b : K.X n) ha hb hab, K.cls (a + b) hab = K.cls a ha + K.cls b hb) ∧ (∀ (r : R) (a : K.X n) ha hb, K.cls (r • a) hb = r • K.cls a ha) := by
  intro R _ K n
  refine ⟨fun x => ?_, fun a ha => ?_, fun a b ha hb => ?_, fun a b ha hb hab => rfl, fun r a ha hb => rfl⟩
  · obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨a, ha, rfl⟩
  · exact Submodule.Quotient.mk_eq_zero _
  · exact Submodule.Quotient.eq _
end CrystallineSemistableComparison.P
